#pragma once
#pragma STDC FENV_ACCESS ON

#include "ival.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <numeric>
#include <vector>

namespace fver {

struct SymIntMatrix {
    int32_t N = 0;
    // Upper-triangular (or full symmetric) COO triplets before permutation
    std::vector<int32_t> row;
    std::vector<int32_t> col;
    std::vector<int64_t> a_val;
    std::vector<int64_t> m_val;
    // Integer coordinates (3x centroid in 3D, or 2x midpoint in 2D with z=0) for GND ordering
    std::vector<std::array<int32_t, 3>> coords;
};

struct LdltResult {
    int32_t N = 0;
    int64_t nnz_upper = 0;
    int64_t nnz_L = 0;
    int64_t n_neg = 0;
    int64_t n_ambig = 0;
    int64_t n_pos = 0;
    int32_t first_ambig_k = -1;
    double max_rel_pivot_width = 0.0;
    bool fe_upward_ok = false;
    bool finite_ok = false;
};

// Pure C++20 Geometric Nested Dissection with exact vertex separators.
static inline std::vector<int32_t> geometric_nested_dissection(
    int32_t N,
    const std::vector<int64_t>& adj_ptr,
    const std::vector<int32_t>& adj_idx,
    const std::vector<std::array<int32_t, 3>>& coords,
    int32_t min_size = 64
) {
    std::vector<int32_t> perm(N);
    std::vector<int8_t> side(N, 0);

    auto recurse = [&](auto&& self, std::vector<int32_t>& nodes, int32_t out_pos) -> void {
        int32_t m = static_cast<int32_t>(nodes.size());
        if (m <= min_size) {
            for (int32_t i = 0; i < m; ++i) perm[out_pos + i] = nodes[i];
            return;
        }
        int32_t min_c[3] = {coords[nodes[0]][0], coords[nodes[0]][1], coords[nodes[0]][2]};
        int32_t max_c[3] = {min_c[0], min_c[1], min_c[2]};
        for (int32_t u : nodes) {
            for (int d = 0; d < 3; ++d) {
                if (coords[u][d] < min_c[d]) min_c[d] = coords[u][d];
                if (coords[u][d] > max_c[d]) max_c[d] = coords[u][d];
            }
        }
        int best_axis = -1;
        int32_t best_split = -1;
        size_t best_sep_sz = std::numeric_limits<size_t>::max();
        int32_t best_span = -1;

        static constexpr int QNUM[1] = {40};
        std::vector<int32_t> cand_nodes(nodes);
        for (int d = 0; d < 3; ++d) {
            int32_t sp = max_c[d] - min_c[d];
            if (sp <= 0) continue;
            cand_nodes = nodes;
            std::stable_sort(cand_nodes.begin(), cand_nodes.end(), [&](int32_t a, int32_t b) {
                if (coords[a][d] != coords[b][d]) return coords[a][d] < coords[b][d];
                return a < b;
            });
            for (int qi = 0; qi < 1; ++qi) {
                int32_t qidx = static_cast<int32_t>((static_cast<int64_t>(m) * QNUM[qi]) / 100);
                if (qidx <= 0 || qidx >= m) continue;
                int32_t cut_val = coords[cand_nodes[qidx]][d];
                int32_t split = 0;
                while (split < m && coords[cand_nodes[split]][d] < cut_val) ++split;
                if (split < m / 4 || split > (3 * m) / 4) continue;
                for (int32_t i = 0; i < split; ++i) side[cand_nodes[i]] = 1;
                for (int32_t i = split; i < m; ++i) side[cand_nodes[i]] = 2;
                size_t sep_cnt = 0;
                for (int32_t i = 0; i < split; ++i) {
                    int32_t u = cand_nodes[i];
                    for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                        if (side[adj_idx[p]] == 2) { ++sep_cnt; break; }
                    }
                }
                for (int32_t u : nodes) side[u] = 0;
                if (sep_cnt < best_sep_sz || (sep_cnt == best_sep_sz && sp > best_span)) {
                    best_sep_sz = sep_cnt;
                    best_span = sp;
                    best_axis = d;
                    best_split = split;
                }
            }
        }
        if (best_axis < 0) {
            best_axis = 0;
            best_span = max_c[0] - min_c[0];
            for (int d = 1; d < 3; ++d) {
                if (max_c[d] - min_c[d] > best_span) {
                    best_span = max_c[d] - min_c[d];
                    best_axis = d;
                }
            }
            best_split = m / 2;
        }
        std::stable_sort(nodes.begin(), nodes.end(), [&](int32_t a, int32_t b) {
            if (coords[a][best_axis] != coords[b][best_axis]) return coords[a][best_axis] < coords[b][best_axis];
            return a < b;
        });
        int32_t split = best_split;

        std::vector<int32_t> left_nodes(nodes.begin(), nodes.begin() + split);
        std::vector<int32_t> right_nodes(nodes.begin() + split, nodes.end());
        for (int32_t u : left_nodes) side[u] = 1;
        for (int32_t u : right_nodes) side[u] = 2;

        std::vector<int32_t> pure_left;
        std::vector<int32_t> sep_nodes;
        pure_left.reserve(left_nodes.size());
        for (int32_t u : left_nodes) {
            bool touches_right = false;
            for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                if (side[adj_idx[p]] == 2) {
                    touches_right = true;
                    break;
                }
            }
            if (touches_right) sep_nodes.push_back(u);
            else pure_left.push_back(u);
        }

        for (int32_t u : nodes) side[u] = 0;

        if (pure_left.empty() || right_nodes.empty()) {
            for (int32_t i = 0; i < m; ++i) perm[out_pos + i] = nodes[i];
            return;
        }

        int32_t n_left = static_cast<int32_t>(pure_left.size());
        int32_t n_right = static_cast<int32_t>(right_nodes.size());
        self(self, pure_left, out_pos);
        self(self, right_nodes, out_pos + n_left);

        if (sep_nodes.size() > 1) {
            int32_t smin[3] = {coords[sep_nodes[0]][0], coords[sep_nodes[0]][1], coords[sep_nodes[0]][2]};
            int32_t smax[3] = {smin[0], smin[1], smin[2]};
            for (int32_t u : sep_nodes) {
                for (int d = 0; d < 3; ++d) {
                    if (coords[u][d] < smin[d]) smin[d] = coords[u][d];
                    if (coords[u][d] > smax[d]) smax[d] = coords[u][d];
                }
            }
            int s_axis = 0;
            int32_t s_span = smax[0] - smin[0];
            for (int d = 1; d < 3; ++d) {
                if (smax[d] - smin[d] > s_span) {
                    s_span = smax[d] - smin[d];
                    s_axis = d;
                }
            }
            std::stable_sort(sep_nodes.begin(), sep_nodes.end(), [&](int32_t a, int32_t b) {
                if (coords[a][s_axis] != coords[b][s_axis]) return coords[a][s_axis] < coords[b][s_axis];
                return a < b;
            });
        }
        for (size_t i = 0; i < sep_nodes.size(); ++i) {
            perm[out_pos + n_left + n_right + static_cast<int32_t>(i)] = sep_nodes[i];
        }
    };

    std::vector<int32_t> all(N);
    std::iota(all.begin(), all.end(), 0);
    recurse(recurse, all, 0);
    return perm;
}

// Prepared permuted upper-triangular CSC structure reusable across multiple (p, q) shifts.
struct PreparedPencil {
    int32_t N = 0;
    int64_t nnz_upper = 0;
    std::vector<int64_t> Bp;
    std::vector<int32_t> Bi;
    std::vector<int64_t> Ba;
    std::vector<int64_t> Bm;
    // Symbolic LDL^T etree & column counts
    std::vector<int32_t> parent;
    std::vector<int64_t> Lp;
    int64_t nnz_L = 0;
};

static inline PreparedPencil prepare_pencil(const SymIntMatrix& mat) {
    const int32_t N = mat.N;
    // Build symmetric adjacency graph for GND ordering
    std::vector<int64_t> deg(N, 0);
    const size_t M = mat.row.size();
    for (size_t k = 0; k < M; ++k) {
        int32_t r = mat.row[k];
        int32_t c = mat.col[k];
        deg[r]++;
        if (r != c) deg[c]++;
    }
    std::vector<int64_t> adj_ptr(N + 1, 0);
    for (int32_t i = 0; i < N; ++i) adj_ptr[i + 1] = adj_ptr[i] + deg[i];
    std::vector<int32_t> adj_idx(adj_ptr[N]);
    std::vector<int64_t> cur = adj_ptr;
    for (size_t k = 0; k < M; ++k) {
        int32_t r = mat.row[k];
        int32_t c = mat.col[k];
        adj_idx[cur[r]++] = c;
        if (r != c) adj_idx[cur[c]++] = r;
    }

    std::vector<int32_t> perm = geometric_nested_dissection(N, adj_ptr, adj_idx, mat.coords, 64);
    std::vector<int32_t> inv_perm(N);
    for (int32_t i = 0; i < N; ++i) inv_perm[perm[i]] = i;

    // Count upper-triangle entries per column after permutation
    PreparedPencil pp;
    pp.N = N;
    std::vector<int64_t> col_cnt(N, 0);
    for (size_t k = 0; k < M; ++k) {
        int32_t nr = inv_perm[mat.row[k]];
        int32_t nc = inv_perm[mat.col[k]];
        if (nr > nc) std::swap(nr, nc);
        col_cnt[nc]++;
    }
    pp.Bp.assign(N + 1, 0);
    for (int32_t j = 0; j < N; ++j) pp.Bp[j + 1] = pp.Bp[j] + col_cnt[j];
    pp.nnz_upper = pp.Bp[N];
    pp.Bi.resize(pp.nnz_upper);
    pp.Ba.resize(pp.nnz_upper);
    pp.Bm.resize(pp.nnz_upper);

    struct Entry {
        int32_t r;
        int64_t a;
        int64_t m;
    };
    std::vector<Entry> tmp(pp.nnz_upper);
    std::vector<int64_t> pos = pp.Bp;
    for (size_t k = 0; k < M; ++k) {
        int32_t nr = inv_perm[mat.row[k]];
        int32_t nc = inv_perm[mat.col[k]];
        if (nr > nc) std::swap(nr, nc);
        tmp[pos[nc]++] = {nr, mat.a_val[k], mat.m_val[k]};
    }
    for (int32_t j = 0; j < N; ++j) {
        int64_t s = pp.Bp[j];
        int64_t e = pp.Bp[j + 1];
        std::sort(tmp.begin() + s, tmp.begin() + e, [](const Entry& x, const Entry& y) {
            return x.r < y.r;
        });
        for (int64_t p = s; p < e; ++p) {
            pp.Bi[p] = tmp[p].r;
            pp.Ba[p] = tmp[p].a;
            pp.Bm[p] = tmp[p].m;
        }
    }

    // Symbolic LDL^T (Davis's ldl_symbolic)
    pp.parent.assign(N, -1);
    std::vector<int32_t> Lnz(N, 0);
    std::vector<int32_t> flag(N, -1);
    for (int32_t k = 0; k < N; ++k) {
        pp.parent[k] = -1;
        flag[k] = k;
        Lnz[k] = 0;
        for (int64_t p = pp.Bp[k]; p < pp.Bp[k + 1]; ++p) {
            int32_t i = pp.Bi[p];
            if (i < k) {
                for (; flag[i] != k; i = pp.parent[i]) {
                    if (pp.parent[i] == -1) pp.parent[i] = k;
                    Lnz[i]++;
                    flag[i] = k;
                }
            }
        }
    }
    pp.Lp.assign(N + 1, 0);
    for (int32_t k = 0; k < N; ++k) pp.Lp[k + 1] = pp.Lp[k] + Lnz[k];
    pp.nnz_L = pp.Lp[N];
    return pp;
}

// Hardened up-looking sparse interval LDL^T under permanent FE_UPWARD.
static inline LdltResult factorize_ldlt_upward(const PreparedPencil& pp, int64_t p_num, int64_t q_num) {
    LdltResult res;
    res.N = pp.N;
    res.nnz_upper = pp.nnz_upper;
    res.nnz_L = pp.nnz_L;
    res.finite_ok = true;

    if (std::fegetround() != FE_UPWARD) {
        res.fe_upward_ok = false;
        res.finite_ok = false;
        res.n_ambig = 1;
        return res;
    }

    const int32_t N = pp.N;
    std::vector<int32_t> Li(pp.nnz_L);
    std::vector<Ival> Lx(pp.nnz_L);
    std::vector<Ival> D(N);
    std::vector<Ival> Y(N, Ival::zero());
    std::vector<int32_t> pattern(N);
    std::vector<int32_t> Lcur(N, 0);
    std::vector<int32_t> flag(N, -1);

    for (int32_t k = 0; k < N; ++k) {
        int32_t top = N;
        flag[k] = k;
        Ival dk = Ival::zero();
        for (int64_t p = pp.Bp[k]; p < pp.Bp[k + 1]; ++p) {
            int32_t i = pp.Bi[p];
            __int128 bij_exact = static_cast<__int128>(p_num) * static_cast<__int128>(pp.Ba[p])
                               - static_cast<__int128>(q_num) * static_cast<__int128>(pp.Bm[p]);
            Ival bij = from_int128(bij_exact);
            if (!bij.is_finite()) {
                res.finite_ok = false;
                res.n_ambig++;
                res.first_ambig_k = k;
                return res;
            }
            if (i == k) {
                dk = iadd(dk, bij);
            } else if (i < k) {
                Y[i] = iadd(Y[i], bij);
                if (!Y[i].is_finite()) {
                    res.finite_ok = false;
                    res.n_ambig++;
                    res.first_ambig_k = k;
                    return res;
                }
                int32_t len = 0;
                for (int32_t j = i; flag[j] != k; j = pp.parent[j]) {
                    pattern[len++] = j;
                    flag[j] = k;
                }
                while (len > 0) pattern[--top] = pattern[--len];
            }
        }

        for (; top < N; ++top) {
            int32_t i = pattern[top];
            Ival yi = Y[i];
            Y[i] = Ival::zero();
            if (!yi.is_finite()) {
                res.finite_ok = false;
                res.n_ambig++;
                res.first_ambig_k = k;
                return res;
            }
            int64_t start = pp.Lp[i];
            int64_t end = start + Lcur[i];
            // Sign-specialized exact FE_UPWARD interval SAXPY (NaN-propagating)
            if (yi.neg_lo <= 0.0) {
                double blo = -yi.neg_lo;
                double bhi = yi.hi;
                for (int64_t p = start; p < end; ++p) {
                    int32_t r = Li[p];
                    Ival a = Lx[p];
                    double prod_hi = (a.hi >= 0.0) ? (a.hi * bhi) : (a.hi * blo);
                    double prod_nlo = (a.neg_lo >= 0.0) ? (a.neg_lo * bhi) : (a.neg_lo * blo);
                    Y[r].neg_lo = Y[r].neg_lo + prod_hi;
                    Y[r].hi = Y[r].hi + prod_nlo;
                }
            } else if (yi.hi <= 0.0) {
                double nblo = -yi.hi;
                double nbhi = yi.neg_lo;
                for (int64_t p = start; p < end; ++p) {
                    int32_t r = Li[p];
                    Ival a = Lx[p];
                    double add_hi = (a.hi >= 0.0) ? (a.hi * nbhi) : (a.hi * nblo);
                    double add_nlo = (a.neg_lo >= 0.0) ? (a.neg_lo * nbhi) : (a.neg_lo * nblo);
                    Y[r].neg_lo = Y[r].neg_lo + add_nlo;
                    Y[r].hi = Y[r].hi + add_hi;
                }
            } else {
                for (int64_t p = start; p < end; ++p) {
                    int32_t r = Li[p];
                    Y[r] = isub(Y[r], imul(Lx[p], yi));
                }
            }

            Ival l_ki = idiv(yi, D[i]);
            Ival upd = idiv(isqr(yi), D[i]);
            if (!l_ki.is_finite() || !upd.is_finite()) {
                res.finite_ok = false;
                res.n_ambig++;
                res.first_ambig_k = k;
                return res;
            }
            dk = isub(dk, upd);
            Li[end] = k;
            Lx[end] = l_ki;
            Lcur[i]++;
        }

        D[k] = dk;
        if (!dk.is_finite()) {
            res.finite_ok = false;
            res.n_ambig++;
            res.first_ambig_k = k;
            return res;
        }
        if (dk.strictly_pos()) {
            res.n_pos++;
            double rw = dk.width() / dk.lo();
            if (!std::isfinite(rw)) {
                res.finite_ok = false;
                res.n_ambig++;
                res.first_ambig_k = k;
                return res;
            }
            if (rw > res.max_rel_pivot_width) res.max_rel_pivot_width = rw;
        } else if (dk.strictly_neg()) {
            res.n_neg++;
            double rw = dk.width() / (-dk.hi);
            if (!std::isfinite(rw)) {
                res.finite_ok = false;
                res.n_ambig++;
                res.first_ambig_k = k;
                return res;
            }
            if (rw > res.max_rel_pivot_width) res.max_rel_pivot_width = rw;
        } else {
            res.n_ambig++;
            res.first_ambig_k = k;
            return res;
        }
    }

    res.fe_upward_ok = (std::fegetround() == FE_UPWARD);
    if (!res.fe_upward_ok) res.finite_ok = false;
    return res;
}

} // namespace fver
