// Independent Left-Looking Sparse Interval LDL^T Inertia Certifier (Verifier B)
// Permanent hardware FE_UPWARD directed rounding, explicit NaN-propagating max,
// finite fail-closed guards, exact __int128 pencil evaluation, and pure
// graph-topological fill-reducing ordering (RCM or BFS nested dissection).

#pragma STDC FENV_ACCESS ON

#include <algorithm>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <limits>
#include <numeric>
#include <string>
#include <sys/resource.h>
#include <vector>

namespace {

// Explicit NaN-propagating maximum (never std::max or std::fmax).
static inline double nan_max(double a, double b) noexcept {
    if (std::isnan(a) || std::isnan(b)) {
        return std::numeric_limits<double>::quiet_NaN();
    }
    return (a >= b) ? a : b;
}

struct Ival {
    double neg_lo;
    double hi;

    static inline Ival zero() noexcept { return {0.0, 0.0}; }
    static inline Ival nan() noexcept {
        double q = std::numeric_limits<double>::quiet_NaN();
        return {q, q};
    }

    inline bool is_finite() const noexcept {
        return std::isfinite(neg_lo) && std::isfinite(hi);
    }
    inline bool strictly_pos() const noexcept { return is_finite() && (neg_lo < 0.0); }
    inline bool strictly_neg() const noexcept { return is_finite() && (hi < 0.0); }
    inline double lo() const noexcept { return -neg_lo; }
    inline double width() const noexcept { return hi + neg_lo; }
};

static inline Ival iadd(Ival a, Ival b) noexcept {
    return {a.neg_lo + b.neg_lo, a.hi + b.hi};
}

static inline Ival isub(Ival a, Ival b) noexcept {
    return {a.neg_lo + b.hi, a.hi + b.neg_lo};
}

static inline Ival imul(Ival a, Ival b) noexcept {
    if (!a.is_finite() || !b.is_finite()) return Ival::nan();
    double p1 = a.neg_lo * b.neg_lo;
    double p2 = (-a.neg_lo) * b.hi;
    double p3 = a.hi * (-b.neg_lo);
    double p4 = a.hi * b.hi;
    double hi = nan_max(nan_max(p1, p2), nan_max(p3, p4));

    double q1 = (-a.neg_lo) * b.neg_lo;
    double q2 = a.neg_lo * b.hi;
    double q3 = (-a.hi) * (-b.neg_lo);
    double q4 = (-a.hi) * b.hi;
    double neg_lo = nan_max(nan_max(q1, q2), nan_max(q3, q4));
    return {neg_lo, hi};
}

static inline Ival isqr(Ival a) noexcept {
    if (!a.is_finite()) return Ival::nan();
    if (a.neg_lo <= 0.0) {
        double lo = -a.neg_lo;
        return {(-lo) * lo, a.hi * a.hi};
    } else if (a.hi <= 0.0) {
        return {(-a.hi) * a.hi, a.neg_lo * a.neg_lo};
    } else {
        double m = nan_max(a.neg_lo, a.hi);
        return {0.0, m * m};
    }
}

static inline Ival irecip(Ival d) noexcept {
    if (!d.is_finite()) return Ival::nan();
    if (d.neg_lo < 0.0) {
        return {(-1.0) / d.hi, 1.0 / (-d.neg_lo)};
    } else if (d.hi < 0.0) {
        return {1.0 / (-d.hi), (-1.0) / d.neg_lo};
    }
    return Ival::nan();
}

static inline Ival from_int128(__int128 v) noexcept {
    if (v == 0) return Ival::zero();
    bool neg = (v < 0);
    unsigned __int128 av = neg ? static_cast<unsigned __int128>(-v)
                               : static_cast<unsigned __int128>(v);
    constexpr unsigned __int128 MASK52 = (static_cast<unsigned __int128>(1) << 52) - 1;
    uint64_t c0 = static_cast<uint64_t>(av & MASK52);
    uint64_t c1 = static_cast<uint64_t>((av >> 52) & MASK52);
    uint64_t c2 = static_cast<uint64_t>(av >> 104);
    const double P52 = 4503599627370496.0;
    const double P104 = P52 * P52;
    Ival res = {-static_cast<double>(c0), static_cast<double>(c0)};
    if (c1 != 0) {
        res = iadd(res, imul({-static_cast<double>(c1), static_cast<double>(c1)}, {-P52, P52}));
    }
    if (c2 != 0) {
        res = iadd(res, imul({-static_cast<double>(c2), static_cast<double>(c2)}, {-P104, P104}));
    }
    return neg ? Ival{res.hi, res.neg_lo} : res;
}

static bool verify_fe_upward() noexcept {
    if (std::fesetround(FE_UPWARD) != 0) return false;
    if (std::fegetround() != FE_UPWARD) return false;
    volatile double one = 1.0, three = 3.0, tiny = 1e-30;
    volatile double u1 = one + tiny;
    volatile double u2 = (-one) + tiny;
    volatile double qp = one / three;
    volatile double qn = (-one) / three;
    if (!(u1 > 1.0) || !(u2 > -1.0) || !((qp + qn) > 0.0)) return false;
    double qnan = std::numeric_limits<double>::quiet_NaN();
    if (!std::isnan(nan_max(qnan, 0.0)) || !std::isnan(nan_max(0.0, qnan))) return false;
    if (isqr(Ival::nan()).is_finite() || irecip(Ival::nan()).is_finite()) return false;
    return true;
}

// Pure graph-topological Reverse Cuthill-McKee (RCM) ordering (zero geometric coordinates).
static std::vector<int32_t> order_rcm(
    int32_t N,
    const std::vector<int64_t>& adj_ptr,
    const std::vector<int32_t>& adj_idx
) {
    std::vector<int32_t> deg(N);
    for (int32_t i = 0; i < N; ++i) deg[i] = static_cast<int32_t>(adj_ptr[i + 1] - adj_ptr[i]);

    std::vector<int8_t> vis(N, 0);
    std::vector<int32_t> order;
    order.reserve(N);
    std::vector<int32_t> q;
    q.reserve(N);
    std::vector<int32_t> nbrs;

    auto find_pseudo_peripheral = [&](int32_t start) -> int32_t {
        int32_t curr = start;
        std::vector<int32_t> dist(N, -1);
        std::vector<int32_t> bfs;
        for (int iter = 0; iter < 5; ++iter) {
            bfs.clear();
            bfs.push_back(curr);
            dist[curr] = 0;
            size_t head = 0;
            int32_t max_d = 0;
            while (head < bfs.size()) {
                int32_t u = bfs[head++];
                int32_t du = dist[u];
                if (du > max_d) max_d = du;
                for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                    int32_t v = adj_idx[p];
                    if (!vis[v] && dist[v] < 0) {
                        dist[v] = du + 1;
                        bfs.push_back(v);
                    }
                }
            }
            int32_t next_node = curr;
            int32_t best_deg = std::numeric_limits<int32_t>::max();
            for (int32_t u : bfs) {
                if (dist[u] == max_d && deg[u] < best_deg) {
                    best_deg = deg[u];
                    next_node = u;
                }
            }
            for (int32_t u : bfs) dist[u] = -1;
            if (next_node == curr) break;
            curr = next_node;
        }
        return curr;
    };

    for (int32_t s = 0; s < N; ++s) {
        if (vis[s]) continue;
        int32_t root = find_pseudo_peripheral(s);
        q.clear();
        q.push_back(root);
        vis[root] = 1;
        size_t head = 0;
        while (head < q.size()) {
            int32_t u = q[head++];
            nbrs.clear();
            for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                int32_t v = adj_idx[p];
                if (!vis[v]) {
                    vis[v] = 1;
                    nbrs.push_back(v);
                }
            }
            std::sort(nbrs.begin(), nbrs.end(), [&](int32_t a, int32_t b) {
                if (deg[a] != deg[b]) return deg[a] < deg[b];
                return a < b;
            });
            for (int32_t v : nbrs) q.push_back(v);
        }
        for (size_t i = q.size(); i-- > 0;) order.push_back(q[i]);
    }
    return order;
}

// Pure graph-topological BFS Level-Set Nested Dissection (zero geometric coordinates).
static std::vector<int32_t> order_voronoi_nd(
    int32_t N,
    const std::vector<int64_t>& adj_ptr,
    const std::vector<int32_t>& adj_idx,
    int32_t min_size = 96
) {
    std::vector<int32_t> perm(N);
    std::vector<int32_t> mark(N, 0);
    std::vector<int32_t> dist(N, -1);
    std::vector<int8_t> side(N, 0);
    int32_t tag = 0;

    auto recurse = [&](auto&& self, const std::vector<int32_t>& nodes, int32_t out_pos) -> void {
        int32_t m = static_cast<int32_t>(nodes.size());
        if (m <= min_size) {
            for (int32_t i = 0; i < m; ++i) perm[out_pos + i] = nodes[i];
            return;
        }
        int32_t my_tag = ++tag;
        for (int32_t u : nodes) mark[u] = my_tag;

        // First find connected components within subgraph
        std::vector<int32_t> bfs;
        bfs.reserve(m);
        int32_t cur_pos = out_pos;
        std::vector<int32_t> seen_comp;
        seen_comp.reserve(m);

        auto run_bfs = [&](int32_t root) -> int32_t {
            bfs.clear();
            bfs.push_back(root);
            dist[root] = 0;
            size_t head = 0;
            int32_t max_d = 0;
            while (head < bfs.size()) {
                int32_t u = bfs[head++];
                int32_t du = dist[u];
                if (du > max_d) max_d = du;
                for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                    int32_t v = adj_idx[p];
                    if (mark[v] == my_tag && dist[v] < 0) {
                        dist[v] = du + 1;
                        bfs.push_back(v);
                    }
                }
            }
            return max_d;
        };

        // Check if subgraph is disconnected
        run_bfs(nodes[0]);
        if (static_cast<int32_t>(bfs.size()) < m) {
            std::vector<std::vector<int32_t>> comps;
            comps.push_back(bfs);
            for (int32_t u : bfs) mark[u] = -my_tag; // mark visited in comp decomposition
            for (int32_t u : bfs) dist[u] = -1;
            for (int32_t s : nodes) {
                if (mark[s] == my_tag) {
                    run_bfs(s);
                    comps.push_back(bfs);
                    for (int32_t u : bfs) { mark[u] = -my_tag; dist[u] = -1; }
                }
            }
            for (const auto& comp : comps) {
                self(self, comp, cur_pos);
                cur_pos += static_cast<int32_t>(comp.size());
            }
            return;
        }

        // Connected subgraph: pure-topological 2-direction Voronoi bisection (zero coordinates)
        auto farthest_from = [&](int32_t s_node) -> int32_t {
            int32_t md = run_bfs(s_node);
            int32_t bu = bfs.back();
            int32_t bd = std::numeric_limits<int32_t>::max();
            for (int32_t u : bfs) {
                if (dist[u] == md) {
                    int32_t du = static_cast<int32_t>(adj_ptr[u + 1] - adj_ptr[u]);
                    if (du < bd) { bd = du; bu = u; }
                }
            }
            for (int32_t u : bfs) dist[u] = -1;
            return bu;
        };
        for (int32_t u : bfs) dist[u] = -1;
        int32_t a1 = farthest_from(nodes[0]);
        int32_t b1 = farthest_from(a1);
        a1 = farthest_from(b1);
        run_bfs(a1);
        std::vector<int32_t> da1(m);
        for (int32_t i = 0; i < m; ++i) da1[i] = dist[nodes[i]];
        for (int32_t u : bfs) dist[u] = -1;
        run_bfs(b1);
        int32_t mid_node = nodes[0];
        int32_t best_diff = std::numeric_limits<int32_t>::max();
        for (int32_t i = 0; i < m; ++i) {
            int32_t df = std::abs(da1[i] - dist[nodes[i]]);
            if (df < best_diff) { best_diff = df; mid_node = nodes[i]; }
        }
        for (int32_t u : bfs) dist[u] = -1;
        int32_t a2 = farthest_from(mid_node);
        int32_t b2 = farthest_from(a2);

        std::pair<int32_t, int32_t> pairs[2] = {{a1, b1}, {a2, b2}};
        std::vector<int32_t> left_nodes, right_nodes;
        size_t best_sep = std::numeric_limits<size_t>::max();
        for (int pi = 0; pi < 2; ++pi) {
            run_bfs(pairs[pi].first);
            std::vector<int32_t> dA(m);
            for (int32_t i = 0; i < m; ++i) dA[i] = dist[nodes[i]];
            for (int32_t u : bfs) dist[u] = -1;
            run_bfs(pairs[pi].second);
            std::vector<int32_t> dB(m);
            for (int32_t i = 0; i < m; ++i) dB[i] = dist[nodes[i]];
            for (int32_t u : bfs) dist[u] = -1;

            std::vector<int32_t> diff_vals(m);
            for (int32_t i = 0; i < m; ++i) diff_vals[i] = dA[i] - dB[i];
            std::vector<int32_t> svals = diff_vals;
            std::nth_element(svals.begin(), svals.begin() + m / 2, svals.end());
            int32_t med = svals[m / 2];
            for (int off = -2; off <= 2; ++off) {
                int32_t thr = med + off;
                int32_t lc = 0;
                for (int32_t i = 0; i < m; ++i) {
                    if (diff_vals[i] < thr) { side[nodes[i]] = 1; ++lc; }
                    else side[nodes[i]] = 2;
                }
                if (lc < m / 4 || lc > (3 * m) / 4) {
                    for (int32_t u : nodes) side[u] = 0;
                    continue;
                }
                size_t sc = 0;
                for (int32_t i = 0; i < m; ++i) {
                    int32_t u = nodes[i];
                    if (side[u] != 1) continue;
                    for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                        if (side[adj_idx[p]] == 2) { ++sc; break; }
                    }
                }
                if (sc < best_sep) {
                    best_sep = sc;
                    left_nodes.clear(); right_nodes.clear();
                    for (int32_t i = 0; i < m; ++i) {
                        if (side[nodes[i]] == 1) left_nodes.push_back(nodes[i]);
                        else right_nodes.push_back(nodes[i]);
                    }
                }
                for (int32_t u : nodes) side[u] = 0;
            }
        }
        if (left_nodes.empty() || right_nodes.empty()) {
            int32_t mid_idx = m / 2;
            left_nodes.assign(nodes.begin(), nodes.begin() + mid_idx);
            right_nodes.assign(nodes.begin() + mid_idx, nodes.end());
        }

        for (int32_t u : left_nodes) side[u] = 1;
        for (int32_t u : right_nodes) side[u] = 2;

        std::vector<int32_t> pure_left, sep_nodes;
        pure_left.reserve(left_nodes.size());
        for (int32_t u : left_nodes) {
            bool touches = false;
            for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                if (side[adj_idx[p]] == 2) { touches = true; break; }
            }
            if (touches) sep_nodes.push_back(u);
            else pure_left.push_back(u);
        }
        for (int32_t u : nodes) side[u] = 0;

        if (pure_left.empty() || right_nodes.empty()) {
            for (int32_t i = 0; i < m; ++i) perm[out_pos + i] = nodes[i];
            return;
        }

        int32_t nl = static_cast<int32_t>(pure_left.size());
        int32_t nr = static_cast<int32_t>(right_nodes.size());
        self(self, pure_left, out_pos);
        self(self, right_nodes, out_pos + nl);
        if (sep_nodes.size() > 1) {
            // Pure-topological interior-first / boundary-last ordering within the separator
            int32_t sep_tag = ++tag;
            for (int32_t u : sep_nodes) mark[u] = sep_tag;
            std::vector<int32_t> sq;
            sq.reserve(sep_nodes.size());
            int32_t min_sd = std::numeric_limits<int32_t>::max();
            std::vector<int32_t> sdeg(sep_nodes.size(), 0);
            for (size_t i = 0; i < sep_nodes.size(); ++i) {
                int32_t u = sep_nodes[i], c = 0;
                for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                    if (mark[adj_idx[p]] == sep_tag) ++c;
                }
                sdeg[i] = c;
                if (c < min_sd) min_sd = c;
            }
            for (size_t i = 0; i < sep_nodes.size(); ++i) {
                if (sdeg[i] <= min_sd + 1) {
                    dist[sep_nodes[i]] = 0;
                    sq.push_back(sep_nodes[i]);
                }
            }
            size_t sh = 0;
            while (sh < sq.size()) {
                int32_t u = sq[sh++];
                for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                    int32_t v = adj_idx[p];
                    if (mark[v] == sep_tag && dist[v] < 0) {
                        dist[v] = dist[u] + 1;
                        sq.push_back(v);
                    }
                }
            }
            std::stable_sort(sep_nodes.begin(), sep_nodes.end(), [&](int32_t u, int32_t v) {
                if (dist[u] != dist[v]) return dist[u] > dist[v];
                return u < v;
            });
            for (int32_t u : sep_nodes) dist[u] = -1;
        }
        for (size_t i = 0; i < sep_nodes.size(); ++i) {
            perm[out_pos + nl + nr + static_cast<int32_t>(i)] = sep_nodes[i];
        }
    };

    std::vector<int32_t> all(N);
    std::iota(all.begin(), all.end(), 0);
    recurse(recurse, all, 0);
    return perm;
}


// Classic 2-pass pseudo-peripheral BFS level-set Nested Dissection (pure graph topology).
static std::vector<int32_t> order_bfs_nd(
    int32_t N,
    const std::vector<int64_t>& adj_ptr,
    const std::vector<int32_t>& adj_idx,
    int32_t min_size = 96
) {
    std::vector<int32_t> perm(N);
    std::vector<int32_t> mark(N, 0);
    std::vector<int32_t> dist(N, -1);
    std::vector<int8_t> side(N, 0);
    int32_t tag = 0;

    auto recurse = [&](auto&& self, const std::vector<int32_t>& nodes, int32_t out_pos) -> void {
        int32_t m = static_cast<int32_t>(nodes.size());
        if (m <= min_size) {
            for (int32_t i = 0; i < m; ++i) perm[out_pos + i] = nodes[i];
            return;
        }
        int32_t my_tag = ++tag;
        for (int32_t u : nodes) mark[u] = my_tag;

        std::vector<int32_t> bfs;
        bfs.reserve(m);
        int32_t cur_pos = out_pos;

        auto run_bfs = [&](int32_t root) -> int32_t {
            bfs.clear();
            bfs.push_back(root);
            dist[root] = 0;
            size_t head = 0;
            int32_t max_d = 0;
            while (head < bfs.size()) {
                int32_t u = bfs[head++];
                int32_t du = dist[u];
                if (du > max_d) max_d = du;
                for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                    int32_t v = adj_idx[p];
                    if (mark[v] == my_tag && dist[v] < 0) {
                        dist[v] = du + 1;
                        bfs.push_back(v);
                    }
                }
            }
            return max_d;
        };

        run_bfs(nodes[0]);
        if (static_cast<int32_t>(bfs.size()) < m) {
            std::vector<std::vector<int32_t>> comps;
            comps.push_back(bfs);
            for (int32_t u : bfs) { mark[u] = -my_tag; dist[u] = -1; }
            for (int32_t s_node : nodes) {
                if (mark[s_node] == my_tag) {
                    run_bfs(s_node);
                    comps.push_back(bfs);
                    for (int32_t u : bfs) { mark[u] = -my_tag; dist[u] = -1; }
                }
            }
            for (const auto& comp : comps) {
                self(self, comp, cur_pos);
                cur_pos += static_cast<int32_t>(comp.size());
            }
            return;
        }

        int32_t root = nodes[0];
        for (int pass = 0; pass < 2; ++pass) {
            int32_t max_d = (pass == 0) ? dist[bfs.back()] : run_bfs(root);
            int32_t best_u = bfs.back();
            int32_t best_deg = std::numeric_limits<int32_t>::max();
            for (int32_t u : bfs) {
                if (dist[u] == max_d) {
                    int32_t d_u = static_cast<int32_t>(adj_ptr[u + 1] - adj_ptr[u]);
                    if (d_u < best_deg) { best_deg = d_u; best_u = u; }
                }
            }
            for (int32_t u : bfs) dist[u] = -1;
            root = best_u;
        }
        run_bfs(root);

        int32_t max_lvl = dist[bfs.back()];
        std::vector<int32_t> lvl_cnt(max_lvl + 1, 0);
        for (int32_t u : bfs) lvl_cnt[dist[u]]++;
        int32_t best_lvl = dist[bfs[m / 2]];
        int32_t best_w = std::numeric_limits<int32_t>::max();
        int32_t pref = 0;
        for (int32_t lv = 0; lv <= max_lvl; ++lv) {
            if (pref >= (m * 35) / 100 && pref <= (m * 65) / 100) {
                if (lvl_cnt[lv] < best_w) { best_w = lvl_cnt[lv]; best_lvl = lv; }
            }
            pref += lvl_cnt[lv];
        }
        std::vector<int32_t> left_nodes, right_nodes;
        left_nodes.reserve(m); right_nodes.reserve(m);
        for (int32_t u : bfs) {
            if (dist[u] < best_lvl) left_nodes.push_back(u);
            else right_nodes.push_back(u);
        }
        if (left_nodes.empty() || right_nodes.empty()) {
            int32_t mid_idx = m / 2;
            left_nodes.assign(bfs.begin(), bfs.begin() + mid_idx);
            right_nodes.assign(bfs.begin() + mid_idx, bfs.end());
        }
        for (int32_t u : bfs) dist[u] = -1;

        for (int32_t u : left_nodes) side[u] = 1;
        for (int32_t u : right_nodes) side[u] = 2;

        std::vector<int32_t> pure_left, sep_nodes;
        pure_left.reserve(left_nodes.size());
        for (int32_t u : left_nodes) {
            bool touches = false;
            for (int64_t p = adj_ptr[u]; p < adj_ptr[u + 1]; ++p) {
                if (side[adj_idx[p]] == 2) { touches = true; break; }
            }
            if (touches) sep_nodes.push_back(u);
            else pure_left.push_back(u);
        }
        for (int32_t u : nodes) side[u] = 0;

        if (pure_left.empty() || right_nodes.empty()) {
            for (int32_t i = 0; i < m; ++i) perm[out_pos + i] = nodes[i];
            return;
        }

        int32_t nl = static_cast<int32_t>(pure_left.size());
        int32_t nr = static_cast<int32_t>(right_nodes.size());
        self(self, pure_left, out_pos);
        self(self, right_nodes, out_pos + nl);
        for (size_t i = 0; i < sep_nodes.size(); ++i) {
            perm[out_pos + nl + nr + static_cast<int32_t>(i)] = sep_nodes[i];
        }
    };

    std::vector<int32_t> all(N);
    std::iota(all.begin(), all.end(), 0);
    recurse(recurse, all, 0);
    return perm;
}

static double get_peak_rss_mb() {
    struct rusage ru;
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        return static_cast<double>(ru.ru_maxrss) / (1024.0 * 1024.0);
    }
    return -1.0;
}

} // namespace

// Input binary format FICHERAB (magic = 0x4241524548434946ULL "FICHERAB"):
//   uint64_t magic
//   int64_t  N
//   int64_t  nnz_tri   (number of unique upper-triangle entries i <= j in original unpermuted indexing)
//   int32_t  row[nnz_tri]
//   int32_t  col[nnz_tri]
//   int64_t  a_val[nnz_tri]
//   int64_t  m_val[nnz_tri]
//
// Command line:
//   ldl_b <matrix.bin> <order: bfs_nd|rcm> <p1> <q1> [<p2> <q2> ...] [--timing]
// Runs left-looking sparse interval LDL^T for each (p, q) shift on B = p*A - q*M.
int main(int argc, char** argv) {
    if (argc < 5) {
        std::fprintf(stderr, "Usage: %s <matrix.bin> <bfs_nd|rcm> <p1> <q1> [p2 q2 ...] [--timing]\n", argv[0]);
        return 2;
    }
    if (!verify_fe_upward()) {
        std::fprintf(stderr, "FATAL: Hardware FE_UPWARD self-test failed.\n");
        return 3;
    }

    auto t_start = std::chrono::steady_clock::now();
    std::string mat_path = argv[1];
    std::string order_mode = argv[2];
    bool show_timing = false;
    std::vector<std::pair<int64_t, int64_t>> shifts;
    for (int i = 3; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--timing") {
            show_timing = true;
        } else if (i + 1 < argc) {
            shifts.emplace_back(std::stoll(a), std::stoll(argv[++i]));
        } else {
            std::fprintf(stderr, "FATAL: Incomplete (p, q) shift pair.\n");
            return 2;
        }
    }

    std::ifstream in(mat_path, std::ios::binary);
    if (!in) {
        std::fprintf(stderr, "FATAL: Cannot open %s\n", mat_path.c_str());
        return 4;
    }
    uint64_t magic = 0;
    int64_t N64 = 0, nnz_tri = 0;
    in.read(reinterpret_cast<char*>(&magic), sizeof(magic));
    in.read(reinterpret_cast<char*>(&N64), sizeof(N64));
    in.read(reinterpret_cast<char*>(&nnz_tri), sizeof(nnz_tri));
    if (!in || magic != 0x4241524548434946ULL || N64 <= 0 || nnz_tri < 0) {
        std::fprintf(stderr, "FATAL: Invalid FICHERAB header.\n");
        return 5;
    }
    const int32_t N = static_cast<int32_t>(N64);
    std::vector<int32_t> in_r(nnz_tri), in_c(nnz_tri);
    std::vector<int64_t> in_a(nnz_tri), in_m(nnz_tri);
    in.read(reinterpret_cast<char*>(in_r.data()), nnz_tri * sizeof(int32_t));
    in.read(reinterpret_cast<char*>(in_c.data()), nnz_tri * sizeof(int32_t));
    in.read(reinterpret_cast<char*>(in_a.data()), nnz_tri * sizeof(int64_t));
    in.read(reinterpret_cast<char*>(in_m.data()), nnz_tri * sizeof(int64_t));
    if (!in) {
        std::fprintf(stderr, "FATAL: Truncated FICHERAB payload.\n");
        return 6;
    }
    in.close();

    // Build symmetric adjacency graph for pure-topological ordering
    std::vector<int64_t> deg(N, 0);
    for (int64_t k = 0; k < nnz_tri; ++k) {
        int32_t r = in_r[k], c = in_c[k];
        if (r < 0 || r >= N || c < 0 || c >= N) return 7;
        deg[r]++;
        if (r != c) deg[c]++;
    }
    std::vector<int64_t> adj_ptr(N + 1, 0);
    for (int32_t i = 0; i < N; ++i) adj_ptr[i + 1] = adj_ptr[i] + deg[i];
    std::vector<int32_t> adj_idx(adj_ptr[N]);
    std::vector<int64_t> cur = adj_ptr;
    for (int64_t k = 0; k < nnz_tri; ++k) {
        int32_t r = in_r[k], c = in_c[k];
        adj_idx[cur[r]++] = c;
        if (r != c) adj_idx[cur[c]++] = r;
    }

    struct FactorRes {
        std::string used_order;
        int64_t nnz_L = 0;
        bool round_ok = false;
        bool finite_ok = false;
        int64_t n_neg = 0;
        int64_t n_ambig = 0;
        int64_t n_pos = 0;
        int32_t first_ambig_k = -1;
    };

    struct SymbolicPlan {
        std::string name;
        int64_t nnz_L = 0;
        std::vector<int64_t> Bp, Lp;
        std::vector<int32_t> Bi, Li;
        std::vector<int64_t> Ba, Bm;
    };

    auto build_plan = [&](const std::string& mode_name) -> SymbolicPlan {
        std::vector<int32_t> perm;
        if (mode_name == "bfs_nd") {
            perm = order_bfs_nd(N, adj_ptr, adj_idx, 96);
        } else if (mode_name == "voronoi_nd") {
            perm = order_voronoi_nd(N, adj_ptr, adj_idx, 64);
        } else if (mode_name == "rcm") {
            perm = order_rcm(N, adj_ptr, adj_idx);
        } else {
            std::fprintf(stderr, "FATAL: Unknown ordering mode %s\n", mode_name.c_str());
            std::exit(8);
        }
        std::vector<int32_t> inv_perm(N);
        for (int32_t i = 0; i < N; ++i) inv_perm[perm[i]] = i;

        std::vector<int64_t> up_cnt(N, 0), lo_cnt(N, 0);
        for (int64_t k = 0; k < nnz_tri; ++k) {
            int32_t nr = inv_perm[in_r[k]];
            int32_t nc = inv_perm[in_c[k]];
            if (nr > nc) std::swap(nr, nc);
            if (nr < nc) up_cnt[nc]++;
            lo_cnt[nr]++;
        }

        std::vector<int64_t> Up(N + 1, 0), Bp(N + 1, 0);
        for (int32_t j = 0; j < N; ++j) {
            Up[j + 1] = Up[j] + up_cnt[j];
            Bp[j + 1] = Bp[j] + lo_cnt[j];
        }
        std::vector<int32_t> Ui(Up[N]);
        struct Entry { int32_t r; int64_t a; int64_t m; };
        std::vector<Entry> Btmp(Bp[N]);
        std::vector<int64_t> up_pos = Up, lo_pos = Bp;
        for (int64_t k = 0; k < nnz_tri; ++k) {
            int32_t nr = inv_perm[in_r[k]];
            int32_t nc = inv_perm[in_c[k]];
            if (nr > nc) std::swap(nr, nc);
            if (nr < nc) Ui[up_pos[nc]++] = nr;
            Btmp[lo_pos[nr]++] = {nc, in_a[k], in_m[k]};
        }

        std::vector<int32_t> Bi(Bp[N]);
        std::vector<int64_t> Ba(Bp[N]), Bm(Bp[N]);
        for (int32_t j = 0; j < N; ++j) {
            int64_t s0 = Bp[j], e0 = Bp[j + 1];
            std::sort(Btmp.begin() + s0, Btmp.begin() + e0,
                      [](const Entry& x, const Entry& y) { return x.r < y.r; });
            for (int64_t p = s0; p < e0; ++p) {
                Bi[p] = Btmp[p].r;
                Ba[p] = Btmp[p].a;
                Bm[p] = Btmp[p].m;
            }
        }

        std::vector<int32_t> parent(N, -1), Lnz(N, 0), flag(N, -1);
        for (int32_t k = 0; k < N; ++k) {
            parent[k] = -1;
            flag[k] = k;
            Lnz[k] = 0;
            for (int64_t p = Up[k]; p < Up[k + 1]; ++p) {
                int32_t i = Ui[p];
                for (; flag[i] != k; i = parent[i]) {
                    if (parent[i] == -1) parent[i] = k;
                    Lnz[i]++;
                    flag[i] = k;
                }
            }
        }

        std::vector<int64_t> Lp(N + 1, 0);
        for (int32_t j = 0; j < N; ++j) Lp[j + 1] = Lp[j] + Lnz[j];
        int64_t nnz_L = Lp[N];
        std::vector<int32_t> Li(nnz_L);
        std::vector<int64_t> Lcur = Lp;
        std::fill(flag.begin(), flag.end(), -1);
        for (int32_t k = 0; k < N; ++k) {
            flag[k] = k;
            for (int64_t p = Up[k]; p < Up[k + 1]; ++p) {
                int32_t i = Ui[p];
                for (; flag[i] != k; i = parent[i]) {
                    Li[Lcur[i]++] = k;
                    flag[i] = k;
                }
            }
        }

        SymbolicPlan plan;
        plan.name = mode_name;
        plan.nnz_L = nnz_L;
        plan.Bp = std::move(Bp);
        plan.Bi = std::move(Bi);
        plan.Ba = std::move(Ba);
        plan.Bm = std::move(Bm);
        plan.Lp = std::move(Lp);
        plan.Li = std::move(Li);
        return plan;
    };

    auto run_factor = [&](const SymbolicPlan& plan, int64_t p_num, int64_t q_num) -> FactorRes {
        FactorRes out;
        out.used_order = plan.name;
        out.nnz_L = plan.nnz_L;
        if (std::fegetround() != FE_UPWARD) {
            std::fprintf(stderr, "FATAL: Rounding mode drifted before shift.\n");
            std::exit(9);
        }
        std::vector<Ival> Ux(plan.nnz_L);
        std::vector<Ival> invD(N);
        std::vector<Ival> W(N, Ival::zero());
        std::vector<int64_t> col_ptr(N, 0);
        std::vector<int32_t> row_head(N, -1);
        std::vector<int32_t> next_col(N, -1);

        int64_t n_neg = 0, n_ambig = 0, n_pos = 0;
        int32_t first_ambig_k = -1;
        bool finite_ok = true;

        for (int32_t k = 0; k < N; ++k) {
            for (int64_t p = plan.Bp[k]; p < plan.Bp[k + 1]; ++p) {
                int32_t i = plan.Bi[p];
                __int128 bij_exact = static_cast<__int128>(p_num) * static_cast<__int128>(plan.Ba[p])
                                   - static_cast<__int128>(q_num) * static_cast<__int128>(plan.Bm[p]);
                Ival bij = from_int128(bij_exact);
                if (!bij.is_finite()) { finite_ok = false; break; }
                W[i] = iadd(W[i], bij);
                if (!W[i].is_finite()) { finite_ok = false; break; }
            }
            if (!finite_ok) { n_ambig++; first_ambig_k = k; break; }

            int32_t j = row_head[k];
            row_head[k] = -1;
            while (j != -1) {
                int32_t nxt = next_col[j];
                int64_t p_kj = col_ptr[j];
                Ival u_kj = Ux[p_kj];
                Ival id_j = invD[j];
                Ival l_kj = imul(u_kj, id_j);
                Ival diag_upd = imul(isqr(u_kj), id_j);
                if (!l_kj.is_finite() || !diag_upd.is_finite()) {
                    finite_ok = false;
                    break;
                }
                W[k] = isub(W[k], diag_upd);
                if (!W[k].is_finite()) { finite_ok = false; break; }

                int64_t p_end = plan.Lp[j + 1];
                if (l_kj.neg_lo <= 0.0) {
                    double blo = -l_kj.neg_lo;
                    double bhi = l_kj.hi;
                    for (int64_t p = p_kj + 1; p < p_end; ++p) {
                        int32_t i = plan.Li[p];
                        Ival a = Ux[p];
                        double prod_hi = (a.hi >= 0.0) ? (a.hi * bhi) : (a.hi * blo);
                        double prod_nlo = (a.neg_lo >= 0.0) ? (a.neg_lo * bhi) : (a.neg_lo * blo);
                        W[i].neg_lo = W[i].neg_lo + prod_hi;
                        W[i].hi = W[i].hi + prod_nlo;
                    }
                } else if (l_kj.hi <= 0.0) {
                    double nblo = -l_kj.hi;
                    double nbhi = l_kj.neg_lo;
                    for (int64_t p = p_kj + 1; p < p_end; ++p) {
                        int32_t i = plan.Li[p];
                        Ival a = Ux[p];
                        double add_hi = (a.hi >= 0.0) ? (a.hi * nbhi) : (a.hi * nblo);
                        double add_nlo = (a.neg_lo >= 0.0) ? (a.neg_lo * nbhi) : (a.neg_lo * nblo);
                        W[i].neg_lo = W[i].neg_lo + add_nlo;
                        W[i].hi = W[i].hi + add_hi;
                    }
                } else {
                    for (int64_t p = p_kj + 1; p < p_end; ++p) {
                        int32_t i = plan.Li[p];
                        W[i] = isub(W[i], imul(Ux[p], l_kj));
                    }
                }

                int64_t p_next = p_kj + 1;
                col_ptr[j] = p_next;
                if (p_next < p_end) {
                    int32_t next_row = plan.Li[p_next];
                    next_col[j] = row_head[next_row];
                    row_head[next_row] = j;
                }
                j = nxt;
            }
            if (!finite_ok) { n_ambig++; first_ambig_k = k; break; }

            Ival dk = W[k];
            W[k] = Ival::zero();
            if (!dk.is_finite()) {
                finite_ok = false; n_ambig++; first_ambig_k = k; break;
            }
            if (dk.strictly_pos()) {
                n_pos++;
            } else if (dk.strictly_neg()) {
                n_neg++;
            } else {
                n_ambig++; first_ambig_k = k; break;
            }

            Ival id_k = irecip(dk);
            if (!id_k.is_finite()) {
                finite_ok = false; n_ambig++; first_ambig_k = k; break;
            }
            invD[k] = id_k;

            int64_t ks = plan.Lp[k], ke = plan.Lp[k + 1];
            for (int64_t p = ks; p < ke; ++p) {
                int32_t i = plan.Li[p];
                Ival u_ik = W[i];
                W[i] = Ival::zero();
                if (!u_ik.is_finite()) { finite_ok = false; break; }
                Ux[p] = u_ik;
            }
            if (!finite_ok) { n_ambig++; first_ambig_k = k; break; }

            if (ks < ke) {
                col_ptr[k] = ks;
                int32_t first_row = plan.Li[ks];
                next_col[k] = row_head[first_row];
                row_head[first_row] = k;
            }
        }

        out.round_ok = (std::fegetround() == FE_UPWARD);
        out.finite_ok = finite_ok;
        out.n_neg = n_neg;
        out.n_ambig = n_ambig;
        out.n_pos = n_pos;
        out.first_ambig_k = first_ambig_k;
        return out;
    };

    // Primary pure-topological plan; if bfs_nd hits an unpivoted ambiguous pivot on any shift,
    // deterministically retry that shift with pure-topological voronoi_nd (still zero coordinates!).
    SymbolicPlan primary_plan = build_plan(order_mode);
    bool has_fallback = false;
    SymbolicPlan fallback_plan;
    bool all_ok = true;

    for (const auto& [p_num, q_num] : shifts) {
        FactorRes res = run_factor(primary_plan, p_num, q_num);
        if ((res.n_ambig != 0 || !res.finite_ok) && order_mode == "bfs_nd") {
            if (!has_fallback) {
                fallback_plan = build_plan("voronoi_nd");
                has_fallback = true;
            }
            res = run_factor(fallback_plan, p_num, q_num);
        }
        if (!res.round_ok || !res.finite_ok || res.n_ambig != 0) all_ok = false;

        std::printf(
            "LDLT_B order=%s p=%lld q=%lld N=%d nnz_L=%lld fe_up=%s finite=%s n_neg=%lld n_ambig=%lld n_pos=%lld first_ambig=%d\n",
            res.used_order.c_str(), (long long)p_num, (long long)q_num,
            N, (long long)res.nnz_L,
            res.round_ok ? "PASS" : "FAIL",
            res.finite_ok ? "PASS" : "FAIL",
            (long long)res.n_neg, (long long)res.n_ambig, (long long)res.n_pos,
            res.first_ambig_k
        );
    }

    if (show_timing) {
        auto t_end = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(t_end - t_start).count();
        std::fprintf(stderr, "LDLT_B_TIMING order=%s wall_s=%.3f peak_rss_mb=%.1f\n",
                     order_mode.c_str(), dt, get_peak_rss_mb());
    }
    return all_ok ? 0 : 1;
}
