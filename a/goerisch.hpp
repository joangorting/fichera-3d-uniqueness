#pragma once
#pragma STDC FENV_ACCESS ON

#include "bigrat.hpp"
#include "ival.hpp"

#include <array>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace fver {

struct GoerischResult {
    Ival lam_lo;
    Ival lam_hi;
    double r_rel_hi = 0.0;
    int64_t n_elem = 0;
    int64_t n_primal = 0;
    int64_t n_flux_facets = 0;
};

static inline BigRat pow_rat(const BigRat& base, int exp) {
    BigRat r(1);
    for (int i = 0; i < exp; ++i) r = r * base;
    return r;
}

static inline Ival sym_quad_ival(const std::vector<Ival>& G, const std::vector<Ival>& x, size_t n) {
    Ival total = Ival::zero();
    for (size_t i = 0; i < n; ++i) {
        Ival xi = x[i];
        Ival diag = imul(G[i * n + i], isqr(xi));
        Ival off = Ival::zero();
        for (size_t j = i + 1; j < n; ++j) {
            off = iadd(off, imul(G[i * n + j], x[j]));
        }
        Ival two_off = imul(Ival::from_double_exact(2.0), imul(xi, off));
        total = iadd(total, iadd(diag, two_off));
    }
    return total;
}

// =============================================================================
// 2D L-Bend Goerisch-Temple Verifier (P2 primal + RT2 dual, magic LBEND2D2)
// =============================================================================

struct Ref2D {
    std::vector<Ival> M_p2;       // 6x6
    std::vector<Ival> K_p2[2];    // 6x6 each
    std::vector<Ival> G_rt2[2];   // 15x15 each
    std::vector<Ival> Div_2d;     // 6x15
};

static inline Ref2D build_ref_2d_exact() {
    // Reference right triangle T_hat = {1 >= x0 >= x1 >= 0}: v0=(0,0), v1=(1,0), v2=(1,1)
    const std::array<std::array<BigRat, 2>, 6> p2_nodes = {{
        {BigRat(0), BigRat(0)},
        {BigRat(1), BigRat(0)},
        {BigRat(1), BigRat(1)},
        {BigRat(1, 2), BigRat(0)},
        {BigRat(1, 2), BigRat(1, 2)},
        {BigRat(1), BigRat(1, 2)}
    }};
    const std::array<std::array<int, 2>, 6> mons2 = {{
        {0, 0}, {1, 0}, {0, 1}, {2, 0}, {1, 1}, {0, 2}
    }};
    std::vector<std::vector<BigRat>> V_p2(6, std::vector<BigRat>(6));
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            V_p2[i][j] = pow_rat(p2_nodes[i][0], mons2[j][0]) * pow_rat(p2_nodes[i][1], mons2[j][1]);
        }
    }
    auto C_p2 = exact_mat_inv(V_p2); // col j = monomial coeffs of phi_j

    auto int_mon2 = [](int a, int b) -> BigRat {
        return BigRat(1, static_cast<int64_t>(b + 1) * static_cast<int64_t>(a + b + 2));
    };

    // P3 monomials in 2D (10 monomials) for exact RT2 Gram matrix
    std::vector<std::array<int, 2>> mons3;
    for (int d = 0; d <= 3; ++d) {
        for (int a = d; a >= 0; --a) {
            mons3.push_back({a, d - a});
        }
    }
    auto m3_idx = [&](int a, int b) -> int {
        for (size_t i = 0; i < mons3.size(); ++i) {
            if (mons3[i][0] == a && mons3[i][1] == b) return static_cast<int>(i);
        }
        throw std::runtime_error("m3_idx out of range");
    };

    std::vector<std::vector<BigRat>> Gram3(10, std::vector<BigRat>(10));
    for (int i = 0; i < 10; ++i) {
        for (int j = 0; j < 10; ++j) {
            Gram3[i][j] = int_mon2(mons3[i][0] + mons3[j][0], mons3[i][1] + mons3[j][1]);
        }
    }

    // M_p2 and K_p2
    Ref2D ref;
    ref.M_p2.resize(36);
    ref.K_p2[0].resize(36);
    ref.K_p2[1].resize(36);
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            BigRat mij(0), k0(0), k1(0);
            for (int a = 0; a < 6; ++a) {
                for (int b = 0; b < 6; ++b) {
                    BigRat c = C_p2[a][i] * C_p2[b][j];
                    if (c.is_zero()) continue;
                    mij = mij + c * int_mon2(mons2[a][0] + mons2[b][0], mons2[a][1] + mons2[b][1]);
                    if (mons2[a][0] > 0 && mons2[b][0] > 0) {
                        k0 = k0 + c * BigRat(mons2[a][0] * mons2[b][0]) *
                             int_mon2(mons2[a][0] + mons2[b][0] - 2, mons2[a][1] + mons2[b][1]);
                    }
                    if (mons2[a][1] > 0 && mons2[b][1] > 0) {
                        k1 = k1 + c * BigRat(mons2[a][1] * mons2[b][1]) *
                             int_mon2(mons2[a][0] + mons2[b][0], mons2[a][1] + mons2[b][1] - 2);
                    }
                }
            }
            ref.M_p2[i * 6 + j] = mij.to_ival();
            ref.K_p2[0][i * 6 + j] = k0.to_ival();
            ref.K_p2[1][i * 6 + j] = k1.to_ival();
        }
    }

    // RT2 monomial basis (15): 0..5 (m,0), 6..11 (0,m), 12..14 (x0*h, x1*h)
    struct RtMon2 {
        bool has0, has1;
        std::array<int, 2> e0, e1;
    };
    std::vector<RtMon2> rt_mons;
    for (int i = 0; i < 6; ++i) rt_mons.push_back({true, false, mons2[i], {0, 0}});
    for (int i = 0; i < 6; ++i) rt_mons.push_back({false, true, {0, 0}, mons2[i]});
    const std::array<std::array<int, 2>, 3> hom2 = {{{2, 0}, {1, 1}, {0, 2}}};
    for (int i = 0; i < 3; ++i) {
        rt_mons.push_back({true, true, {hom2[i][0] + 1, hom2[i][1]}, {hom2[i][0], hom2[i][1] + 1}});
    }

    std::vector<std::vector<BigRat>> D_rt(15, std::vector<BigRat>(15));
    const std::array<BigRat, 3> ts = {BigRat(0), BigRat(1, 2), BigRat(1)};
    const std::array<std::array<BigRat, 2>, 3> nvecs = {{
        {BigRat(1), BigRat(0)},
        {BigRat(-1), BigRat(1)},
        {BigRat(0), BigRat(-1)}
    }};
    int row = 0;
    for (int f = 0; f < 3; ++f) {
        for (int k = 0; k < 3; ++k) {
            BigRat x0, x1;
            if (f == 0) { x0 = BigRat(1); x1 = ts[k]; }
            else if (f == 1) { x0 = ts[k]; x1 = ts[k]; }
            else { x0 = ts[k]; x1 = BigRat(0); }
            for (int j = 0; j < 15; ++j) {
                BigRat q0 = rt_mons[j].has0 ? (pow_rat(x0, rt_mons[j].e0[0]) * pow_rat(x1, rt_mons[j].e0[1])) : BigRat(0);
                BigRat q1 = rt_mons[j].has1 ? (pow_rat(x0, rt_mons[j].e1[0]) * pow_rat(x1, rt_mons[j].e1[1])) : BigRat(0);
                D_rt[row][j] = q0 * nvecs[f][0] + q1 * nvecs[f][1];
            }
            ++row;
        }
    }
    const std::array<std::array<int, 2>, 3> p1m = {{{0, 0}, {1, 0}, {0, 1}}};
    for (int comp = 0; comp < 2; ++comp) {
        for (int pm = 0; pm < 3; ++pm) {
            for (int j = 0; j < 15; ++j) {
                if (comp == 0 && rt_mons[j].has0) {
                    D_rt[row][j] = int_mon2(rt_mons[j].e0[0] + p1m[pm][0], rt_mons[j].e0[1] + p1m[pm][1]);
                } else if (comp == 1 && rt_mons[j].has1) {
                    D_rt[row][j] = int_mon2(rt_mons[j].e1[0] + p1m[pm][0], rt_mons[j].e1[1] + p1m[pm][1]);
                }
            }
            ++row;
        }
    }
    auto C_rt = exact_mat_inv(D_rt);

    // G_rt2[alpha] = E_b^T * Gram3 * E_b
    for (int alpha = 0; alpha < 2; ++alpha) {
        std::vector<std::vector<BigRat>> E_b(10, std::vector<BigRat>(15));
        for (int j = 0; j < 15; ++j) {
            for (int i = 0; i < 15; ++i) {
                if (C_rt[i][j].is_zero()) continue;
                if (alpha == 0 && rt_mons[i].has0) {
                    int idx = m3_idx(rt_mons[i].e0[0], rt_mons[i].e0[1]);
                    E_b[idx][j] = E_b[idx][j] + C_rt[i][j];
                } else if (alpha == 1 && rt_mons[i].has1) {
                    int idx = m3_idx(rt_mons[i].e1[0], rt_mons[i].e1[1]);
                    E_b[idx][j] = E_b[idx][j] + C_rt[i][j];
                }
            }
        }
        // GE = Gram3 * E_b (10 x 15)
        std::vector<std::vector<BigRat>> GE(10, std::vector<BigRat>(15));
        for (int r = 0; r < 10; ++r) {
            for (int c = 0; c < 15; ++c) {
                BigRat s(0);
                for (int k = 0; k < 10; ++k) {
                    if (!E_b[k][c].is_zero()) s = s + Gram3[r][k] * E_b[k][c];
                }
                GE[r][c] = s;
            }
        }
        ref.G_rt2[alpha].resize(15 * 15);
        for (int i = 0; i < 15; ++i) {
            for (int j = 0; j < 15; ++j) {
                BigRat s(0);
                for (int k = 0; k < 10; ++k) {
                    if (!E_b[k][i].is_zero() && !GE[k][j].is_zero()) s = s + E_b[k][i] * GE[k][j];
                }
                ref.G_rt2[alpha][i * 15 + j] = s.to_ival();
            }
        }
    }

    // Div_2d (6 x 15) = Div_mon * C_rt
    std::vector<std::vector<BigRat>> Div_mon(6, std::vector<BigRat>(15));
    for (int j = 0; j < 15; ++j) {
        for (int k = 0; k < 6; ++k) {
            BigRat val(0);
            if (rt_mons[j].has0 && rt_mons[j].e0[0] > 0) {
                val = val + BigRat(rt_mons[j].e0[0]) *
                      pow_rat(p2_nodes[k][0], rt_mons[j].e0[0] - 1) *
                      pow_rat(p2_nodes[k][1], rt_mons[j].e0[1]);
            }
            if (rt_mons[j].has1 && rt_mons[j].e1[1] > 0) {
                val = val + BigRat(rt_mons[j].e1[1]) *
                      pow_rat(p2_nodes[k][0], rt_mons[j].e1[0]) *
                      pow_rat(p2_nodes[k][1], rt_mons[j].e1[1] - 1);
            }
            Div_mon[k][j] = val;
        }
    }
    ref.Div_2d.resize(6 * 15);
    for (int k = 0; k < 6; ++k) {
        for (int j = 0; j < 15; ++j) {
            BigRat s(0);
            for (int i = 0; i < 15; ++i) {
                if (!Div_mon[k][i].is_zero() && !C_rt[i][j].is_zero()) s = s + Div_mon[k][i] * C_rt[i][j];
            }
            ref.Div_2d[k * 15 + j] = s.to_ival();
        }
    }
    return ref;
}

static inline GoerischResult verify_lbend_2d(const std::string& path, const Ref2D* ref_in = nullptr) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("Cannot open 2D witness file");
    uint64_t magic = 0;
    int64_t L_ub = 0, denom = 0, n_knots = 0, idx0 = 0, n_p2 = 0, n_flux_edges = 0, n_tri = 0;
    in.read(reinterpret_cast<char*>(&magic), sizeof(magic));
    in.read(reinterpret_cast<char*>(&L_ub), sizeof(L_ub));
    in.read(reinterpret_cast<char*>(&denom), sizeof(denom));
    in.read(reinterpret_cast<char*>(&n_knots), sizeof(n_knots));
    in.read(reinterpret_cast<char*>(&idx0), sizeof(idx0));
    in.read(reinterpret_cast<char*>(&n_p2), sizeof(n_p2));
    in.read(reinterpret_cast<char*>(&n_flux_edges), sizeof(n_flux_edges));
    in.read(reinterpret_cast<char*>(&n_tri), sizeof(n_tri));
    if (!in || magic != 0x324432444E45424CULL) {
        throw std::runtime_error("Invalid 2D witness header/magic");
    }
    std::vector<int64_t> knots_num(n_knots);
    std::vector<double> u_wit(n_p2);
    std::vector<double> qe_wit(n_flux_edges * 3);
    std::vector<double> qi_wit(n_tri * 6);
    in.read(reinterpret_cast<char*>(knots_num.data()), n_knots * sizeof(int64_t));
    in.read(reinterpret_cast<char*>(u_wit.data()), n_p2 * sizeof(double));
    in.read(reinterpret_cast<char*>(qe_wit.data()), n_flux_edges * 3 * sizeof(double));
    in.read(reinterpret_cast<char*>(qi_wit.data()), n_tri * 6 * sizeof(double));
    if (!in) throw std::runtime_error("Truncated 2D witness file");
    if (in.peek() != std::ifstream::traits_type::eof()) {
        throw std::runtime_error("Trailing bytes in 2D witness file");
    }

    if (denom <= 0 || idx0 <= 0 || idx0 >= n_knots - 1 || L_ub <= 0) {
        throw std::runtime_error("Invalid 2D knot parameters");
    }
    if (knots_num[0] != -denom || knots_num[idx0] != 0 || knots_num[n_knots - 1] != L_ub * denom) {
        throw std::runtime_error("Invalid 2D knot endpoints");
    }
    for (int64_t i = 0; i + 1 < n_knots; ++i) {
        if (knots_num[i] >= knots_num[i + 1]) throw std::runtime_error("Non-increasing 2D knots");
    }
    for (double v : u_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 2D u_wit");
    for (double v : qe_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 2D qe_wit");
    for (double v : qi_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 2D qi_wit");

    Ref2D ref_owned;
    const Ref2D& ref = ref_in ? *ref_in : (ref_owned = build_ref_2d_exact());
    const int64_t M = n_knots - 1;
    std::vector<Ival> hs(M);
    Ival denom_i = Ival::from_int64(denom);
    for (int64_t i = 0; i < M; ++i) {
        hs[i] = idiv(Ival::from_int64(knots_num[i + 1] - knots_num[i]), denom_i);
    }

    struct Tri2 {
        std::array<std::array<int, 2>, 3> v;
        int perm;
    };
    std::vector<Tri2> tris;
    for (int i0 = 0; i0 < idx0; ++i0) {
        for (int i1 = i0; i1 < M; ++i1) {
            if (i0 < i1) tris.push_back({{{{i0, i1}, {i0 + 1, i1}, {i0 + 1, i1 + 1}}}, 0});
            tris.push_back({{{{i0, i1}, {i0, i1 + 1}, {i0 + 1, i1 + 1}}}, 1});
        }
    }
    if (static_cast<int64_t>(tris.size()) != n_tri) {
        throw std::runtime_error("2D triangle count mismatch");
    }

    // Reconstruct P2 DOF map and edge flux map deterministically
    const int64_t s2 = 2 * M + 1;
    const int64_t s1 = M + 1;
    std::unordered_map<int64_t, int32_t> p2_map;
    std::vector<std::array<int32_t, 6>> tri_p2(n_tri);
    std::unordered_map<int64_t, int32_t> edge_map;
    std::vector<int8_t> edge_type;
    std::vector<int32_t> edge_touch;
    std::vector<int32_t> edge_sign_sum;
    std::vector<std::array<int32_t, 3>> tri_edges(n_tri);
    std::vector<std::array<int8_t, 3>> tri_signs(n_tri);

    auto vid1 = [&](const std::array<int, 2>& v) -> int64_t {
        return static_cast<int64_t>(v[0]) * s1 + static_cast<int64_t>(v[1]);
    };

    for (int64_t t = 0; t < n_tri; ++t) {
        const auto& vs = tris[t].v;
        std::array<std::array<int, 2>, 6> pts2 = {{
            {2 * vs[0][0], 2 * vs[0][1]},
            {2 * vs[1][0], 2 * vs[1][1]},
            {2 * vs[2][0], 2 * vs[2][1]},
            {vs[0][0] + vs[1][0], vs[0][1] + vs[1][1]},
            {vs[0][0] + vs[2][0], vs[0][1] + vs[2][1]},
            {vs[1][0] + vs[2][0], vs[1][1] + vs[2][1]}
        }};
        for (int loc = 0; loc < 6; ++loc) {
            int a = pts2[loc][0], b = pts2[loc][1];
            bool is_dir = (a == 0) || (a == 2 * idx0 && b >= 2 * idx0) || (b == 2 * M);
            if (is_dir) {
                tri_p2[t][loc] = -1;
            } else {
                int64_t key = static_cast<int64_t>(a) * s2 + static_cast<int64_t>(b);
                auto it = p2_map.find(key);
                if (it == p2_map.end()) {
                    int32_t id = static_cast<int32_t>(p2_map.size());
                    p2_map.emplace(key, id);
                    tri_p2[t][loc] = id;
                } else {
                    tri_p2[t][loc] = it->second;
                }
            }
        }
        static constexpr int le[3][3] = {{1, 2, 0}, {0, 2, 1}, {0, 1, 2}};
        for (int f = 0; f < 3; ++f) {
            const auto& va = vs[le[f][0]];
            const auto& vb = vs[le[f][1]];
            const auto& vo = vs[le[f][2]];
            int64_t id_a = vid1(va), id_b = vid1(vb);
            if (!(id_a < id_b)) throw std::runtime_error("2D edge not canonically sorted");
            int64_t key = id_a * (s1 * s1) + id_b;
            auto it = edge_map.find(key);
            int32_t eid;
            if (it == edge_map.end()) {
                eid = static_cast<int32_t>(edge_type.size());
                edge_map.emplace(key, eid);
                bool is_pd = (va[0] == 0 && vb[0] == 0)
                          || (va[0] == idx0 && vb[0] == idx0 && va[1] >= idx0 && vb[1] >= idx0);
                bool is_nm = (va[0] == va[1] && vb[0] == vb[1]) || (va[1] == M && vb[1] == M);
                edge_type.push_back(is_pd ? 2 : (is_nm ? 1 : 0));
                edge_touch.push_back(0);
                edge_sign_sum.push_back(0);
            } else {
                eid = it->second;
            }
            int dx = vb[0] - va[0], dy = vb[1] - va[1];
            int ox = vo[0] - va[0], oy = vo[1] - va[1];
            int dot = ox * dy - oy * dx;
            if (dot == 0) throw std::runtime_error("Degenerate 2D triangle");
            int8_t sgn = (dot < 0) ? 1 : -1;
            tri_edges[t][f] = eid;
            tri_signs[t][f] = sgn;
            edge_touch[eid]++;
            edge_sign_sum[eid] += sgn;
        }
    }
    if (static_cast<int64_t>(p2_map.size()) != n_p2) {
        throw std::runtime_error("2D P2 DOF count mismatch");
    }
    // Verify flux continuity topology: interior edges touched twice with opposite signs (+1 + -1 = 0)
    std::vector<int32_t> fei(edge_type.size(), -1);
    int32_t fe_cnt = 0;
    for (size_t eid = 0; eid < edge_type.size(); ++eid) {
        if (edge_type[eid] == 0) {
            if (edge_touch[eid] != 2 || edge_sign_sum[eid] != 0) {
                throw std::runtime_error("2D interior edge orientation/continuity check failed");
            }
        } else {
            if (edge_touch[eid] != 1) {
                throw std::runtime_error("2D boundary edge touch count failed");
            }
        }
        if (edge_type[eid] != 1) {
            fei[eid] = fe_cnt++;
        }
    }
    if (fe_cnt != n_flux_edges) {
        throw std::runtime_error("2D flux edge count mismatch");
    }

    Ival norm_u_sq = Ival::zero();
    Ival norm_du_sq = Ival::zero();
    Ival norm_q_sq = Ival::zero();
    Ival norm_r_sq = Ival::zero();

    std::vector<Ival> u_loc(6), q_loc(15), r_loc(6);
    for (int64_t t = 0; t < n_tri; ++t) {
        int i0 = tris[t].v[0][0], i1 = tris[t].v[0][1];
        Ival ha = (tris[t].perm == 0) ? hs[i0] : hs[i1];
        Ival hb = (tris[t].perm == 0) ? hs[i1] : hs[i0];
        Ival det = imul(ha, hb);
        Ival inv_det = irecip(det);
        Ival r0 = idiv(hb, ha);
        Ival r1 = idiv(ha, hb);

        for (int i = 0; i < 6; ++i) {
            int32_t d = tri_p2[t][i];
            u_loc[i] = (d >= 0) ? Ival::from_double_exact(u_wit[d]) : Ival::zero();
        }
        for (int f = 0; f < 3; ++f) {
            int32_t idx = fei[tri_edges[t][f]];
            int8_t sgn = tri_signs[t][f];
            for (int k = 0; k < 3; ++k) {
                if (idx >= 0) {
                    double v = qe_wit[static_cast<size_t>(idx) * 3 + k];
                    q_loc[3 * f + k] = Ival::from_double_exact((sgn > 0) ? v : -v);
                } else {
                    q_loc[3 * f + k] = Ival::zero();
                }
            }
        }
        for (int k = 0; k < 6; ++k) {
            q_loc[9 + k] = Ival::from_double_exact(qi_wit[static_cast<size_t>(t) * 6 + k]);
        }

        for (int k = 0; k < 6; ++k) {
            Ival dq = Ival::zero();
            for (int j = 0; j < 15; ++j) {
                dq = iadd(dq, imul(ref.Div_2d[k * 15 + j], q_loc[j]));
            }
            r_loc[k] = iadd(u_loc[k], imul(inv_det, dq));
        }

        Ival uu = sym_quad_ival(ref.M_p2, u_loc, 6);
        Ival ku0 = sym_quad_ival(ref.K_p2[0], u_loc, 6);
        Ival ku1 = sym_quad_ival(ref.K_p2[1], u_loc, 6);
        Ival gq0 = sym_quad_ival(ref.G_rt2[0], q_loc, 15);
        Ival gq1 = sym_quad_ival(ref.G_rt2[1], q_loc, 15);
        Ival rr = sym_quad_ival(ref.M_p2, r_loc, 6);
        if (rr.neg_lo > 0.0) rr.neg_lo = 0.0; // M_p2 SPD => r^T M r >= 0

        norm_u_sq = iadd(norm_u_sq, imul(det, uu));
        norm_du_sq = iadd(norm_du_sq, iadd(imul(r0, ku0), imul(r1, ku1)));
        norm_q_sq = iadd(norm_q_sq, iadd(imul(r1, gq0), imul(r0, gq1)));
        norm_r_sq = iadd(norm_r_sq, imul(det, rr));
    }

    if (!norm_u_sq.strictly_pos() || !norm_du_sq.strictly_pos() ||
        !norm_q_sq.strictly_pos() || !norm_r_sq.is_finite()) {
        throw std::runtime_error("2D Goerisch-Temple norms invalid/non-finite");
    }
    Ival pi = pi_ival();
    Ival rho = isqr(pi);
    Ival lam_tilde = idiv(norm_du_sq, norm_u_sq);
    Ival norm_u = isqrt(norm_u_sq);
    Ival norm_q = isqrt(norm_q_sq);
    Ival norm_r = isqrt(norm_r_sq);
    Ival c_fried = idiv(Ival::from_int64(2 * (L_ub + 1)), pi);
    Ival eta_eff = idiv(iadd(norm_q, imul(c_fried, norm_r)), norm_u);
    Ival num_gt = isub(rho, lam_tilde);
    Ival den_gt = isub(imul(rho, isqr(eta_eff)), Ival::one());
    if (!num_gt.strictly_pos() || !den_gt.strictly_pos()) {
        throw std::runtime_error("2D Goerisch-Temple hypothesis violated");
    }
    Ival lam_lo = idiv(num_gt, den_gt);
    if (!lam_lo.is_finite() || !lam_tilde.is_finite()) {
        throw std::runtime_error("2D Goerisch-Temple non-finite bound");
    }
    double r_rel_hi = idiv(norm_r, norm_u).hi;
    if (!(r_rel_hi <= 1e-10)) {
        throw std::runtime_error("2D Layer residual ||r||/||u|| exceeds 1e-10");
    }
    GoerischResult out;
    out.lam_lo = lam_lo;
    out.lam_hi = lam_tilde;
    out.r_rel_hi = r_rel_hi;
    out.n_elem = n_tri;
    out.n_primal = n_p2;
    out.n_flux_facets = n_flux_edges;
    return out;
}

// =============================================================================
// 3D Theorem B Goerisch-Temple Verifier (P3 primal + RT3 dual, magic THMB3DP3)
// =============================================================================

struct Ref3D {
    std::vector<Ival> M_p3;       // 20x20
    std::vector<Ival> K_p3[3];    // 20x20 each
    std::vector<Ival> G_rt3[3];   // 70x70 each
    std::vector<Ival> Div_3d;     // 20x70
};

static inline Ref3D build_ref_3d_exact() {
    const std::array<std::array<BigRat, 3>, 4> vs = {{
        {BigRat(0), BigRat(0), BigRat(0)},
        {BigRat(1), BigRat(0), BigRat(0)},
        {BigRat(1), BigRat(1), BigRat(0)},
        {BigRat(1), BigRat(1), BigRat(1)}
    }};
    static constexpr int p3_edges[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    static constexpr int p3_faces[4][3] = {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}};
    std::vector<std::array<BigRat, 3>> p3_nodes(vs.begin(), vs.end());
    for (int e = 0; e < 6; ++e) {
        int a = p3_edges[e][0], b = p3_edges[e][1];
        std::array<BigRat, 3> p1, p2;
        for (int k = 0; k < 3; ++k) {
            p1[k] = (BigRat(2) * vs[a][k] + vs[b][k]) / BigRat(3);
            p2[k] = (vs[a][k] + BigRat(2) * vs[b][k]) / BigRat(3);
        }
        p3_nodes.push_back(p1);
        p3_nodes.push_back(p2);
    }
    for (int f = 0; f < 4; ++f) {
        int a = p3_faces[f][0], b = p3_faces[f][1], c = p3_faces[f][2];
        std::array<BigRat, 3> pc;
        for (int k = 0; k < 3; ++k) pc[k] = (vs[a][k] + vs[b][k] + vs[c][k]) / BigRat(3);
        p3_nodes.push_back(pc);
    }

    std::vector<std::array<int, 3>> mons3;
    for (int d = 0; d <= 3; ++d) {
        for (int a = d; a >= 0; --a) {
            for (int b = d - a; b >= 0; --b) {
                mons3.push_back({a, b, d - a - b});
            }
        }
    }
    std::vector<std::vector<BigRat>> V_p3(20, std::vector<BigRat>(20));
    for (int i = 0; i < 20; ++i) {
        for (int j = 0; j < 20; ++j) {
            V_p3[i][j] = pow_rat(p3_nodes[i][0], mons3[j][0])
                       * pow_rat(p3_nodes[i][1], mons3[j][1])
                       * pow_rat(p3_nodes[i][2], mons3[j][2]);
        }
    }
    auto C_p3 = exact_mat_inv(V_p3);

    auto int_mon3 = [](int a, int b, int c) -> BigRat {
        return BigRat(1, static_cast<int64_t>(c + 1) * static_cast<int64_t>(b + c + 2) * static_cast<int64_t>(a + b + c + 3));
    };

    Ref3D ref;
    ref.M_p3.resize(400);
    for (int a = 0; a < 3; ++a) ref.K_p3[a].resize(400);

    // Precompute monomial Gram matrix for P3 (20x20)
    std::vector<std::vector<BigRat>> G3_m(20, std::vector<BigRat>(20));
    std::vector<std::vector<BigRat>> G3_d[3];
    for (int alpha = 0; alpha < 3; ++alpha) G3_d[alpha].assign(20, std::vector<BigRat>(20));
    for (int a = 0; a < 20; ++a) {
        for (int b = 0; b < 20; ++b) {
            G3_m[a][b] = int_mon3(mons3[a][0] + mons3[b][0], mons3[a][1] + mons3[b][1], mons3[a][2] + mons3[b][2]);
            for (int alpha = 0; alpha < 3; ++alpha) {
                int ea = mons3[a][alpha], eb = mons3[b][alpha];
                if (ea > 0 && eb > 0) {
                    int e[3] = {mons3[a][0] + mons3[b][0], mons3[a][1] + mons3[b][1], mons3[a][2] + mons3[b][2]};
                    e[alpha] -= 2;
                    G3_d[alpha][a][b] = BigRat(ea * eb) * int_mon3(e[0], e[1], e[2]);
                }
            }
        }
    }
    auto quad_C = [&](const std::vector<std::vector<BigRat>>& Gm, std::vector<Ival>& out) {
        std::vector<std::vector<BigRat>> GC(20, std::vector<BigRat>(20));
        for (int r = 0; r < 20; ++r) {
            for (int c = 0; c < 20; ++c) {
                BigRat s(0);
                for (int k = 0; k < 20; ++k) {
                    if (!C_p3[k][c].is_zero() && !Gm[r][k].is_zero()) s = s + Gm[r][k] * C_p3[k][c];
                }
                GC[r][c] = s;
            }
        }
        for (int i = 0; i < 20; ++i) {
            for (int j = 0; j < 20; ++j) {
                BigRat s(0);
                for (int k = 0; k < 20; ++k) {
                    if (!C_p3[k][i].is_zero() && !GC[k][j].is_zero()) s = s + C_p3[k][i] * GC[k][j];
                }
                out[i * 20 + j] = s.to_ival();
            }
        }
    };
    quad_C(G3_m, ref.M_p3);
    for (int alpha = 0; alpha < 3; ++alpha) quad_C(G3_d[alpha], ref.K_p3[alpha]);

    // RT3 monomial basis (70): 3*20 + 10
    struct RtMon3 {
        bool has[3];
        std::array<int, 3> e[3];
    };
    std::vector<RtMon3> rt_mons;
    for (int comp = 0; comp < 3; ++comp) {
        for (int i = 0; i < 20; ++i) {
            RtMon3 m = {{false, false, false}, {{{0, 0, 0}}, {{0, 0, 0}}, {{0, 0, 0}}}};
            m.has[comp] = true;
            m.e[comp] = mons3[i];
            rt_mons.push_back(m);
        }
    }
    for (const auto& h : mons3) {
        if (h[0] + h[1] + h[2] == 3) {
            RtMon3 m = {{true, true, true}, {
                {{h[0] + 1, h[1], h[2]}},
                {{h[0], h[1] + 1, h[2]}},
                {{h[0], h[1], h[2] + 1}}
            }};
            rt_mons.push_back(m);
        }
    }

    const std::array<std::array<BigRat, 3>, 4> nvecs = {{
        {BigRat(1), BigRat(0), BigRat(0)},
        {BigRat(-1), BigRat(1), BigRat(0)},
        {BigRat(0), BigRat(-1), BigRat(1)},
        {BigRat(0), BigRat(0), BigRat(-1)}
    }};
    std::vector<std::vector<BigRat>> D_rt(70, std::vector<BigRat>(70));
    int row = 0;
    for (int f = 0; f < 4; ++f) {
        const auto& va = vs[p3_faces[f][0]];
        const auto& vb = vs[p3_faces[f][1]];
        const auto& vc = vs[p3_faces[f][2]];
        std::array<std::array<BigRat, 3>, 10> fnodes;
        fnodes[0] = va; fnodes[1] = vb; fnodes[2] = vc;
        for (int k = 0; k < 3; ++k) {
            fnodes[3][k] = (BigRat(2) * va[k] + vb[k]) / BigRat(3);
            fnodes[4][k] = (va[k] + BigRat(2) * vb[k]) / BigRat(3);
            fnodes[5][k] = (BigRat(2) * va[k] + vc[k]) / BigRat(3);
            fnodes[6][k] = (va[k] + BigRat(2) * vc[k]) / BigRat(3);
            fnodes[7][k] = (BigRat(2) * vb[k] + vc[k]) / BigRat(3);
            fnodes[8][k] = (vb[k] + BigRat(2) * vc[k]) / BigRat(3);
            fnodes[9][k] = (va[k] + vb[k] + vc[k]) / BigRat(3);
        }
        for (int p = 0; p < 10; ++p) {
            for (int j = 0; j < 70; ++j) {
                BigRat s(0);
                for (int c = 0; c < 3; ++c) {
                    if (rt_mons[j].has[c] && !nvecs[f][c].is_zero()) {
                        s = s + nvecs[f][c]
                              * pow_rat(fnodes[p][0], rt_mons[j].e[c][0])
                              * pow_rat(fnodes[p][1], rt_mons[j].e[c][1])
                              * pow_rat(fnodes[p][2], rt_mons[j].e[c][2]);
                    }
                }
                D_rt[row][j] = s;
            }
            ++row;
        }
    }
    for (int comp = 0; comp < 3; ++comp) {
        for (const auto& pm : mons3) {
            if (pm[0] + pm[1] + pm[2] <= 2) {
                for (int j = 0; j < 70; ++j) {
                    if (rt_mons[j].has[comp]) {
                        D_rt[row][j] = int_mon3(
                            rt_mons[j].e[comp][0] + pm[0],
                            rt_mons[j].e[comp][1] + pm[1],
                            rt_mons[j].e[comp][2] + pm[2]
                        );
                    }
                }
                ++row;
            }
        }
    }
    auto C_rt = exact_mat_inv(D_rt);

    // P4 monomials (35) and Gram4 (35x35)
    std::vector<std::array<int, 3>> mons4;
    for (int d = 0; d <= 4; ++d) {
        for (int a = d; a >= 0; --a) {
            for (int b = d - a; b >= 0; --b) {
                mons4.push_back({a, b, d - a - b});
            }
        }
    }
    auto m4_idx = [&](const std::array<int, 3>& e) -> int {
        for (size_t i = 0; i < mons4.size(); ++i) {
            if (mons4[i] == e) return static_cast<int>(i);
        }
        throw std::runtime_error("m4_idx out of range");
    };
    std::vector<std::vector<BigRat>> Gram4(35, std::vector<BigRat>(35));
    for (int i = 0; i < 35; ++i) {
        for (int j = 0; j < 35; ++j) {
            Gram4[i][j] = int_mon3(mons4[i][0] + mons4[j][0], mons4[i][1] + mons4[j][1], mons4[i][2] + mons4[j][2]);
        }
    }

    for (int alpha = 0; alpha < 3; ++alpha) {
        std::vector<std::vector<BigRat>> E_b(35, std::vector<BigRat>(70));
        for (int i = 0; i < 70; ++i) {
            if (!rt_mons[i].has[alpha]) continue;
            int idx = m4_idx(rt_mons[i].e[alpha]);
            for (int j = 0; j < 70; ++j) {
                if (!C_rt[i][j].is_zero()) E_b[idx][j] = E_b[idx][j] + C_rt[i][j];
            }
        }
        std::vector<std::vector<BigRat>> GE(35, std::vector<BigRat>(70));
        for (int r = 0; r < 35; ++r) {
            for (int c = 0; c < 70; ++c) {
                BigRat s(0);
                for (int k = 0; k < 35; ++k) {
                    if (!E_b[k][c].is_zero()) s = s + Gram4[r][k] * E_b[k][c];
                }
                GE[r][c] = s;
            }
        }
        ref.G_rt3[alpha].resize(70 * 70);
        for (int i = 0; i < 70; ++i) {
            for (int j = i; j < 70; ++j) {
                BigRat s(0);
                for (int k = 0; k < 35; ++k) {
                    if (!E_b[k][i].is_zero() && !GE[k][j].is_zero()) s = s + E_b[k][i] * GE[k][j];
                }
                Ival iv = s.to_ival();
                ref.G_rt3[alpha][i * 70 + j] = iv;
                ref.G_rt3[alpha][j * 70 + i] = iv;
            }
        }
    }

    std::vector<std::vector<BigRat>> Div_mon(20, std::vector<BigRat>(70));
    for (int j = 0; j < 70; ++j) {
        for (int k = 0; k < 20; ++k) {
            BigRat val(0);
            for (int c = 0; c < 3; ++c) {
                if (rt_mons[j].has[c] && rt_mons[j].e[c][c] > 0) {
                    int e[3] = {rt_mons[j].e[c][0], rt_mons[j].e[c][1], rt_mons[j].e[c][2]};
                    int mult = e[c];
                    e[c] -= 1;
                    val = val + BigRat(mult)
                          * pow_rat(p3_nodes[k][0], e[0])
                          * pow_rat(p3_nodes[k][1], e[1])
                          * pow_rat(p3_nodes[k][2], e[2]);
                }
            }
            Div_mon[k][j] = val;
        }
    }
    ref.Div_3d.resize(20 * 70);
    for (int k = 0; k < 20; ++k) {
        for (int j = 0; j < 70; ++j) {
            BigRat s(0);
            for (int i = 0; i < 70; ++i) {
                if (!Div_mon[k][i].is_zero() && !C_rt[i][j].is_zero()) s = s + Div_mon[k][i] * C_rt[i][j];
            }
            ref.Div_3d[k * 70 + j] = s.to_ival();
        }
    }
    return ref;
}

static inline GoerischResult verify_thmb_3d(const std::string& path, Ival lam_star_lo, const Ref3D* ref_in = nullptr) {
    if (!lam_star_lo.strictly_pos()) throw std::runtime_error("Invalid lam_star_lo input");
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("Cannot open 3D witness file");
    uint64_t magic = 0;
    int64_t R_ub = 0, denom = 0, n_knots = 0, idx0 = 0, n_p3 = 0, n_flux_faces = 0, n_tet = 0;
    in.read(reinterpret_cast<char*>(&magic), sizeof(magic));
    in.read(reinterpret_cast<char*>(&R_ub), sizeof(R_ub));
    in.read(reinterpret_cast<char*>(&denom), sizeof(denom));
    in.read(reinterpret_cast<char*>(&n_knots), sizeof(n_knots));
    in.read(reinterpret_cast<char*>(&idx0), sizeof(idx0));
    in.read(reinterpret_cast<char*>(&n_p3), sizeof(n_p3));
    in.read(reinterpret_cast<char*>(&n_flux_faces), sizeof(n_flux_faces));
    in.read(reinterpret_cast<char*>(&n_tet), sizeof(n_tet));
    if (!in || magic != 0x33504433424D4854ULL) {
        throw std::runtime_error("Invalid 3D witness header/magic");
    }
    std::vector<int64_t> knots_num(n_knots);
    std::vector<double> u_wit(n_p3);
    std::vector<double> qf_wit(n_flux_faces * 10);
    std::vector<double> qi_wit(n_tet * 30);
    in.read(reinterpret_cast<char*>(knots_num.data()), n_knots * sizeof(int64_t));
    in.read(reinterpret_cast<char*>(u_wit.data()), n_p3 * sizeof(double));
    in.read(reinterpret_cast<char*>(qf_wit.data()), n_flux_faces * 10 * sizeof(double));
    in.read(reinterpret_cast<char*>(qi_wit.data()), n_tet * 30 * sizeof(double));
    if (!in) throw std::runtime_error("Truncated 3D witness file");
    if (in.peek() != std::ifstream::traits_type::eof()) {
        throw std::runtime_error("Trailing bytes in 3D witness file");
    }

    if (denom <= 0 || idx0 <= 0 || idx0 >= n_knots - 1 || R_ub <= 0) {
        throw std::runtime_error("Invalid 3D knot parameters");
    }
    if (knots_num[0] != -denom || knots_num[idx0] != 0 || knots_num[n_knots - 1] != R_ub * denom) {
        throw std::runtime_error("Invalid 3D knot endpoints");
    }
    for (int64_t i = 0; i + 1 < n_knots; ++i) {
        if (knots_num[i] >= knots_num[i + 1]) throw std::runtime_error("Non-increasing 3D knots");
    }
    for (double v : u_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 3D u_wit");
    for (double v : qf_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 3D qf_wit");
    for (double v : qi_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 3D qi_wit");

    Ref3D ref_owned;
    const Ref3D& ref = ref_in ? *ref_in : (ref_owned = build_ref_3d_exact());
    const int64_t M = n_knots - 1;
    std::vector<Ival> hs(M);
    Ival denom_i = Ival::from_int64(denom);
    for (int64_t i = 0; i < M; ++i) {
        hs[i] = idiv(Ival::from_int64(knots_num[i + 1] - knots_num[i]), denom_i);
    }

    static constexpr int PERMS[6][3] = {
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    };
    struct Tet3 {
        std::array<std::array<int, 3>, 4> v;
        int perm;
    };
    std::vector<Tet3> tets;
    tets.reserve(static_cast<size_t>(n_tet));
    for (int i0 = 0; i0 < idx0; ++i0) {
        for (int i1 = i0; i1 < M; ++i1) {
            for (int i2 = i1; i2 < M; ++i2) {
                for (int pid = 0; pid < 6; ++pid) {
                    const int* p = PERMS[pid];
                    int c[3] = {4 * i0 + 1, 4 * i1 + 1, 4 * i2 + 1};
                    c[p[0]] += 2;
                    c[p[1]] += 1;
                    if (!(c[0] < c[1] && c[1] < c[2])) continue;
                    Tet3 tet;
                    tet.perm = pid;
                    tet.v[0] = {i0, i1, i2};
                    tet.v[1] = tet.v[0]; tet.v[1][p[0]] += 1;
                    tet.v[2] = tet.v[1]; tet.v[2][p[1]] += 1;
                    tet.v[3] = tet.v[2]; tet.v[3][p[2]] += 1;
                    tets.push_back(tet);
                }
            }
        }
    }
    if (static_cast<int64_t>(tets.size()) != n_tet) {
        throw std::runtime_error("3D tetrahedron count mismatch");
    }

    static constexpr int p3_edges[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    static constexpr int fdefs[4][4] = {{1, 2, 3, 0}, {0, 2, 3, 1}, {0, 1, 3, 2}, {0, 1, 2, 3}};
    const int64_t s3 = 3 * M + 1;
    const int64_t s1 = M + 1;
    if (s1 * s1 * s1 >= (1LL << 21)) throw std::runtime_error("3D grid stride overflow");

    auto vid1 = [&](const std::array<int, 3>& v) -> uint64_t {
        return (static_cast<uint64_t>(v[0]) * static_cast<uint64_t>(s1) + static_cast<uint64_t>(v[1]))
             * static_cast<uint64_t>(s1) + static_cast<uint64_t>(v[2]);
    };

    std::unordered_map<int64_t, int32_t> p3_map;
    p3_map.reserve(static_cast<size_t>(n_p3) * 2);
    std::vector<std::array<int32_t, 20>> tet_p3(n_tet);

    std::unordered_map<uint64_t, int32_t> face_map;
    face_map.reserve(static_cast<size_t>(n_flux_faces) * 2);
    std::vector<int8_t> face_type;
    std::vector<int32_t> face_touch;
    std::vector<int32_t> face_sign_sum;
    std::vector<std::array<int32_t, 4>> tet_faces(n_tet);
    std::vector<std::array<int8_t, 4>> tet_signs(n_tet);

    for (int64_t t = 0; t < n_tet; ++t) {
        const auto& vs = tets[t].v;
        std::array<std::array<int, 3>, 20> pts3;
        for (int i = 0; i < 4; ++i) {
            pts3[i] = {3 * vs[i][0], 3 * vs[i][1], 3 * vs[i][2]};
        }
        int idx_p = 4;
        for (int e = 0; e < 6; ++e) {
            int a = p3_edges[e][0], b = p3_edges[e][1];
            pts3[idx_p++] = {2 * vs[a][0] + vs[b][0], 2 * vs[a][1] + vs[b][1], 2 * vs[a][2] + vs[b][2]};
            pts3[idx_p++] = {vs[a][0] + 2 * vs[b][0], vs[a][1] + 2 * vs[b][1], vs[a][2] + 2 * vs[b][2]};
        }
        for (int f = 0; f < 4; ++f) {
            int a = fdefs[f][0], b = fdefs[f][1], c = fdefs[f][2];
            pts3[idx_p++] = {vs[a][0] + vs[b][0] + vs[c][0],
                             vs[a][1] + vs[b][1] + vs[c][1],
                             vs[a][2] + vs[b][2] + vs[c][2]};
        }
        for (int loc = 0; loc < 20; ++loc) {
            int a = pts3[loc][0], b = pts3[loc][1], c = pts3[loc][2];
            bool is_dir = (a == 0 || b == 0 || c == 0
                        || a == 3 * M || b == 3 * M || c == 3 * M
                        || (a == 3 * idx0 && b >= 3 * idx0 && c >= 3 * idx0)
                        || (b == 3 * idx0 && a >= 3 * idx0 && c >= 3 * idx0)
                        || (c == 3 * idx0 && a >= 3 * idx0 && b >= 3 * idx0));
            if (is_dir) {
                tet_p3[t][loc] = -1;
            } else {
                int64_t key = (static_cast<int64_t>(a) * s3 + static_cast<int64_t>(b)) * s3 + static_cast<int64_t>(c);
                auto it = p3_map.find(key);
                if (it == p3_map.end()) {
                    int32_t id = static_cast<int32_t>(p3_map.size());
                    p3_map.emplace(key, id);
                    tet_p3[t][loc] = id;
                } else {
                    tet_p3[t][loc] = it->second;
                }
            }
        }
        for (int f = 0; f < 4; ++f) {
            const auto& va = vs[fdefs[f][0]];
            const auto& vb = vs[fdefs[f][1]];
            const auto& vc = vs[fdefs[f][2]];
            const auto& vo = vs[fdefs[f][3]];
            uint64_t ia = vid1(va), ib = vid1(vb), ic = vid1(vc);
            if (!(ia < ib && ib < ic)) throw std::runtime_error("3D face vertices not canonically sorted");
            uint64_t key = (ia << 42) | (ib << 21) | ic;
            auto it = face_map.find(key);
            int32_t fid;
            if (it == face_map.end()) {
                fid = static_cast<int32_t>(face_type.size());
                face_map.emplace(key, fid);
                bool is_pd = (va[0] == 0 && vb[0] == 0 && vc[0] == 0)
                          || (va[1] == 0 && vb[1] == 0 && vc[1] == 0)
                          || (va[2] == 0 && vb[2] == 0 && vc[2] == 0)
                          || (va[0] == idx0 && vb[0] == idx0 && vc[0] == idx0 &&
                              va[1] >= idx0 && vb[1] >= idx0 && vc[1] >= idx0 &&
                              va[2] >= idx0 && vb[2] >= idx0 && vc[2] >= idx0)
                          || (va[1] == idx0 && vb[1] == idx0 && vc[1] == idx0 &&
                              va[0] >= idx0 && vb[0] >= idx0 && vc[0] >= idx0 &&
                              va[2] >= idx0 && vb[2] >= idx0 && vc[2] >= idx0)
                          || (va[2] == idx0 && vb[2] == idx0 && vc[2] == idx0 &&
                              va[0] >= idx0 && vb[0] >= idx0 && vc[0] >= idx0 &&
                              va[1] >= idx0 && vb[1] >= idx0 && vc[1] >= idx0);
                bool is_nm = (va[0] == va[1] && vb[0] == vb[1] && vc[0] == vc[1])
                          || (va[1] == va[2] && vb[1] == vb[2] && vc[1] == vc[2])
                          || (va[0] == M && vb[0] == M && vc[0] == M)
                          || (va[1] == M && vb[1] == M && vc[1] == M)
                          || (va[2] == M && vb[2] == M && vc[2] == M);
                face_type.push_back(is_pd ? 2 : (is_nm ? 1 : 0));
                face_touch.push_back(0);
                face_sign_sum.push_back(0);
            } else {
                fid = it->second;
            }
            int ux = vb[0] - va[0], uy = vb[1] - va[1], uz = vb[2] - va[2];
            int wx = vc[0] - va[0], wy = vc[1] - va[1], wz = vc[2] - va[2];
            int nx = uy * wz - uz * wy, ny = uz * wx - ux * wz, nz = ux * wy - uy * wx;
            int dot = (vo[0] - va[0]) * nx + (vo[1] - va[1]) * ny + (vo[2] - va[2]) * nz;
            if (dot == 0) throw std::runtime_error("Degenerate 3D tetrahedron");
            int8_t sgn = (dot < 0) ? 1 : -1;
            tet_faces[t][f] = fid;
            tet_signs[t][f] = sgn;
            face_touch[fid]++;
            face_sign_sum[fid] += sgn;
        }
    }
    if (static_cast<int64_t>(p3_map.size()) != n_p3) {
        throw std::runtime_error("3D P3 DOF count mismatch");
    }
    std::vector<int32_t> ffi(face_type.size(), -1);
    int32_t ff_cnt = 0;
    for (size_t fid = 0; fid < face_type.size(); ++fid) {
        if (face_type[fid] == 0) {
            if (face_touch[fid] != 2 || face_sign_sum[fid] != 0) {
                throw std::runtime_error("3D interior face orientation/continuity check failed");
            }
        } else {
            if (face_touch[fid] != 1) {
                throw std::runtime_error("3D boundary face touch count failed");
            }
        }
        if (face_type[fid] != 1) {
            ffi[fid] = ff_cnt++;
        }
    }
    if (ff_cnt != n_flux_faces) {
        throw std::runtime_error("3D flux face count mismatch");
    }

    Ival norm_u_sq = Ival::zero();
    Ival norm_du_sq = Ival::zero();
    Ival norm_q_sq = Ival::zero();
    Ival norm_r_sq = Ival::zero();

    std::vector<Ival> u_loc(20), q_loc(70), r_loc(20);
    for (int64_t t = 0; t < n_tet; ++t) {
        const auto& v0 = tets[t].v[0];
        const int* p = PERMS[tets[t].perm];
        Ival hraw[3] = {hs[v0[0]], hs[v0[1]], hs[v0[2]]};
        Ival ha = hraw[p[0]], hb = hraw[p[1]], hc = hraw[p[2]];
        Ival det = imul(imul(ha, hb), hc);
        Ival inv_det = irecip(det);
        Ival w_du[3] = {idiv(imul(hb, hc), ha), idiv(imul(ha, hc), hb), idiv(imul(ha, hb), hc)};
        Ival w_q[3] = {idiv(ha, imul(hb, hc)), idiv(hb, imul(ha, hc)), idiv(hc, imul(ha, hb))};

        for (int i = 0; i < 20; ++i) {
            int32_t d = tet_p3[t][i];
            u_loc[i] = (d >= 0) ? Ival::from_double_exact(u_wit[d]) : Ival::zero();
        }
        for (int f = 0; f < 4; ++f) {
            int32_t idx = ffi[tet_faces[t][f]];
            int8_t sgn = tet_signs[t][f];
            for (int k = 0; k < 10; ++k) {
                if (idx >= 0) {
                    double v = qf_wit[static_cast<size_t>(idx) * 10 + k];
                    q_loc[10 * f + k] = Ival::from_double_exact((sgn > 0) ? v : -v);
                } else {
                    q_loc[10 * f + k] = Ival::zero();
                }
            }
        }
        for (int k = 0; k < 30; ++k) {
            q_loc[40 + k] = Ival::from_double_exact(qi_wit[static_cast<size_t>(t) * 30 + k]);
        }

        for (int k = 0; k < 20; ++k) {
            Ival dq = Ival::zero();
            for (int j = 0; j < 70; ++j) {
                dq = iadd(dq, imul(ref.Div_3d[k * 70 + j], q_loc[j]));
            }
            r_loc[k] = iadd(u_loc[k], imul(inv_det, dq));
        }

        Ival uu = sym_quad_ival(ref.M_p3, u_loc, 20);
        Ival rr = sym_quad_ival(ref.M_p3, r_loc, 20);
        if (rr.neg_lo > 0.0) rr.neg_lo = 0.0;
        norm_u_sq = iadd(norm_u_sq, imul(det, uu));
        norm_r_sq = iadd(norm_r_sq, imul(det, rr));
        for (int a = 0; a < 3; ++a) {
            norm_du_sq = iadd(norm_du_sq, imul(w_du[a], sym_quad_ival(ref.K_p3[a], u_loc, 20)));
            norm_q_sq = iadd(norm_q_sq, imul(w_q[a], sym_quad_ival(ref.G_rt3[a], q_loc, 70)));
        }
    }

    if (!norm_u_sq.strictly_pos() || !norm_du_sq.strictly_pos() ||
        !norm_q_sq.strictly_pos() || !norm_r_sq.is_finite()) {
        throw std::runtime_error("3D Goerisch-Temple norms invalid/non-finite");
    }
    Ival pi = pi_ival();
    Ival rho = lam_star_lo;
    Ival lam_tilde = idiv(norm_du_sq, norm_u_sq);
    Ival norm_u = isqrt(norm_u_sq);
    Ival norm_q = isqrt(norm_q_sq);
    Ival norm_r = isqrt(norm_r_sq);
    Ival c_fried = idiv(Ival::from_int64(2 * (R_ub + 1)), pi);
    Ival eta_eff = idiv(iadd(norm_q, imul(c_fried, norm_r)), norm_u);
    Ival num_gt = isub(rho, lam_tilde);
    Ival den_gt = isub(imul(rho, isqr(eta_eff)), Ival::one());
    if (!num_gt.strictly_pos() || !den_gt.strictly_pos()) {
        throw std::runtime_error("3D Goerisch-Temple hypothesis violated");
    }
    Ival lam_lo = idiv(num_gt, den_gt);
    if (!lam_lo.is_finite() || !lam_tilde.is_finite()) {
        throw std::runtime_error("3D Goerisch-Temple non-finite bound");
    }
    double r_rel_hi = idiv(norm_r, norm_u).hi;
    if (!(r_rel_hi <= 1e-10)) {
        throw std::runtime_error("3D Layer residual ||r||/||u|| exceeds 1e-10");
    }
    GoerischResult out;
    out.lam_lo = lam_lo;
    out.lam_hi = lam_tilde;
    out.r_rel_hi = r_rel_hi;
    out.n_elem = n_tet;
    out.n_primal = n_p3;
    out.n_flux_facets = n_flux_faces;
    return out;
}

// =============================================================================
// 2D Cross Goerisch-Temple Verifier (P2 primal + RT2 dual, magic CROSS2D2)
// =============================================================================

static inline GoerischResult verify_cross_2d(const std::string& path, const Ref2D* ref_in = nullptr) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("Cannot open 2D Cross witness file");
    uint64_t magic = 0;
    int64_t L_ub = 0, denom = 0, n_knots = 0, idx_half = 0, n_p2 = 0, n_flux_edges = 0, n_tri = 0;
    in.read(reinterpret_cast<char*>(&magic), sizeof(magic));
    in.read(reinterpret_cast<char*>(&L_ub), sizeof(L_ub));
    in.read(reinterpret_cast<char*>(&denom), sizeof(denom));
    in.read(reinterpret_cast<char*>(&n_knots), sizeof(n_knots));
    in.read(reinterpret_cast<char*>(&idx_half), sizeof(idx_half));
    in.read(reinterpret_cast<char*>(&n_p2), sizeof(n_p2));
    in.read(reinterpret_cast<char*>(&n_flux_edges), sizeof(n_flux_edges));
    in.read(reinterpret_cast<char*>(&n_tri), sizeof(n_tri));
    if (!in || magic != 0x32443253534F5243ULL) {
        throw std::runtime_error("Invalid 2D Cross witness header/magic");
    }
    std::vector<int64_t> knots_num(n_knots);
    std::vector<double> u_wit(n_p2);
    std::vector<double> qe_wit(n_flux_edges * 3);
    std::vector<double> qi_wit(n_tri * 6);
    in.read(reinterpret_cast<char*>(knots_num.data()), n_knots * sizeof(int64_t));
    in.read(reinterpret_cast<char*>(u_wit.data()), n_p2 * sizeof(double));
    in.read(reinterpret_cast<char*>(qe_wit.data()), n_flux_edges * 3 * sizeof(double));
    in.read(reinterpret_cast<char*>(qi_wit.data()), n_tri * 6 * sizeof(double));
    if (!in) throw std::runtime_error("Truncated 2D Cross witness file");
    if (in.peek() != std::ifstream::traits_type::eof()) {
        throw std::runtime_error("Trailing bytes in 2D Cross witness file");
    }

    if (denom <= 0 || (denom % 2) != 0 || idx_half <= 0 || idx_half >= n_knots - 1 || L_ub <= 0) {
        throw std::runtime_error("Invalid 2D Cross knot parameters");
    }
    if (knots_num[0] != 0 || knots_num[idx_half] != denom / 2 || knots_num[n_knots - 1] != L_ub * denom) {
        throw std::runtime_error("Invalid 2D Cross knot endpoints");
    }
    for (int64_t i = 0; i + 1 < n_knots; ++i) {
        if (knots_num[i] >= knots_num[i + 1]) throw std::runtime_error("Non-increasing 2D Cross knots");
    }
    for (double v : u_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 2D Cross u_wit");
    for (double v : qe_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 2D Cross qe_wit");
    for (double v : qi_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 2D Cross qi_wit");

    Ref2D ref_owned;
    const Ref2D& ref = ref_in ? *ref_in : (ref_owned = build_ref_2d_exact());
    const int64_t M = n_knots - 1;
    std::vector<Ival> hs(M);
    Ival denom_i = Ival::from_int64(denom);
    for (int64_t i = 0; i < M; ++i) {
        hs[i] = idiv(Ival::from_int64(knots_num[i + 1] - knots_num[i]), denom_i);
    }

    struct Tri2 {
        std::array<std::array<int, 2>, 3> v;
        int perm;
    };
    std::vector<Tri2> tris;
    for (int i0 = 0; i0 < idx_half; ++i0) {
        for (int i1 = i0; i1 < M; ++i1) {
            if (i0 < i1) tris.push_back({{{{i0, i1}, {i0 + 1, i1}, {i0 + 1, i1 + 1}}}, 0});
            tris.push_back({{{{i0, i1}, {i0, i1 + 1}, {i0 + 1, i1 + 1}}}, 1});
        }
    }
    if (static_cast<int64_t>(tris.size()) != n_tri) {
        throw std::runtime_error("2D Cross triangle count mismatch");
    }

    const int64_t s2 = 2 * M + 1;
    const int64_t s1 = M + 1;
    std::unordered_map<int64_t, int32_t> p2_map;
    std::vector<std::array<int32_t, 6>> tri_p2(n_tri);
    std::unordered_map<int64_t, int32_t> edge_map;
    std::vector<int8_t> edge_type;
    std::vector<int32_t> edge_touch;
    std::vector<int32_t> edge_sign_sum;
    std::vector<std::array<int32_t, 3>> tri_edges(n_tri);
    std::vector<std::array<int8_t, 3>> tri_signs(n_tri);

    auto vid1 = [&](const std::array<int, 2>& v) -> int64_t {
        return static_cast<int64_t>(v[0]) * s1 + static_cast<int64_t>(v[1]);
    };

    for (int64_t t = 0; t < n_tri; ++t) {
        const auto& vs = tris[t].v;
        std::array<std::array<int, 2>, 6> pts2 = {{
            {2 * vs[0][0], 2 * vs[0][1]},
            {2 * vs[1][0], 2 * vs[1][1]},
            {2 * vs[2][0], 2 * vs[2][1]},
            {vs[0][0] + vs[1][0], vs[0][1] + vs[1][1]},
            {vs[0][0] + vs[2][0], vs[0][1] + vs[2][1]},
            {vs[1][0] + vs[2][0], vs[1][1] + vs[2][1]}
        }};
        for (int loc = 0; loc < 6; ++loc) {
            int a = pts2[loc][0], b = pts2[loc][1];
            bool is_dir = (a == 2 * idx_half) || (b == 2 * M);
            if (is_dir) {
                tri_p2[t][loc] = -1;
            } else {
                int64_t key = static_cast<int64_t>(a) * s2 + static_cast<int64_t>(b);
                auto it = p2_map.find(key);
                if (it == p2_map.end()) {
                    int32_t id = static_cast<int32_t>(p2_map.size());
                    p2_map.emplace(key, id);
                    tri_p2[t][loc] = id;
                } else {
                    tri_p2[t][loc] = it->second;
                }
            }
        }
        static constexpr int le[3][3] = {{1, 2, 0}, {0, 2, 1}, {0, 1, 2}};
        for (int f = 0; f < 3; ++f) {
            const auto& va = vs[le[f][0]];
            const auto& vb = vs[le[f][1]];
            const auto& vo = vs[le[f][2]];
            int64_t id_a = vid1(va), id_b = vid1(vb);
            if (!(id_a < id_b)) throw std::runtime_error("2D Cross edge not canonically sorted");
            int64_t key = id_a * (s1 * s1) + id_b;
            auto it = edge_map.find(key);
            int32_t eid;
            if (it == edge_map.end()) {
                eid = static_cast<int32_t>(edge_type.size());
                edge_map.emplace(key, eid);
                bool is_pd = (va[0] == idx_half && vb[0] == idx_half);
                bool is_nm = (va[0] == 0 && vb[0] == 0)
                          || (va[0] == va[1] && vb[0] == vb[1])
                          || (va[1] == M && vb[1] == M);
                edge_type.push_back(is_pd ? 2 : (is_nm ? 1 : 0));
                edge_touch.push_back(0);
                edge_sign_sum.push_back(0);
            } else {
                eid = it->second;
            }
            int dx = vb[0] - va[0], dy = vb[1] - va[1];
            int ox = vo[0] - va[0], oy = vo[1] - va[1];
            int dot = ox * dy - oy * dx;
            if (dot == 0) throw std::runtime_error("Degenerate 2D Cross triangle");
            int8_t sgn = (dot < 0) ? 1 : -1;
            tri_edges[t][f] = eid;
            tri_signs[t][f] = sgn;
            edge_touch[eid]++;
            edge_sign_sum[eid] += sgn;
        }
    }
    if (static_cast<int64_t>(p2_map.size()) != n_p2) {
        throw std::runtime_error("2D Cross P2 DOF count mismatch");
    }
    std::vector<int32_t> fei(edge_type.size(), -1);
    int32_t fe_cnt = 0;
    for (size_t eid = 0; eid < edge_type.size(); ++eid) {
        if (edge_type[eid] == 0) {
            if (edge_touch[eid] != 2 || edge_sign_sum[eid] != 0) {
                throw std::runtime_error("2D Cross interior edge orientation/continuity check failed");
            }
        } else {
            if (edge_touch[eid] != 1) {
                throw std::runtime_error("2D Cross boundary edge touch count failed");
            }
        }
        if (edge_type[eid] != 1) {
            fei[eid] = fe_cnt++;
        }
    }
    if (fe_cnt != n_flux_edges) {
        throw std::runtime_error("2D Cross flux edge count mismatch");
    }

    Ival norm_u_sq = Ival::zero();
    Ival norm_du_sq = Ival::zero();
    Ival norm_q_sq = Ival::zero();
    Ival norm_r_sq = Ival::zero();

    std::vector<Ival> u_loc(6), q_loc(15), r_loc(6);
    for (int64_t t = 0; t < n_tri; ++t) {
        int i0 = tris[t].v[0][0], i1 = tris[t].v[0][1];
        Ival ha = (tris[t].perm == 0) ? hs[i0] : hs[i1];
        Ival hb = (tris[t].perm == 0) ? hs[i1] : hs[i0];
        Ival det = imul(ha, hb);
        Ival inv_det = irecip(det);
        Ival r0 = idiv(hb, ha);
        Ival r1 = idiv(ha, hb);

        for (int i = 0; i < 6; ++i) {
            int32_t d = tri_p2[t][i];
            u_loc[i] = (d >= 0) ? Ival::from_double_exact(u_wit[d]) : Ival::zero();
        }
        for (int f = 0; f < 3; ++f) {
            int32_t idx = fei[tri_edges[t][f]];
            int8_t sgn = tri_signs[t][f];
            for (int k = 0; k < 3; ++k) {
                if (idx >= 0) {
                    double v = qe_wit[static_cast<size_t>(idx) * 3 + k];
                    q_loc[3 * f + k] = Ival::from_double_exact((sgn > 0) ? v : -v);
                } else {
                    q_loc[3 * f + k] = Ival::zero();
                }
            }
        }
        for (int k = 0; k < 6; ++k) {
            q_loc[9 + k] = Ival::from_double_exact(qi_wit[static_cast<size_t>(t) * 6 + k]);
        }

        for (int k = 0; k < 6; ++k) {
            Ival dq = Ival::zero();
            for (int j = 0; j < 15; ++j) {
                dq = iadd(dq, imul(ref.Div_2d[k * 15 + j], q_loc[j]));
            }
            r_loc[k] = iadd(u_loc[k], imul(inv_det, dq));
        }

        Ival uu = sym_quad_ival(ref.M_p2, u_loc, 6);
        Ival ku0 = sym_quad_ival(ref.K_p2[0], u_loc, 6);
        Ival ku1 = sym_quad_ival(ref.K_p2[1], u_loc, 6);
        Ival gq0 = sym_quad_ival(ref.G_rt2[0], q_loc, 15);
        Ival gq1 = sym_quad_ival(ref.G_rt2[1], q_loc, 15);
        Ival rr = sym_quad_ival(ref.M_p2, r_loc, 6);
        if (rr.neg_lo > 0.0) rr.neg_lo = 0.0;

        norm_u_sq = iadd(norm_u_sq, imul(det, uu));
        norm_du_sq = iadd(norm_du_sq, iadd(imul(r0, ku0), imul(r1, ku1)));
        norm_q_sq = iadd(norm_q_sq, iadd(imul(r1, gq0), imul(r0, gq1)));
        norm_r_sq = iadd(norm_r_sq, imul(det, rr));
    }

    if (!norm_u_sq.strictly_pos() || !norm_du_sq.strictly_pos() ||
        !norm_q_sq.strictly_pos() || !norm_r_sq.is_finite()) {
        throw std::runtime_error("2D Cross Goerisch-Temple norms invalid/non-finite");
    }
    Ival pi = pi_ival();
    Ival rho = isqr(pi);
    Ival lam_tilde = idiv(norm_du_sq, norm_u_sq);
    Ival norm_u = isqrt(norm_u_sq);
    Ival norm_q = isqrt(norm_q_sq);
    Ival norm_r = isqrt(norm_r_sq);
    double r_rel_hi = idiv(norm_r, norm_u).hi;
    if (!(r_rel_hi <= 1e-10)) {
        throw std::runtime_error("2D Cross residual ||r||/||u|| exceeds 1e-10");
    }
    // Global diagonal-fiber Poincare constant C_{F,cross,2D} = 2*sqrt(2)/pi
    Ival c_fried = idiv(imul(Ival::from_int64(2), isqrt(Ival::from_int64(2))), pi);
    Ival eta_eff = idiv(iadd(norm_q, imul(c_fried, norm_r)), norm_u);
    Ival num_gt = isub(rho, lam_tilde);
    Ival den_gt = isub(imul(rho, isqr(eta_eff)), Ival::one());
    if (!num_gt.strictly_pos() || !den_gt.strictly_pos()) {
        throw std::runtime_error("2D Cross Goerisch-Temple hypothesis violated");
    }
    Ival lam_lo = idiv(num_gt, den_gt);
    if (!lam_lo.is_finite() || !lam_tilde.is_finite()) {
        throw std::runtime_error("2D Cross Goerisch-Temple non-finite bound");
    }
    GoerischResult out;
    out.lam_lo = lam_lo;
    out.lam_hi = lam_tilde;
    out.r_rel_hi = r_rel_hi;
    out.n_elem = n_tri;
    out.n_primal = n_p2;
    out.n_flux_facets = n_flux_edges;
    return out;
}

// =============================================================================
// 3D Cross Theorem B Goerisch-Temple Verifier (P3 primal + RT3 dual, magic CROSS3P3)
// =============================================================================

static inline GoerischResult verify_cross_3d(const std::string& path, Ival lam_star_cross_lo,
                                             const Ref3D* ref_in = nullptr) {
    if (!lam_star_cross_lo.strictly_pos()) throw std::runtime_error("Invalid lam_star_cross_lo input");
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("Cannot open 3D Cross witness file");
    uint64_t magic = 0;
    int64_t L_ub = 0, denom = 0, n_knots = 0, idx_half = 0, n_p3 = 0, n_flux_faces = 0, n_tet = 0;
    in.read(reinterpret_cast<char*>(&magic), sizeof(magic));
    in.read(reinterpret_cast<char*>(&L_ub), sizeof(L_ub));
    in.read(reinterpret_cast<char*>(&denom), sizeof(denom));
    in.read(reinterpret_cast<char*>(&n_knots), sizeof(n_knots));
    in.read(reinterpret_cast<char*>(&idx_half), sizeof(idx_half));
    in.read(reinterpret_cast<char*>(&n_p3), sizeof(n_p3));
    in.read(reinterpret_cast<char*>(&n_flux_faces), sizeof(n_flux_faces));
    in.read(reinterpret_cast<char*>(&n_tet), sizeof(n_tet));
    if (!in || magic != 0x33503353534F5243ULL) {
        throw std::runtime_error("Invalid 3D Cross witness header/magic");
    }
    std::vector<int64_t> knots_num(n_knots);
    std::vector<double> u_wit(n_p3);
    std::vector<double> qf_wit(n_flux_faces * 10);
    std::vector<double> qi_wit(n_tet * 30);
    in.read(reinterpret_cast<char*>(knots_num.data()), n_knots * sizeof(int64_t));
    in.read(reinterpret_cast<char*>(u_wit.data()), n_p3 * sizeof(double));
    in.read(reinterpret_cast<char*>(qf_wit.data()), n_flux_faces * 10 * sizeof(double));
    in.read(reinterpret_cast<char*>(qi_wit.data()), n_tet * 30 * sizeof(double));
    if (!in) throw std::runtime_error("Truncated 3D Cross witness file");
    if (in.peek() != std::ifstream::traits_type::eof()) {
        throw std::runtime_error("Trailing bytes in 3D Cross witness file");
    }

    if (denom <= 0 || (denom % 2) != 0 || idx_half <= 0 || idx_half >= n_knots - 1 || L_ub <= 0) {
        throw std::runtime_error("Invalid 3D Cross knot parameters");
    }
    if (knots_num[0] != 0 || knots_num[idx_half] != denom / 2 || knots_num[n_knots - 1] != L_ub * denom) {
        throw std::runtime_error("Invalid 3D Cross knot endpoints");
    }
    for (int64_t i = 0; i + 1 < n_knots; ++i) {
        if (knots_num[i] >= knots_num[i + 1]) throw std::runtime_error("Non-increasing 3D Cross knots");
    }
    for (double v : u_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 3D Cross u_wit");
    for (double v : qf_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 3D Cross qf_wit");
    for (double v : qi_wit) if (!std::isfinite(v)) throw std::runtime_error("Non-finite 3D Cross qi_wit");

    Ref3D ref_owned;
    const Ref3D& ref = ref_in ? *ref_in : (ref_owned = build_ref_3d_exact());
    const int64_t M = n_knots - 1;
    std::vector<Ival> hs(M);
    Ival denom_i = Ival::from_int64(denom);
    for (int64_t i = 0; i < M; ++i) {
        hs[i] = idiv(Ival::from_int64(knots_num[i + 1] - knots_num[i]), denom_i);
    }

    static constexpr int PERMS[6][3] = {
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    };
    struct Tet3 {
        std::array<std::array<int, 3>, 4> v;
        int perm;
    };
    std::vector<Tet3> tets;
    tets.reserve(static_cast<size_t>(n_tet));
    for (int i0 = 0; i0 < idx_half; ++i0) {
        for (int i1 = i0; i1 < M; ++i1) {
            for (int i2 = i1; i2 < M; ++i2) {
                for (int pid = 0; pid < 6; ++pid) {
                    const int* p = PERMS[pid];
                    int c[3] = {4 * i0 + 1, 4 * i1 + 1, 4 * i2 + 1};
                    c[p[0]] += 2;
                    c[p[1]] += 1;
                    if (!(c[0] < c[1] && c[1] < c[2])) continue;
                    Tet3 tet;
                    tet.perm = pid;
                    tet.v[0] = {i0, i1, i2};
                    tet.v[1] = tet.v[0]; tet.v[1][p[0]] += 1;
                    tet.v[2] = tet.v[1]; tet.v[2][p[1]] += 1;
                    tet.v[3] = tet.v[2]; tet.v[3][p[2]] += 1;
                    tets.push_back(tet);
                }
            }
        }
    }
    if (static_cast<int64_t>(tets.size()) != n_tet) {
        throw std::runtime_error("3D Cross tetrahedron count mismatch");
    }

    static constexpr int p3_edges[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    static constexpr int fdefs[4][4] = {{1, 2, 3, 0}, {0, 2, 3, 1}, {0, 1, 3, 2}, {0, 1, 2, 3}};
    const int64_t s3 = 3 * M + 1;
    const int64_t s1 = M + 1;
    if (s1 * s1 * s1 >= (1LL << 21)) throw std::runtime_error("3D Cross grid stride overflow");

    auto vid1 = [&](const std::array<int, 3>& v) -> uint64_t {
        return (static_cast<uint64_t>(v[0]) * static_cast<uint64_t>(s1) + static_cast<uint64_t>(v[1]))
             * static_cast<uint64_t>(s1) + static_cast<uint64_t>(v[2]);
    };

    std::unordered_map<int64_t, int32_t> p3_map;
    p3_map.reserve(static_cast<size_t>(n_p3) * 2);
    std::vector<std::array<int32_t, 20>> tet_p3(n_tet);

    std::unordered_map<uint64_t, int32_t> face_map;
    face_map.reserve(static_cast<size_t>(n_flux_faces) * 2);
    std::vector<int8_t> face_type;
    std::vector<int32_t> face_touch;
    std::vector<int32_t> face_sign_sum;
    std::vector<std::array<int32_t, 4>> tet_faces(n_tet);
    std::vector<std::array<int8_t, 4>> tet_signs(n_tet);

    for (int64_t t = 0; t < n_tet; ++t) {
        const auto& vs = tets[t].v;
        std::array<std::array<int, 3>, 20> pts3;
        for (int i = 0; i < 4; ++i) {
            pts3[i] = {3 * vs[i][0], 3 * vs[i][1], 3 * vs[i][2]};
        }
        int idx_p = 4;
        for (int e = 0; e < 6; ++e) {
            int a = p3_edges[e][0], b = p3_edges[e][1];
            pts3[idx_p++] = {2 * vs[a][0] + vs[b][0], 2 * vs[a][1] + vs[b][1], 2 * vs[a][2] + vs[b][2]};
            pts3[idx_p++] = {vs[a][0] + 2 * vs[b][0], vs[a][1] + 2 * vs[b][1], vs[a][2] + 2 * vs[b][2]};
        }
        for (int f = 0; f < 4; ++f) {
            int a = fdefs[f][0], b = fdefs[f][1], c = fdefs[f][2];
            pts3[idx_p++] = {vs[a][0] + vs[b][0] + vs[c][0],
                             vs[a][1] + vs[b][1] + vs[c][1],
                             vs[a][2] + vs[b][2] + vs[c][2]};
        }
        for (int loc = 0; loc < 20; ++loc) {
            int a = pts3[loc][0], b = pts3[loc][1], c = pts3[loc][2];
            bool is_dir = (a == 3 * idx_half) || (c == 3 * M);
            if (is_dir) {
                tet_p3[t][loc] = -1;
            } else {
                int64_t key = (static_cast<int64_t>(a) * s3 + static_cast<int64_t>(b)) * s3 + static_cast<int64_t>(c);
                auto it = p3_map.find(key);
                if (it == p3_map.end()) {
                    int32_t id = static_cast<int32_t>(p3_map.size());
                    p3_map.emplace(key, id);
                    tet_p3[t][loc] = id;
                } else {
                    tet_p3[t][loc] = it->second;
                }
            }
        }
        for (int f = 0; f < 4; ++f) {
            const auto& va = vs[fdefs[f][0]];
            const auto& vb = vs[fdefs[f][1]];
            const auto& vc = vs[fdefs[f][2]];
            const auto& vo = vs[fdefs[f][3]];
            uint64_t ia = vid1(va), ib = vid1(vb), ic = vid1(vc);
            if (!(ia < ib && ib < ic)) throw std::runtime_error("3D Cross face vertices not canonically sorted");
            uint64_t key = (ia << 42) | (ib << 21) | ic;
            auto it = face_map.find(key);
            int32_t fid;
            if (it == face_map.end()) {
                fid = static_cast<int32_t>(face_type.size());
                face_map.emplace(key, fid);
                bool is_pd = (va[0] == idx_half && vb[0] == idx_half && vc[0] == idx_half);
                bool is_nm = (va[0] == 0 && vb[0] == 0 && vc[0] == 0)
                          || (va[0] == va[1] && vb[0] == vb[1] && vc[0] == vc[1])
                          || (va[1] == va[2] && vb[1] == vb[2] && vc[1] == vc[2])
                          || (va[2] == M && vb[2] == M && vc[2] == M);
                face_type.push_back(is_pd ? 2 : (is_nm ? 1 : 0));
                face_touch.push_back(0);
                face_sign_sum.push_back(0);
            } else {
                fid = it->second;
            }
            int ux = vb[0] - va[0], uy = vb[1] - va[1], uz = vb[2] - va[2];
            int wx = vc[0] - va[0], wy = vc[1] - va[1], wz = vc[2] - va[2];
            int nx = uy * wz - uz * wy, ny = uz * wx - ux * wz, nz = ux * wy - uy * wx;
            int dot = (vo[0] - va[0]) * nx + (vo[1] - va[1]) * ny + (vo[2] - va[2]) * nz;
            if (dot == 0) throw std::runtime_error("Degenerate 3D Cross tetrahedron");
            int8_t sgn = (dot < 0) ? 1 : -1;
            tet_faces[t][f] = fid;
            tet_signs[t][f] = sgn;
            face_touch[fid]++;
            face_sign_sum[fid] += sgn;
        }
    }
    if (static_cast<int64_t>(p3_map.size()) != n_p3) {
        throw std::runtime_error("3D Cross P3 DOF count mismatch");
    }
    std::vector<int32_t> ffi(face_type.size(), -1);
    int32_t ff_cnt = 0;
    for (size_t fid = 0; fid < face_type.size(); ++fid) {
        if (face_type[fid] == 0) {
            if (face_touch[fid] != 2 || face_sign_sum[fid] != 0) {
                throw std::runtime_error("3D Cross interior face orientation/continuity check failed");
            }
        } else {
            if (face_touch[fid] != 1) {
                throw std::runtime_error("3D Cross boundary face touch count failed");
            }
        }
        if (face_type[fid] != 1) {
            ffi[fid] = ff_cnt++;
        }
    }
    if (ff_cnt != n_flux_faces) {
        throw std::runtime_error("3D Cross flux face count mismatch");
    }

    Ival norm_u_sq = Ival::zero();
    Ival norm_du_sq = Ival::zero();
    Ival norm_q_sq = Ival::zero();
    Ival norm_r_sq = Ival::zero();

    std::vector<Ival> u_loc(20), q_loc(70), r_loc(20);
    for (int64_t t = 0; t < n_tet; ++t) {
        const auto& v0 = tets[t].v[0];
        const int* p = PERMS[tets[t].perm];
        Ival hraw[3] = {hs[v0[0]], hs[v0[1]], hs[v0[2]]};
        Ival ha = hraw[p[0]], hb = hraw[p[1]], hc = hraw[p[2]];
        Ival det = imul(imul(ha, hb), hc);
        Ival inv_det = irecip(det);
        Ival w_du[3] = {idiv(imul(hb, hc), ha), idiv(imul(ha, hc), hb), idiv(imul(ha, hb), hc)};
        Ival w_q[3] = {idiv(ha, imul(hb, hc)), idiv(hb, imul(ha, hc)), idiv(hc, imul(ha, hb))};

        for (int i = 0; i < 20; ++i) {
            int32_t d = tet_p3[t][i];
            u_loc[i] = (d >= 0) ? Ival::from_double_exact(u_wit[d]) : Ival::zero();
        }
        for (int f = 0; f < 4; ++f) {
            int32_t idx = ffi[tet_faces[t][f]];
            int8_t sgn = tet_signs[t][f];
            for (int k = 0; k < 10; ++k) {
                if (idx >= 0) {
                    double v = qf_wit[static_cast<size_t>(idx) * 10 + k];
                    q_loc[10 * f + k] = Ival::from_double_exact((sgn > 0) ? v : -v);
                } else {
                    q_loc[10 * f + k] = Ival::zero();
                }
            }
        }
        for (int k = 0; k < 30; ++k) {
            q_loc[40 + k] = Ival::from_double_exact(qi_wit[static_cast<size_t>(t) * 30 + k]);
        }

        for (int k = 0; k < 20; ++k) {
            Ival dq = Ival::zero();
            for (int j = 0; j < 70; ++j) {
                dq = iadd(dq, imul(ref.Div_3d[k * 70 + j], q_loc[j]));
            }
            r_loc[k] = iadd(u_loc[k], imul(inv_det, dq));
        }

        Ival uu = sym_quad_ival(ref.M_p3, u_loc, 20);
        Ival rr = sym_quad_ival(ref.M_p3, r_loc, 20);
        if (rr.neg_lo > 0.0) rr.neg_lo = 0.0;
        norm_u_sq = iadd(norm_u_sq, imul(det, uu));
        norm_r_sq = iadd(norm_r_sq, imul(det, rr));
        for (int a = 0; a < 3; ++a) {
            norm_du_sq = iadd(norm_du_sq, imul(w_du[a], sym_quad_ival(ref.K_p3[a], u_loc, 20)));
            norm_q_sq = iadd(norm_q_sq, imul(w_q[a], sym_quad_ival(ref.G_rt3[a], q_loc, 70)));
        }
    }

    if (!norm_u_sq.strictly_pos() || !norm_du_sq.strictly_pos() ||
        !norm_q_sq.strictly_pos() || !norm_r_sq.is_finite()) {
        throw std::runtime_error("3D Cross Goerisch-Temple norms invalid/non-finite");
    }
    Ival pi = pi_ival();
    Ival rho = lam_star_cross_lo;
    Ival lam_tilde = idiv(norm_du_sq, norm_u_sq);
    Ival norm_u = isqrt(norm_u_sq);
    Ival norm_q = isqrt(norm_q_sq);
    Ival norm_r = isqrt(norm_r_sq);
    double r_rel_hi = idiv(norm_r, norm_u).hi;
    if (!(r_rel_hi <= 1e-10)) {
        throw std::runtime_error("3D Cross residual ||r||/||u|| exceeds 1e-10");
    }
    // Global diagonal-fiber Poincare constant C_{F,cross,3D} = 3*sqrt(3)/pi
    Ival c_fried = idiv(imul(Ival::from_int64(3), isqrt(Ival::from_int64(3))), pi);
    Ival eta_eff = idiv(iadd(norm_q, imul(c_fried, norm_r)), norm_u);
    Ival num_gt = isub(rho, lam_tilde);
    Ival den_gt = isub(imul(rho, isqr(eta_eff)), Ival::one());
    if (!num_gt.strictly_pos() || !den_gt.strictly_pos()) {
        throw std::runtime_error("3D Cross Goerisch-Temple hypothesis violated");
    }
    Ival lam_lo = idiv(num_gt, den_gt);
    if (!lam_lo.is_finite() || !lam_tilde.is_finite()) {
        throw std::runtime_error("3D Cross Goerisch-Temple non-finite bound");
    }
    GoerischResult out;
    out.lam_lo = lam_lo;
    out.lam_hi = lam_tilde;
    out.r_rel_hi = r_rel_hi;
    out.n_elem = n_tet;
    out.n_primal = n_p3;
    out.n_flux_facets = n_flux_faces;
    return out;
}

} // namespace fver
