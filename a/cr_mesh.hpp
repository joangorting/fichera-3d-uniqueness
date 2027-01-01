#pragma once

#include "ldlt.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace fver {

static inline SymIntMatrix deduplicate_triplets(
    int32_t N,
    std::vector<std::array<int32_t, 3>> coords,
    const std::vector<std::tuple<int32_t, int32_t, int64_t, int64_t>>& trips
) {
    struct KeyVal {
        uint64_t key;
        int64_t a;
        int64_t m;
    };
    std::vector<KeyVal> kv;
    kv.reserve(trips.size());
    const uint64_t Nu = static_cast<uint64_t>(N);
    for (const auto& [r, c, a, m] : trips) {
        int32_t rr = r, cc = c;
        if (rr > cc) std::swap(rr, cc);
        kv.push_back({static_cast<uint64_t>(rr) * Nu + static_cast<uint64_t>(cc), a, m});
    }
    std::sort(kv.begin(), kv.end(), [](const KeyVal& x, const KeyVal& y) { return x.key < y.key; });

    SymIntMatrix out;
    out.N = N;
    out.coords = std::move(coords);
    for (size_t i = 0; i < kv.size();) {
        uint64_t k = kv[i].key;
        int64_t sa = 0, sm = 0;
        while (i < kv.size() && kv[i].key == k) {
            sa += kv[i].a;
            sm += kv[i].m;
            ++i;
        }
        if (sa != 0 || sm != 0) {
            out.row.push_back(static_cast<int32_t>(k / Nu));
            out.col.push_back(static_cast<int32_t>(k % Nu));
            out.a_val.push_back(sa);
            out.m_val.push_back(sm);
        }
    }
    return out;
}

// Assemble exact integer-scaled 2D Crouzeix-Raviart matrix on Omega_L^+ = {-1<x0<0, x0<x1<L}.
// Scale factor = 6*n^2:
//   A_loc_int = 12 * n^2 * G2_INT,   M_loc_int = I_3.
static inline SymIntMatrix assemble_2d_cr(int L, int n, bool is_odd) {
    static constexpr int64_t G2[3][3] = {
        { 1, -1,  0},
        {-1,  2, -1},
        { 0, -1,  1}
    };
    const int NL = L * n;
    const int64_t stride = NL + n + 1;

    auto vid = [&](int x0, int x1) -> int64_t {
        return static_cast<int64_t>(x0 + n) * stride + static_cast<int64_t>(x1 + n);
    };

    std::unordered_map<uint64_t, int32_t> edge_dof;
    std::vector<std::array<int32_t, 3>> coords;
    std::vector<std::array<int32_t, 3>> tri_dofs;

    auto add_tri = [&](std::array<int, 2> v0, std::array<int, 2> v1, std::array<int, 2> v2) {
        std::array<std::array<int, 2>, 3> vs = {v0, v1, v2};
        static constexpr int eidx[3][2] = {{1, 2}, {0, 2}, {0, 1}};
        std::array<int32_t, 3> dofs = {-1, -1, -1};
        for (int f = 0; f < 3; ++f) {
            auto va = vs[eidx[f][0]];
            auto vb = vs[eidx[f][1]];
            bool is_dir = (va[0] == -n && vb[0] == -n)
                       || (va[0] == 0 && vb[0] == 0 && va[1] >= 0 && vb[1] >= 0);
            if (is_odd && va[0] == va[1] && vb[0] == vb[1]) is_dir = true;
            if (!is_dir) {
                int64_t id0 = vid(va[0], va[1]);
                int64_t id1 = vid(vb[0], vb[1]);
                if (id0 > id1) std::swap(id0, id1);
                uint64_t key = (static_cast<uint64_t>(id0) << 32) | static_cast<uint64_t>(id1);
                auto it = edge_dof.find(key);
                if (it == edge_dof.end()) {
                    int32_t id = static_cast<int32_t>(coords.size());
                    edge_dof.emplace(key, id);
                    coords.push_back({va[0] + vb[0], va[1] + vb[1], 0});
                    dofs[f] = id;
                } else {
                    dofs[f] = it->second;
                }
            }
        }
        tri_dofs.push_back(dofs);
    };

    for (int i0 = -n; i0 < 0; ++i0) {
        for (int i1 = i0; i1 < NL; ++i1) {
            if (i0 < i1) add_tri({i0, i1}, {i0 + 1, i1}, {i0 + 1, i1 + 1});
            add_tri({i0, i1}, {i0, i1 + 1}, {i0 + 1, i1 + 1});
        }
    }

    const int32_t N = static_cast<int32_t>(coords.size());
    const int64_t a_scale = 12LL * static_cast<int64_t>(n) * static_cast<int64_t>(n);
    std::vector<std::tuple<int32_t, int32_t, int64_t, int64_t>> trips;
    trips.reserve(tri_dofs.size() * 6);
    for (const auto& d : tri_dofs) {
        for (int i = 0; i < 3; ++i) {
            if (d[i] < 0) continue;
            for (int j = i; j < 3; ++j) {
                if (d[j] < 0) continue;
                int64_t av = a_scale * G2[i][j];
                int64_t mv = (i == j) ? 1LL : 0LL;
                if (av != 0 || mv != 0) {
                    // For off-diagonal (i < j), each symmetric pair is added once in upper triangle.
                    trips.emplace_back(d[i], d[j], av, mv);
                }
            }
        }
    }
    return deduplicate_triplets(N, std::move(coords), trips);
}

// Assemble exact integer-scaled 3D Crouzeix-Raviart matrix on C_6 (!is_odd) or Lambda_R^+ (is_odd).
// Scale factor = 120 * n^3 * D:
//   A_loc_int = 180 * n^2 * a_num * G3_INT,   M_loc_int = m_num * M3_INT.
static inline SymIntMatrix assemble_3d_cr(
    int NR, int N_strip, int n,
    int64_t a_out_num, int64_t a_strip_num,
    int64_t m_out_num, int64_t m_strip_num,
    bool is_odd
) {
    static constexpr int64_t G3[4][4] = {
        { 1, -1,  0,  0},
        {-1,  2, -1,  0},
        { 0, -1,  2, -1},
        { 0,  0, -1,  1}
    };
    static constexpr int64_t M3[4][4] = {
        { 8, -1, -1, -1},
        {-1,  8, -1, -1},
        {-1, -1,  8, -1},
        {-1, -1, -1,  8}
    };
    static constexpr int PERMS[6][3] = {
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    };
    static constexpr int FIDX[4][3] = {
        {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}
    };

    const int64_t stride = NR + n + 1;
    if (stride * stride * stride >= (1LL << 21)) {
        throw std::runtime_error("3D CR grid stride exceeds 21-bit packed key capacity");
    }
    auto vid = [&](int x0, int x1, int x2) -> uint64_t {
        return static_cast<uint64_t>(x0 + n) * static_cast<uint64_t>(stride * stride)
             + static_cast<uint64_t>(x1 + n) * static_cast<uint64_t>(stride)
             + static_cast<uint64_t>(x2 + n);
    };

    std::unordered_map<uint64_t, int32_t> face_dof;
    face_dof.reserve(is_odd ? 250000 : 90000);
    std::vector<std::array<int32_t, 3>> coords;
    coords.reserve(is_odd ? 200000 : 70000);

    struct TetRec {
        std::array<int32_t, 4> dofs;
        bool is_strip;
    };
    std::vector<TetRec> tets;
    tets.reserve(is_odd ? 105000 : 35000);

    for (int i0 = -n; i0 < NR; ++i0) {
        for (int i1 = i0; i1 < NR; ++i1) {
            int i2_start = is_odd ? -n : i1;
            for (int i2 = i2_start; i2 < NR; ++i2) {
                if (!(i0 < 0 || i1 < 0 || i2 < 0)) continue;
                bool c_strip = (i0 >= N_strip && i1 < 0 && i2 < 0)
                            || (i1 >= N_strip && i0 < 0 && i2 < 0)
                            || (i2 >= N_strip && i0 < 0 && i1 < 0);
                for (int pid = 0; pid < 6; ++pid) {
                    const int* p = PERMS[pid];
                    int c4[3] = {4 * i0 + 1, 4 * i1 + 1, 4 * i2 + 1};
                    c4[p[0]] += 2;
                    c4[p[1]] += 1;
                    if (is_odd) {
                        if (!(c4[0] < c4[1])) continue;
                    } else {
                        if (!(c4[0] < c4[1] && c4[1] < c4[2])) continue;
                    }
                    std::array<std::array<int, 3>, 4> vs;
                    vs[0] = {i0, i1, i2};
                    vs[1] = vs[0]; vs[1][p[0]] += 1;
                    vs[2] = vs[1]; vs[2][p[1]] += 1;
                    vs[3] = vs[2]; vs[3][p[2]] += 1;

                    std::array<int32_t, 4> dofs = {-1, -1, -1, -1};
                    for (int f = 0; f < 4; ++f) {
                        const auto& va = vs[FIDX[f][0]];
                        const auto& vb = vs[FIDX[f][1]];
                        const auto& vc = vs[FIDX[f][2]];
                        bool is_outer = (va[0] == -n && vb[0] == -n && vc[0] == -n)
                                     || (va[1] == -n && vb[1] == -n && vc[1] == -n)
                                     || (va[2] == -n && vb[2] == -n && vc[2] == -n);
                        bool is_inner = (va[0] == 0 && vb[0] == 0 && vc[0] == 0 &&
                                         va[1] >= 0 && vb[1] >= 0 && vc[1] >= 0 &&
                                         va[2] >= 0 && vb[2] >= 0 && vc[2] >= 0)
                                     || (va[1] == 0 && vb[1] == 0 && vc[1] == 0 &&
                                         va[0] >= 0 && vb[0] >= 0 && vc[0] >= 0 &&
                                         va[2] >= 0 && vb[2] >= 0 && vc[2] >= 0)
                                     || (va[2] == 0 && vb[2] == 0 && vc[2] == 0 &&
                                         va[0] >= 0 && vb[0] >= 0 && vc[0] >= 0 &&
                                         va[1] >= 0 && vb[1] >= 0 && vc[1] >= 0);
                        bool is_sym_dir = is_odd && (va[0] == va[1] && vb[0] == vb[1] && vc[0] == vc[1]);
                        if (!(is_outer || is_inner || is_sym_dir)) {
                            uint64_t ids[3] = {
                                vid(va[0], va[1], va[2]),
                                vid(vb[0], vb[1], vb[2]),
                                vid(vc[0], vc[1], vc[2])
                            };
                            if (ids[0] > ids[1]) std::swap(ids[0], ids[1]);
                            if (ids[1] > ids[2]) std::swap(ids[1], ids[2]);
                            if (ids[0] > ids[1]) std::swap(ids[0], ids[1]);
                            uint64_t key = (ids[0] << 42) | (ids[1] << 21) | ids[2];
                            auto it = face_dof.find(key);
                            if (it == face_dof.end()) {
                                int32_t id = static_cast<int32_t>(coords.size());
                                face_dof.emplace(key, id);
                                coords.push_back({
                                    va[0] + vb[0] + vc[0],
                                    va[1] + vb[1] + vc[1],
                                    va[2] + vb[2] + vc[2]
                                });
                                dofs[f] = id;
                            } else {
                                dofs[f] = it->second;
                            }
                        }
                    }
                    tets.push_back({dofs, c_strip});
                }
            }
        }
    }

    const int32_t N = static_cast<int32_t>(coords.size());
    const int64_t n2_180 = 180LL * static_cast<int64_t>(n) * static_cast<int64_t>(n);
    const int64_t a_out_s = n2_180 * a_out_num;
    const int64_t a_str_s = n2_180 * a_strip_num;

    std::vector<std::tuple<int32_t, int32_t, int64_t, int64_t>> trips;
    trips.reserve(tets.size() * 10);
    for (const auto& t : tets) {
        int64_t at = t.is_strip ? a_str_s : a_out_s;
        int64_t mt = t.is_strip ? m_strip_num : m_out_num;
        for (int i = 0; i < 4; ++i) {
            if (t.dofs[i] < 0) continue;
            for (int j = i; j < 4; ++j) {
                if (t.dofs[j] < 0) continue;
                int64_t av = at * G3[i][j];
                int64_t mv = mt * M3[i][j];
                trips.emplace_back(t.dofs[i], t.dofs[j], av, mv);
            }
        }
    }
    return deduplicate_triplets(N, std::move(coords), trips);
}

// Assemble exact integer-scaled 2D Crouzeix-Raviart matrix on truncated Cross quadrant
// Q_{2, L} = (0, L)^2 \ [1/2, L)^2 with even n (h = 1/n, N_h = n/2, N_L = L*n).
// Scale factor = 6*n^2:
//   A_loc_int = 12 * n^2 * G2_INT,   M_loc_int = I_3.
static inline SymIntMatrix assemble_2d_cross_cr(int L, int n, bool dir_x0, bool dir_x1) {
    if (L < 1 || n <= 0 || (n % 2) != 0) {
        throw std::runtime_error("2D Cross CR requires L >= 1 and positive even n");
    }
    static constexpr int64_t G2[3][3] = {
        { 1, -1,  0},
        {-1,  2, -1},
        { 0, -1,  1}
    };
    const int Nh = n / 2;
    const int NL = L * n;
    const int64_t stride = NL + 1;

    auto vid = [&](int x0, int x1) -> int64_t {
        return static_cast<int64_t>(x0) * stride + static_cast<int64_t>(x1);
    };

    std::unordered_map<uint64_t, int32_t> edge_dof;
    std::vector<std::array<int32_t, 3>> coords;
    std::vector<std::array<int32_t, 3>> tri_dofs;

    auto add_tri = [&](std::array<int, 2> v0, std::array<int, 2> v1, std::array<int, 2> v2) {
        std::array<std::array<int, 2>, 3> vs = {v0, v1, v2};
        static constexpr int eidx[3][2] = {{1, 2}, {0, 2}, {0, 1}};
        std::array<int32_t, 3> dofs = {-1, -1, -1};
        for (int f = 0; f < 3; ++f) {
            auto va = vs[eidx[f][0]];
            auto vb = vs[eidx[f][1]];
            bool is_phys_dir = (va[0] == Nh && vb[0] == Nh && va[1] >= Nh && vb[1] >= Nh)
                            || (va[1] == Nh && vb[1] == Nh && va[0] >= Nh && vb[0] >= Nh);
            bool is_par_dir = (dir_x0 && va[0] == 0 && vb[0] == 0)
                           || (dir_x1 && va[1] == 0 && vb[1] == 0);
            if (!(is_phys_dir || is_par_dir)) {
                int64_t id0 = vid(va[0], va[1]);
                int64_t id1 = vid(vb[0], vb[1]);
                if (id0 > id1) std::swap(id0, id1);
                uint64_t key = (static_cast<uint64_t>(id0) << 32) | static_cast<uint64_t>(id1);
                auto it = edge_dof.find(key);
                if (it == edge_dof.end()) {
                    int32_t id = static_cast<int32_t>(coords.size());
                    edge_dof.emplace(key, id);
                    coords.push_back({va[0] + vb[0], va[1] + vb[1], 0});
                    dofs[f] = id;
                } else {
                    dofs[f] = it->second;
                }
            }
        }
        tri_dofs.push_back(dofs);
    };

    for (int i0 = 0; i0 < NL; ++i0) {
        for (int i1 = 0; i1 < NL; ++i1) {
            if (i0 < Nh || i1 < Nh) {
                add_tri({i0, i1}, {i0 + 1, i1}, {i0 + 1, i1 + 1});
                add_tri({i0, i1}, {i0, i1 + 1}, {i0 + 1, i1 + 1});
            }
        }
    }

    const int32_t N = static_cast<int32_t>(coords.size());
    const int64_t a_scale = 12LL * static_cast<int64_t>(n) * static_cast<int64_t>(n);
    std::vector<std::tuple<int32_t, int32_t, int64_t, int64_t>> trips;
    trips.reserve(tri_dofs.size() * 6);
    for (const auto& d : tri_dofs) {
        for (int i = 0; i < 3; ++i) {
            if (d[i] < 0) continue;
            for (int j = i; j < 3; ++j) {
                if (d[j] < 0) continue;
                int64_t av = a_scale * G2[i][j];
                int64_t mv = (i == j) ? 1LL : 0LL;
                if (av != 0 || mv != 0) {
                    trips.emplace_back(d[i], d[j], av, mv);
                }
            }
        }
    }
    return deduplicate_triplets(N, std::move(coords), trips);
}

// Assemble exact integer-scaled 3D Crouzeix-Raviart matrix on truncated Cross octant
// O_R = (0, R)^3 \ [1/2, R)^3 with even n (h = 1/n, N_h = n/2, N_R = R*n, N_strip = (R-delta)*n).
// Parity sector (dir_x0, dir_x1, dir_x2) sets Dirichlet (true) or Neumann (false) on x_k = 0.
// Scale factor = 120 * n^3 * D:
//   A_loc_int = 180 * n^2 * a_num * G3_INT,   M_loc_int = m_num * M3_INT.
static inline SymIntMatrix assemble_3d_cross_cr(
    int NR, int N_strip, int n,
    int64_t a_out_num, int64_t a_strip_num,
    int64_t m_out_num, int64_t m_strip_num,
    bool dir_x0, bool dir_x1, bool dir_x2
) {
    if (n <= 0 || (n % 2) != 0) {
        throw std::runtime_error("3D Cross CR requires positive even n");
    }
    const int Nh = n / 2;
    if (NR <= Nh || N_strip < Nh || N_strip >= NR) {
        throw std::runtime_error("3D Cross CR invalid NR/N_strip geometry");
    }
    static constexpr int64_t G3[4][4] = {
        { 1, -1,  0,  0},
        {-1,  2, -1,  0},
        { 0, -1,  2, -1},
        { 0,  0, -1,  1}
    };
    static constexpr int64_t M3[4][4] = {
        { 8, -1, -1, -1},
        {-1,  8, -1, -1},
        {-1, -1,  8, -1},
        {-1, -1, -1,  8}
    };
    static constexpr int PERMS[6][3] = {
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    };
    static constexpr int FIDX[4][3] = {
        {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}
    };

    const int64_t stride = NR + 1;
    if (stride * stride * stride >= (1LL << 21)) {
        throw std::runtime_error("3D Cross CR grid stride exceeds 21-bit packed key capacity");
    }
    auto vid = [&](int x0, int x1, int x2) -> uint64_t {
        return static_cast<uint64_t>(x0) * static_cast<uint64_t>(stride * stride)
             + static_cast<uint64_t>(x1) * static_cast<uint64_t>(stride)
             + static_cast<uint64_t>(x2);
    };

    std::unordered_map<uint64_t, int32_t> face_dof;
    face_dof.reserve(120000);
    std::vector<std::array<int32_t, 3>> coords;
    coords.reserve(100000);

    struct TetRec {
        std::array<int32_t, 4> dofs;
        bool is_strip;
    };
    std::vector<TetRec> tets;
    tets.reserve(50000);

    for (int i0 = 0; i0 < NR; ++i0) {
        for (int i1 = 0; i1 < NR; ++i1) {
            for (int i2 = 0; i2 < NR; ++i2) {
                if (!(i0 < Nh || i1 < Nh || i2 < Nh)) continue;
                bool c_strip = (i0 >= N_strip && i1 < Nh && i2 < Nh)
                            || (i1 >= N_strip && i0 < Nh && i2 < Nh)
                            || (i2 >= N_strip && i0 < Nh && i1 < Nh);
                for (int pid = 0; pid < 6; ++pid) {
                    const int* p = PERMS[pid];
                    std::array<std::array<int, 3>, 4> vs;
                    vs[0] = {i0, i1, i2};
                    vs[1] = vs[0]; vs[1][p[0]] += 1;
                    vs[2] = vs[1]; vs[2][p[1]] += 1;
                    vs[3] = vs[2]; vs[3][p[2]] += 1;

                    std::array<int32_t, 4> dofs = {-1, -1, -1, -1};
                    for (int f = 0; f < 4; ++f) {
                        const auto& va = vs[FIDX[f][0]];
                        const auto& vb = vs[FIDX[f][1]];
                        const auto& vc = vs[FIDX[f][2]];
                        bool is_phys_dir = (va[0] == Nh && vb[0] == Nh && vc[0] == Nh &&
                                            va[1] >= Nh && vb[1] >= Nh && vc[1] >= Nh &&
                                            va[2] >= Nh && vb[2] >= Nh && vc[2] >= Nh)
                                        || (va[1] == Nh && vb[1] == Nh && vc[1] == Nh &&
                                            va[0] >= Nh && vb[0] >= Nh && vc[0] >= Nh &&
                                            va[2] >= Nh && vb[2] >= Nh && vc[2] >= Nh)
                                        || (va[2] == Nh && vb[2] == Nh && vc[2] == Nh &&
                                            va[0] >= Nh && vb[0] >= Nh && vc[0] >= Nh &&
                                            va[1] >= Nh && vb[1] >= Nh && vc[1] >= Nh);
                        bool is_par_dir = (dir_x0 && va[0] == 0 && vb[0] == 0 && vc[0] == 0)
                                       || (dir_x1 && va[1] == 0 && vb[1] == 0 && vc[1] == 0)
                                       || (dir_x2 && va[2] == 0 && vb[2] == 0 && vc[2] == 0);
                        if (!(is_phys_dir || is_par_dir)) {
                            uint64_t ids[3] = {
                                vid(va[0], va[1], va[2]),
                                vid(vb[0], vb[1], vb[2]),
                                vid(vc[0], vc[1], vc[2])
                            };
                            if (ids[0] > ids[1]) std::swap(ids[0], ids[1]);
                            if (ids[1] > ids[2]) std::swap(ids[1], ids[2]);
                            if (ids[0] > ids[1]) std::swap(ids[0], ids[1]);
                            uint64_t key = (ids[0] << 42) | (ids[1] << 21) | ids[2];
                            auto it = face_dof.find(key);
                            if (it == face_dof.end()) {
                                int32_t id = static_cast<int32_t>(coords.size());
                                face_dof.emplace(key, id);
                                coords.push_back({
                                    va[0] + vb[0] + vc[0],
                                    va[1] + vb[1] + vc[1],
                                    va[2] + vb[2] + vc[2]
                                });
                                dofs[f] = id;
                            } else {
                                dofs[f] = it->second;
                            }
                        }
                    }
                    tets.push_back({dofs, c_strip});
                }
            }
        }
    }

    const int32_t N = static_cast<int32_t>(coords.size());
    const int64_t n2_180 = 180LL * static_cast<int64_t>(n) * static_cast<int64_t>(n);
    const int64_t a_out_s = n2_180 * a_out_num;
    const int64_t a_str_s = n2_180 * a_strip_num;

    std::vector<std::tuple<int32_t, int32_t, int64_t, int64_t>> trips;
    trips.reserve(tets.size() * 10);
    for (const auto& t : tets) {
        int64_t at = t.is_strip ? a_str_s : a_out_s;
        int64_t mt = t.is_strip ? m_strip_num : m_out_num;
        for (int i = 0; i < 4; ++i) {
            if (t.dofs[i] < 0) continue;
            for (int j = i; j < 4; ++j) {
                if (t.dofs[j] < 0) continue;
                int64_t av = at * G3[i][j];
                int64_t mv = mt * M3[i][j];
                trips.emplace_back(t.dofs[i], t.dofs[j], av, mv);
            }
        }
    }
    return deduplicate_triplets(N, std::move(coords), trips);
}

// Assemble exact integer-scaled 3D Crouzeix-Raviart matrix for the S_3-reduced NNN sector
// on O_R = (0, R)^3 \ [1/2, R)^3:
//   !is_odd: NNN_triv on Weyl chamber {0 < x0 < x1 < x2 < R, x0 < 1/2} (Neumann on x0=x1, x1=x2)
//    is_odd: NNN_odd  on half-octant  {0 < x0 < x1 < R, 0 < x2 < R}    (Dirichlet on x0=x1)
// Captures 100% of NNN spectrum via S_3 representation theory (trivial + 2D standard + 1D sign).
static inline SymIntMatrix assemble_3d_cross_nnn_s3(
    int NR, int N_strip, int n,
    int64_t a_out_num, int64_t a_strip_num,
    int64_t m_out_num, int64_t m_strip_num,
    bool is_odd
) {
    if (n <= 0 || (n % 2) != 0) {
        throw std::runtime_error("3D Cross NNN S3 CR requires positive even n");
    }
    const int Nh = n / 2;
    if (NR <= Nh || N_strip < Nh || N_strip >= NR) {
        throw std::runtime_error("3D Cross NNN S3 CR invalid NR/N_strip geometry");
    }
    static constexpr int64_t G3[4][4] = {
        { 1, -1,  0,  0},
        {-1,  2, -1,  0},
        { 0, -1,  2, -1},
        { 0,  0, -1,  1}
    };
    static constexpr int64_t M3[4][4] = {
        { 8, -1, -1, -1},
        {-1,  8, -1, -1},
        {-1, -1,  8, -1},
        {-1, -1, -1,  8}
    };
    static constexpr int PERMS[6][3] = {
        {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
    };
    static constexpr int FIDX[4][3] = {
        {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}
    };

    const int64_t stride = NR + 1;
    if (stride * stride * stride >= (1LL << 21)) {
        throw std::runtime_error("3D Cross NNN S3 CR grid stride exceeds 21-bit packed key capacity");
    }
    auto vid = [&](int x0, int x1, int x2) -> uint64_t {
        return static_cast<uint64_t>(x0) * static_cast<uint64_t>(stride * stride)
             + static_cast<uint64_t>(x1) * static_cast<uint64_t>(stride)
             + static_cast<uint64_t>(x2);
    };

    std::unordered_map<uint64_t, int32_t> face_dof;
    face_dof.reserve(is_odd ? 60000 : 20000);
    std::vector<std::array<int32_t, 3>> coords;
    coords.reserve(is_odd ? 50000 : 18000);

    struct TetRec {
        std::array<int32_t, 4> dofs;
        bool is_strip;
    };
    std::vector<TetRec> tets;
    tets.reserve(is_odd ? 25000 : 9000);

    for (int i0 = 0; i0 < NR; ++i0) {
        for (int i1 = i0; i1 < NR; ++i1) {
            int i2_start = is_odd ? 0 : i1;
            for (int i2 = i2_start; i2 < NR; ++i2) {
                if (!(i0 < Nh || i1 < Nh || i2 < Nh)) continue;
                bool c_strip = (i0 >= N_strip && i1 < Nh && i2 < Nh)
                            || (i1 >= N_strip && i0 < Nh && i2 < Nh)
                            || (i2 >= N_strip && i0 < Nh && i1 < Nh);
                for (int pid = 0; pid < 6; ++pid) {
                    const int* p = PERMS[pid];
                    int c4[3] = {4 * i0 + 1, 4 * i1 + 1, 4 * i2 + 1};
                    c4[p[0]] += 2;
                    c4[p[1]] += 1;
                    if (is_odd) {
                        if (!(c4[0] < c4[1])) continue;
                    } else {
                        if (!(c4[0] < c4[1] && c4[1] < c4[2])) continue;
                    }
                    std::array<std::array<int, 3>, 4> vs;
                    vs[0] = {i0, i1, i2};
                    vs[1] = vs[0]; vs[1][p[0]] += 1;
                    vs[2] = vs[1]; vs[2][p[1]] += 1;
                    vs[3] = vs[2]; vs[3][p[2]] += 1;

                    std::array<int32_t, 4> dofs = {-1, -1, -1, -1};
                    for (int f = 0; f < 4; ++f) {
                        const auto& va = vs[FIDX[f][0]];
                        const auto& vb = vs[FIDX[f][1]];
                        const auto& vc = vs[FIDX[f][2]];
                        bool is_phys_dir = (va[0] == Nh && vb[0] == Nh && vc[0] == Nh &&
                                            va[1] >= Nh && vb[1] >= Nh && vc[1] >= Nh &&
                                            va[2] >= Nh && vb[2] >= Nh && vc[2] >= Nh)
                                        || (va[1] == Nh && vb[1] == Nh && vc[1] == Nh &&
                                            va[0] >= Nh && vb[0] >= Nh && vc[0] >= Nh &&
                                            va[2] >= Nh && vb[2] >= Nh && vc[2] >= Nh)
                                        || (va[2] == Nh && vb[2] == Nh && vc[2] == Nh &&
                                            va[0] >= Nh && vb[0] >= Nh && vc[0] >= Nh &&
                                            va[1] >= Nh && vb[1] >= Nh && vc[1] >= Nh);
                        bool is_sym_dir = is_odd && (va[0] == va[1] && vb[0] == vb[1] && vc[0] == vc[1]);
                        if (!(is_phys_dir || is_sym_dir)) {
                            uint64_t ids[3] = {
                                vid(va[0], va[1], va[2]),
                                vid(vb[0], vb[1], vb[2]),
                                vid(vc[0], vc[1], vc[2])
                            };
                            if (ids[0] > ids[1]) std::swap(ids[0], ids[1]);
                            if (ids[1] > ids[2]) std::swap(ids[1], ids[2]);
                            if (ids[0] > ids[1]) std::swap(ids[0], ids[1]);
                            uint64_t key = (ids[0] << 42) | (ids[1] << 21) | ids[2];
                            auto it = face_dof.find(key);
                            if (it == face_dof.end()) {
                                int32_t id = static_cast<int32_t>(coords.size());
                                face_dof.emplace(key, id);
                                coords.push_back({
                                    va[0] + vb[0] + vc[0],
                                    va[1] + vb[1] + vc[1],
                                    va[2] + vb[2] + vc[2]
                                });
                                dofs[f] = id;
                            } else {
                                dofs[f] = it->second;
                            }
                        }
                    }
                    tets.push_back({dofs, c_strip});
                }
            }
        }
    }

    const int32_t N = static_cast<int32_t>(coords.size());
    const int64_t n2_180 = 180LL * static_cast<int64_t>(n) * static_cast<int64_t>(n);
    const int64_t a_out_s = n2_180 * a_out_num;
    const int64_t a_str_s = n2_180 * a_strip_num;

    std::vector<std::tuple<int32_t, int32_t, int64_t, int64_t>> trips;
    trips.reserve(tets.size() * 10);
    for (const auto& t : tets) {
        int64_t at = t.is_strip ? a_str_s : a_out_s;
        int64_t mt = t.is_strip ? m_strip_num : m_out_num;
        for (int i = 0; i < 4; ++i) {
            if (t.dofs[i] < 0) continue;
            for (int j = i; j < 4; ++j) {
                if (t.dofs[j] < 0) continue;
                int64_t av = at * G3[i][j];
                int64_t mv = mt * M3[i][j];
                trips.emplace_back(t.dofs[i], t.dofs[j], av, mv);
            }
        }
    }
    return deduplicate_triplets(N, std::move(coords), trips);
}

} // namespace fver
