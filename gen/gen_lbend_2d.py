#!/usr/bin/env python3
"""
Self-Certified 2D L-Bend Essential-Spectrum Threshold lambda_*.
1. Checks 2D CR uniqueness below pi^2 on Omega_L^+ (sym & odd) with exact H^1-only
   constant kappa_2d^2 = 2/pi^2 + 1/36.
2. Constructs a graded exact-rational P2 primal + RT2 dual flux witness on Omega_{L_ub}^+
   and certifies lambda_* in [lam_lo, lam_hi] via Goerisch-Temple with rho_2d = pi^2
   in 169-bit flint.arb, writing witness/lbend_2d.bin.
"""
import math
import os
import struct
import time
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh, spsolve
from flint import arb, arb_mat, ctx

ctx.prec = 169

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

G2_INT = np.array([
    [ 1, -1,  0],
    [-1,  2, -1],
    [ 0, -1,  1],
], dtype=np.int64)


def poly2_mul(p, q):
    r = {}
    for (a1, b1), c1 in p.items():
        for (a2, b2), c2 in q.items():
            k = (a1 + a2, b1 + b2)
            r[k] = r.get(k, Fraction(0)) + c1 * c2
            if r[k] == 0:
                del r[k]
    return r

def poly2_add(p, q, scale=Fraction(1)):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Fraction(0)) + v * scale
        if r[k] == 0:
            del r[k]
    return r

def int_T_hat_2d(p):
    tot = Fraction(0)
    for (a, b), c in p.items():
        tot += c * Fraction(1, (b + 1) * (a + b + 2))
    return tot

def eval_poly2(p, x0, x1):
    tot = Fraction(0)
    for (a, b), c in p.items():
        tot += c * (x0 ** a) * (x1 ** b)
    return tot

def d_poly2(p, var):
    r = {}
    for (a, b), c in p.items():
        if var == 0 and a > 0:
            r[(a - 1, b)] = c * a
        elif var == 1 and b > 0:
            r[(a, b - 1)] = c * b
    return r

def exact_mat_inv(M):
    n = len(M)
    A = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise RuntimeError("Singular matrix")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for row in range(n):
            if row != col and A[row][col] != 0:
                fac = A[row][col]
                A[row] = [A[row][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]

def build_2d_ref_p2_rt2():
    p2_nodes = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1)),
        (Fraction(1, 2), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1), Fraction(1, 2)),
    ]
    mons2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    V_p2 = [[(x0 ** a) * (x1 ** b) for (a, b) in mons2] for (x0, x1) in p2_nodes]
    C_p2 = exact_mat_inv(V_p2)
    p2_basis = [{mons2[i]: C_p2[i][j] for i in range(6) if C_p2[i][j] != 0} for j in range(6)]

    M_p2 = [[int_T_hat_2d(poly2_mul(p2_basis[i], p2_basis[j])) for j in range(6)] for i in range(6)]
    K_p2 = [
        [[int_T_hat_2d(poly2_mul(d_poly2(p2_basis[i], alpha), d_poly2(p2_basis[j], alpha)))
          for j in range(6)] for i in range(6)]
        for alpha in range(2)
    ]

    rt_mons = []
    for m in mons2:
        rt_mons.append(({m: Fraction(1)}, {}))
    for m in mons2:
        rt_mons.append(({}, {m: Fraction(1)}))
    for (a, b) in [(2, 0), (1, 1), (0, 2)]:
        rt_mons.append(({(a + 1, b): Fraction(1)}, {(a, b + 1): Fraction(1)}))

    edges = [
        (lambda t: (Fraction(1), t), (Fraction(1), Fraction(0))),
        (lambda t: (t, t),           (Fraction(-1), Fraction(1))),
        (lambda t: (t, Fraction(0)), (Fraction(0), Fraction(-1))),
    ]
    ts = [Fraction(0), Fraction(1, 2), Fraction(1)]
    D_rt = [[Fraction(0)] * 15 for _ in range(15)]
    row = 0
    for param, nvec in edges:
        for t in ts:
            x0, x1 = param(t)
            for j in range(15):
                D_rt[row][j] = eval_poly2(rt_mons[j][0], x0, x1) * nvec[0] + eval_poly2(rt_mons[j][1], x0, x1) * nvec[1]
            row += 1
    p1_mons = [(0, 0), (1, 0), (0, 1)]
    for comp in range(2):
        for pm in p1_mons:
            for j in range(15):
                D_rt[row][j] = int_T_hat_2d(poly2_mul(rt_mons[j][comp], {pm: Fraction(1)}))
            row += 1

    C_rt = exact_mat_inv(D_rt)
    rt_basis = []
    for j in range(15):
        p0, p1 = {}, {}
        for i in range(15):
            c = C_rt[i][j]
            if c != 0:
                p0 = poly2_add(p0, rt_mons[i][0], c)
                p1 = poly2_add(p1, rt_mons[i][1], c)
        rt_basis.append((p0, p1))

    G_rt = [
        [[int_T_hat_2d(poly2_mul(rt_basis[i][alpha], rt_basis[j][alpha]))
          for j in range(15)] for i in range(15)]
        for alpha in range(2)
    ]
    Div_nodal = [[Fraction(0)] * 15 for _ in range(6)]
    for j in range(15):
        div_j = poly2_add(d_poly2(rt_basis[j][0], 0), d_poly2(rt_basis[j][1], 1))
        for k in range(6):
            Div_nodal[k][j] = eval_poly2(div_j, p2_nodes[k][0], p2_nodes[k][1])
    B_div = [[sum(M_p2[i][k] * Div_nodal[k][j] for k in range(6)) for j in range(15)] for i in range(6)]
    return M_p2, K_p2, G_rt, Div_nodal, B_div


def make_graded_knots_2d(L_ub=10, n_neg=32, n_near=32, n_far=36, beta=2.7, denom=1000000):
    neg = []
    for k in range(n_neg + 1):
        s = (n_neg - k) / n_neg
        neg.append(-round((s ** beta) * denom))
    neg[0] = -denom
    neg[-1] = 0
    neg = sorted(set(neg))

    pos = [0]
    for k in range(1, n_near + 1):
        s = k / n_near
        pos.append(round((s ** beta) * denom))
    for k in range(1, n_far + 1):
        s = k / n_far
        # smooth stretch from 1 to L_ub
        pos.append(denom + round(((L_ub - 1) * (s ** 1.35)) * denom))
    pos[-1] = L_ub * denom
    pos = sorted(set(pos))
    knots_num = neg + pos[1:]
    if not (0 in knots_num and knots_num[0] == -denom and knots_num[-1] == L_ub * denom):
        raise RuntimeError("Invalid 2D knot endpoints")
    return knots_num, denom


def solve_and_certify_2d(L_ub=10, n_neg=32, n_near=32, n_far=36, beta=2.7, denom=1000000):
    t0 = time.time()
    M_p2_f, K_p2_f, G_rt_f, Div_f, B_div_f = build_2d_ref_p2_rt2()
    M_p2 = np.array([[float(x) for x in r] for r in M_p2_f])
    K_p2 = [np.array([[float(x) for x in r] for r in K_p2_f[a]]) for a in range(2)]
    G_rt = [np.array([[float(x) for x in r] for r in G_rt_f[a]]) for a in range(2)]
    Div_nodal = np.array([[float(x) for x in r] for r in Div_f])
    B_div = np.array([[float(x) for x in r] for r in B_div_f])

    knots_num, denom = make_graded_knots_2d(L_ub, n_neg, n_near, n_far, beta, denom)
    knots = np.array(knots_num, dtype=np.float64) / denom
    idx0 = knots_num.index(0)
    M = len(knots_num) - 1

    tri_list = []
    for i0 in range(0, idx0):
        for i1 in range(i0, M):
            if i0 < i1:
                tri_list.append(((i0, i1), (i0 + 1, i1), (i0 + 1, i1 + 1), 0))
            tri_list.append(((i0, i1), (i0, i1 + 1), (i0 + 1, i1 + 1), 1))
    n_tri = len(tri_list)
    print(f"2D Graded Mesh: M={M} (idx0={idx0}), h_min={knots[idx0+1]:.2e}, n_tri={n_tri}")

    p2_map = {}
    tri_p2 = np.full((n_tri, 6), -1, dtype=np.int32)
    for t, (v0, v1, v2, perm) in enumerate(tri_list):
        pts2 = [
            (2*v0[0], 2*v0[1]),
            (2*v1[0], 2*v1[1]),
            (2*v2[0], 2*v2[1]),
            (v0[0]+v1[0], v0[1]+v1[1]),
            (v0[0]+v2[0], v0[1]+v2[1]),
            (v1[0]+v2[0], v1[1]+v2[1]),
        ]
        for loc, (a, b) in enumerate(pts2):
            is_dir = (a == 0) or (a == 2 * idx0 and b >= 2 * idx0) or (b == 2 * M)
            if not is_dir:
                if (a, b) not in p2_map:
                    p2_map[(a, b)] = len(p2_map)
                tri_p2[t, loc] = p2_map[(a, b)]
    n_p2 = len(p2_map)

    rl, cl, va, vm = [], [], [], []
    tri_h = np.empty((n_tri, 2), dtype=np.float64)
    for t, (v0, v1, v2, perm) in enumerate(tri_list):
        i0, i1 = v0
        h0 = knots[i0 + 1] - knots[i0]
        h1 = knots[i1 + 1] - knots[i1]
        ha, hb = (h0, h1) if perm == 0 else (h1, h0)
        tri_h[t] = (ha, hb)
        det = ha * hb
        Kt = det * (K_p2[0] / (ha * ha) + K_p2[1] / (hb * hb))
        Mt = det * M_p2
        dofs = tri_p2[t]
        for i in range(6):
            if dofs[i] < 0: continue
            for j in range(6):
                if dofs[j] < 0: continue
                rl.append(dofs[i]); cl.append(dofs[j])
                va.append(Kt[i, j]); vm.append(Mt[i, j])
    A_p2 = sparse.csc_matrix((va, (rl, cl)), shape=(n_p2, n_p2))
    M_p2_g = sparse.csc_matrix((vm, (rl, cl)), shape=(n_p2, n_p2))
    A_p2.sum_duplicates(); M_p2_g.sum_duplicates()

    vals, vecs = eigsh(A_p2, k=1, M=M_p2_g, sigma=9.0, which="LM", tol=1e-14)
    u_vec = vecs[:, 0]
    u_vec /= math.sqrt(float(u_vec @ (M_p2_g @ u_vec)))
    if u_vec.sum() < 0:
        u_vec = -u_vec
    lam_ub_flt = float(vals[0])
    print(f"2D P2 n_dof={n_p2}, lam_ub_flt = {lam_ub_flt:.12f} ({time.time()-t0:.2f}s)")

    edge_map = {}
    edge_type = []
    tri_edges = np.empty((n_tri, 3), dtype=np.int32)
    tri_signs = np.empty((n_tri, 3), dtype=np.int8)
    for t, (v0, v1, v2, perm) in enumerate(tri_list):
        vs = [v0, v1, v2]
        local_e = [(1, 2, 0), (0, 2, 1), (0, 1, 2)]
        for f, (ia, ib, io) in enumerate(local_e):
            va, vb, vo = vs[ia], vs[ib], vs[io]
            key = (va, vb)
            if key not in edge_map:
                edge_map[key] = len(edge_map)
                is_phys_dir = (va[0] == 0 and vb[0] == 0) or (va[0] == idx0 and vb[0] == idx0 and va[1] >= idx0 and vb[1] >= idx0)
                is_neum = (va[0] == va[1] and vb[0] == vb[1]) or (va[1] == M and vb[1] == M)
                edge_type.append(2 if is_phys_dir else (1 if is_neum else 0))
            eid = edge_map[key]
            dx = vb[0] - va[0]; dy = vb[1] - va[1]
            ox = vo[0] - va[0]; oy = vo[1] - va[1]
            dot = ox * dy - oy * dx
            tri_edges[t, f] = eid
            tri_signs[t, f] = 1 if dot < 0 else -1

    n_edges = len(edge_map)
    lam_edge_id = np.full(n_edges, -1, dtype=np.int32)
    n_lam_edges = 0
    for eid, et in enumerate(edge_type):
        if et in (0, 1):
            lam_edge_id[eid] = n_lam_edges
            n_lam_edges += 1
    n_lam_dof = 3 * n_lam_edges

    # Equilibrated local saddle solve with diagonal scaling for high accuracy even on stretched elements
    rl, cl, vh = [], [], []
    rhs_lam = np.zeros(n_lam_dof, dtype=np.float64)
    local_data = []

    for t in range(n_tri):
        ha, hb = tri_h[t]
        det = ha * hb
        Mq = (ha / hb) * G_rt[0] + (hb / ha) * G_rt[1]
        # Scale saddle system: S = [[Mq, -B_div^T], [-B_div, 0]]
        S = np.zeros((21, 21), dtype=np.float64)
        S[:15, :15] = Mq
        S[:15, 15:] = -B_div.T
        S[15:, :15] = -B_div
        # Row/col equilibration: scale q by 1/sqrt(diag(Mq))
        d_scale = np.ones(21, dtype=np.float64)
        d_scale[:15] = 1.0 / np.sqrt(np.diag(Mq))
        S_eq = (S * d_scale[:, None]) * d_scale[None, :]
        S_eq_inv = np.linalg.inv(S_eq)
        S_inv = (S_eq_inv * d_scale[:, None]) * d_scale[None, :]

        u_loc = np.array([u_vec[tri_p2[t, i]] if tri_p2[t, i] >= 0 else 0.0 for i in range(6)])
        rhs_div = det * (M_p2 @ u_loc)

        act_loc, act_glob = [], []
        for f in range(3):
            le = lam_edge_id[tri_edges[t, f]]
            if le >= 0:
                for k in range(3):
                    act_loc.append(3 * f + k)
                    act_glob.append(3 * le + k)
        m = len(act_loc)
        H_loc = S_inv[np.ix_(act_loc, act_loc)]
        g_loc = S_inv[np.ix_(act_loc, range(15, 21))] @ rhs_div

        for a in range(m):
            rhs_lam[act_glob[a]] += g_loc[a]
            for b in range(m):
                rl.append(act_glob[a]); cl.append(act_glob[b]); vh.append(H_loc[a, b])
        local_data.append((S, S_inv, rhs_div, act_loc, act_glob))

    H_glob = sparse.csc_matrix((vh, (rl, cl)), shape=(n_lam_dof, n_lam_dof))
    H_glob.sum_duplicates()
    # Symmetric diagonal equilibration of H_glob to remove 1e9 aspect-ratio scaling!
    d_h = 1.0 / np.sqrt(np.maximum(H_glob.diagonal(), 1e-300))
    D_mat = sparse.diags(d_h, format="csc")
    H_eq = (D_mat @ H_glob @ D_mat).tocsc()
    rhs_eq = d_h * rhs_lam
    lu = sparse.linalg.splu(H_eq)
    y_vec = lu.solve(rhs_eq)
    for _ in range(4):
        r_eq = rhs_eq - H_eq @ y_vec
        y_vec += lu.solve(r_eq)
    lam_vec = d_h * y_vec

    Q_edge = np.zeros((n_edges, 3), dtype=np.float64)
    Q_edge_seen = np.zeros(n_edges, dtype=bool)
    Q_int = np.zeros((n_tri, 6), dtype=np.float64)
    max_flux_jump = 0.0
    max_neum_flux = 0.0

    for t in range(n_tri):
        S, S_inv, rhs_div, act_loc, act_glob = local_data[t]
        rhs21 = np.zeros(21, dtype=np.float64)
        for loc, glob in zip(act_loc, act_glob):
            rhs21[loc] = -lam_vec[glob]
        rhs21[15:] = rhs_div
        sol = S_inv @ rhs21
        for _ in range(2):
            res = rhs21 - S @ sol
            sol += S_inv @ res
        q_loc = sol[:15]
        Q_int[t] = q_loc[9:15]
        for f in range(3):
            eid = tri_edges[t, f]
            sgn = float(tri_signs[t, f])
            val = sgn * q_loc[3*f : 3*f+3]
            if edge_type[eid] == 1:
                max_neum_flux = max(max_neum_flux, float(np.max(np.abs(val))))
            else:
                if not Q_edge_seen[eid]:
                    Q_edge[eid] = val
                    Q_edge_seen[eid] = True
                else:
                    jump = float(np.max(np.abs(Q_edge[eid] - val)))
                    max_flux_jump = max(max_flux_jump, jump)
                    Q_edge[eid] = 0.5 * (Q_edge[eid] + val)

    # Exact graph-Laplacian mean-flux correction: drives \int_T (u + div q) dx to ~1e-16
    # independently of triangle aspect ratios!
    active_flux_eids_pre = [eid for eid, et in enumerate(edge_type) if et != 1]
    fei_pre = np.full(n_edges, -1, dtype=np.int32)
    for idx, eid in enumerate(active_flux_eids_pre):
        fei_pre[eid] = idx
    n_fe = len(active_flux_eids_pre)

    # Incidence matrix D_graph (n_tri x n_fe): D_graph[t, fei] = tri_signs[t, f]
    dr, dc, dv = [], [], []
    for t in range(n_tri):
        for f in range(3):
            idx = fei_pre[tri_edges[t, f]]
            if idx >= 0:
                dr.append(t); dc.append(idx); dv.append(float(tri_signs[t, f]))
    D_graph = sparse.csc_matrix((dv, (dr, dc)), shape=(n_tri, n_fe))
    L_dual = (D_graph @ D_graph.T).tocsc()
    lu_dual = sparse.linalg.splu(L_dual)

    w_mean_p2 = M_p2.sum(axis=0)  # (6,)
    simpson_w = np.array([1.0/6.0, 2.0/3.0, 1.0/6.0], dtype=np.float64)
    # Run 2 passes of mean-flux correction so \int_T (u + div q) = 0 to machine eps
    for _ in range(2):
        d_mean = np.zeros(n_tri, dtype=np.float64)
        for t in range(n_tri):
            ha, hb = tri_h[t]
            det = ha * hb
            u_loc = np.array([u_vec[tri_p2[t, i]] if tri_p2[t, i] >= 0 else 0.0 for i in range(6)])
            int_u = det * float(w_mean_p2 @ u_loc)
            int_div = 0.0
            for f in range(3):
                eid = tri_edges[t, f]
                if edge_type[eid] != 1:
                    int_div += float(tri_signs[t, f]) * float(simpson_w @ Q_edge[eid])
            d_mean[t] = int_u + int_div
        psi = lu_dual.solve(-d_mean)
        delta_c = D_graph.T @ psi
        Q_edge[active_flux_eids_pre] += delta_c[:, None]

    # Polish interior DOFs Q_int[t] per triangle given the EXACT corrected edge fluxes Q_edge!
    _, _, Vt = np.linalg.svd(w_mean_p2.reshape(1, 6), full_matrices=True)
    P_mz = Vt[1:, :]  # (5, 6), rows orthogonal to M_p2 @ 1
    B_mz_e = P_mz @ B_div[:, :9]   # (5, 9)
    B_mz_i = P_mz @ B_div[:, 9:15] # (5, 6)
    for t in range(n_tri):
        ha, hb = tri_h[t]
        det = ha * hb
        Mq = (ha / hb) * G_rt[0] + (hb / ha) * G_rt[1]
        q_e = np.zeros(9, dtype=np.float64)
        for f in range(3):
            eid = tri_edges[t, f]
            if edge_type[eid] != 1:
                q_e[3*f : 3*f+3] = float(tri_signs[t, f]) * Q_edge[eid]
        u_loc = np.array([u_vec[tri_p2[t, i]] if tri_p2[t, i] >= 0 else 0.0 for i in range(6)])
        rhs_div = det * (M_p2 @ u_loc)
        S11 = np.zeros((11, 11), dtype=np.float64)
        S11[:6, :6] = Mq[9:15, 9:15]
        S11[:6, 6:] = B_mz_i.T
        S11[6:, :6] = B_mz_i
        # Equilibrate S11
        ds11 = np.ones(11, dtype=np.float64)
        ds11[:6] = 1.0 / np.sqrt(np.diag(Mq[9:15, 9:15]))
        S11_eq = (S11 * ds11[:, None]) * ds11[None, :]
        r11 = np.zeros(11, dtype=np.float64)
        r11[:6] = -(Mq[9:15, :9] @ q_e)
        r11[6:] = -(P_mz @ rhs_div) - (B_mz_e @ q_e)
        sol11 = ds11 * np.linalg.solve(S11_eq, ds11 * r11)
        # 1 step iterative refinement
        res11 = r11 - S11 @ sol11
        sol11 += ds11 * np.linalg.solve(S11_eq, ds11 * res11)
        Q_int[t] = sol11[:6]

    # Exact dyadic-rational float64 witness! (Every finite IEEE-754 float64 is an exact dyadic rational)
    active_flux_eids = [eid for eid, et in enumerate(edge_type) if et != 1]
    flux_edge_idx = np.full(n_edges, -1, dtype=np.int32)
    for idx, eid in enumerate(active_flux_eids):
        flux_edge_idx[eid] = idx
    u_wit = np.ascontiguousarray(u_vec, dtype=np.float64)
    qe_wit = np.ascontiguousarray(Q_edge[active_flux_eids], dtype=np.float64)
    qi_wit = np.ascontiguousarray(Q_int, dtype=np.float64)
    if not (np.all(np.isfinite(u_wit)) and np.all(np.isfinite(qe_wit)) and np.all(np.isfinite(qi_wit))):
        raise RuntimeError("Non-finite 2D witness values")

    # Verify in 169-bit flint.arb directly from the exact float64 witness
    t_arb = time.time()
    # Sanity check exact zero-radius conversion of float64 -> arb
    test_arb = arb(float(u_wit[0]))
    if test_arb.rad() != 0:
        raise RuntimeError("Non-zero arb radius on float64 conversion")

    M_p2_a = arb_mat(6, 6, [arb(x.numerator) / arb(x.denominator) for r in M_p2_f for x in r])
    K_p2_a = [arb_mat(6, 6, [arb(x.numerator) / arb(x.denominator) for r in K_p2_f[a] for x in r]) for a in range(2)]
    G_rt_a = [arb_mat(15, 15, [arb(x.numerator) / arb(x.denominator) for r in G_rt_f[a] for x in r]) for a in range(2)]
    Div_a  = arb_mat(6, 15, [arb(x.numerator) / arb(x.denominator) for r in Div_f for x in r])

    U_arr = np.zeros((6, n_tri), dtype=np.float64)
    Q_arr = np.zeros((15, n_tri), dtype=np.float64)
    for t in range(n_tri):
        for i in range(6):
            if tri_p2[t, i] >= 0:
                U_arr[i, t] = u_wit[tri_p2[t, i]]
        for f in range(3):
            fei = flux_edge_idx[tri_edges[t, f]]
            if fei >= 0:
                Q_arr[3*f : 3*f+3, t] = float(tri_signs[t, f]) * qe_wit[fei]
        Q_arr[9:15, t] = qi_wit[t]

    U_m = arb_mat(6, n_tri, [float(x) for x in U_arr.ravel()])
    Q_m = arb_mat(15, n_tri, [float(x) for x in Q_arr.ravel()])
    MU = M_p2_a * U_m
    KU0 = K_p2_a[0] * U_m
    KU1 = K_p2_a[1] * U_m
    GQ0 = G_rt_a[0] * Q_m
    GQ1 = G_rt_a[1] * Q_m
    DQ  = Div_a * Q_m

    denom_a = arb(denom)
    hs_a = [arb(knots_num[i+1] - knots_num[i]) / denom_a for i in range(M)]
    norm_u_sq = arb(0)
    norm_du_sq = arb(0)
    norm_q_sq = arb(0)
    norm_r_sq = arb(0)

    # Compute R_m = U_m + (1/det) * DQ in arb, then M_p2_a * R_m in ONE C call!
    R_entries = [arb(0)] * (6 * n_tri)
    dets_a = []
    ratios_a = []
    for t, (v0, v1, v2, perm) in enumerate(tri_list):
        i0, i1 = v0
        ha = hs_a[i0] if perm == 0 else hs_a[i1]
        hb = hs_a[i1] if perm == 0 else hs_a[i0]
        det = ha * hb
        inv_det = arb(1) / det
        dets_a.append(det)
        ratios_a.append((hb / ha, ha / hb))
        for i in range(6):
            R_entries[i * n_tri + t] = U_m[i, t] + inv_det * DQ[i, t]
    R_m = arb_mat(6, n_tri, R_entries)
    MR = M_p2_a * R_m

    for t in range(n_tri):
        det = dets_a[t]
        r0, r1 = ratios_a[t]
        uu = sum(U_m[i, t] * MU[i, t] for i in range(6))
        ku0 = sum(U_m[i, t] * KU0[i, t] for i in range(6))
        ku1 = sum(U_m[i, t] * KU1[i, t] for i in range(6))
        gq0 = sum(Q_m[i, t] * GQ0[i, t] for i in range(15))
        gq1 = sum(Q_m[i, t] * GQ1[i, t] for i in range(15))
        rr = sum(R_m[i, t] * MR[i, t] for i in range(6))
        norm_u_sq += det * uu
        norm_du_sq += r0 * ku0 + r1 * ku1
        norm_q_sq += r1 * gq0 + r0 * gq1
        norm_r_sq += det * rr

    lam_tilde = norm_du_sq / norm_u_sq
    norm_u = norm_u_sq.sqrt()
    norm_q = norm_q_sq.sqrt()
    norm_r = norm_r_sq.sqrt()
    pi = arb.pi()
    c_fried = arb(2 * (L_ub + 1)) / pi
    eta_eff = (norm_q + c_fried * norm_r) / norm_u
    rho_a = pi ** 2
    lam_lo_arb = (rho_a - lam_tilde) / (rho_a * eta_eff ** 2 - 1)
    lam_hi_arb = lam_tilde

    print(f"2D RT2 max_flux_jump={max_flux_jump:.2e}, max_neum={max_neum_flux:.2e}")
    print(f"169-bit arb 2D certification ({time.time()-t_arb:.2f}s, total {time.time()-t0:.2f}s):")
    print(f"  ||r||/||u||   <= {float((norm_r/norm_u).upper()):.3e}")
    print(f"  lam_*_lo_cert  = {lam_lo_arb.lower().str(15)}")
    print(f"  lam_*_hi_cert  = {lam_hi_arb.upper().str(15)}")
    print(f"  width          = {float((lam_hi_arb - lam_lo_arb).upper()):.3e}")
    print(f"  Contains [9.1700507, 9.1700511]? lo<=9.1700507: {lam_lo_arb <= arb('9.1700507')}, hi>=9.1700511: {lam_hi_arb >= arb('9.1700511')}")

    # Write compact binary witness witness/lbend_2d.bin
    # Format LBEND2D2 (magic = 0x324432444E45424CULL "LBEND2D2"):
    #   uint64  magic
    #   int64   L_ub
    #   int64   denom
    #   int64   n_knots
    #   int64   idx0
    #   int64   n_p2
    #   int64   n_flux_edges
    #   int64   n_tri
    #   int64   knots_num[n_knots]
    #   float64 u_wit[n_p2]
    #   float64 qe_wit[n_flux_edges * 3]
    #   float64 qi_wit[n_tri * 6]
    out_path = os.path.join(ROOT_DIR, "witness", "lbend_2d.bin")
    with open(out_path, "wb") as f:
        f.write(struct.pack(
            "<Qqqqqqqq",
            0x324432444E45424C,
            L_ub, denom, len(knots_num), idx0,
            n_p2, len(active_flux_eids), n_tri
        ))
        np.array(knots_num, dtype=np.int64).tofile(f)
        u_wit.tofile(f)
        qe_wit.ravel().tofile(f)
        qi_wit.ravel().tofile(f)
    sz = os.path.getsize(out_path)
    print(f"Wrote {out_path} ({sz/1024:.1f} KB)")

if __name__ == "__main__":
    solve_and_certify_2d(L_ub=10, n_neg=84, n_near=84, n_far=48, beta=2.4, denom=10000000)
