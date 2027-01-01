#!/usr/bin/env python3
"""
3D Fichera Layer Theorem B (P3 + RT3 Enclosure):
Certified Two-Sided Enclosure of lambda_1(Lambda) via Graded P3 Primal +
Bounded-Residual RT3 Dual Flux on C_6(R_ub).
"""
import math
import os
import struct
import time
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh, splu, spilu, cg, gmres, LinearOperator
from flint import arb, arb_mat, ctx

ctx.prec = 169

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

PERMS3 = [
    (0, 1, 2),
    (0, 2, 1),
    (1, 0, 2),
    (1, 2, 0),
    (2, 0, 1),
    (2, 1, 0),
]


def poly3_mul(p, q):
    r = {}
    for (a1, b1, c1), v1 in p.items():
        for (a2, b2, c2), v2 in q.items():
            k = (a1 + a2, b1 + b2, c1 + c2)
            r[k] = r.get(k, Fraction(0)) + v1 * v2
            if r[k] == 0:
                del r[k]
    return r


def poly3_add(p, q, scale=Fraction(1)):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Fraction(0)) + v * scale
        if r[k] == 0:
            del r[k]
    return r


def int_T_hat_3d(p):
    tot = Fraction(0)
    for (a, b, c), v in p.items():
        tot += v * Fraction(1, (c + 1) * (b + c + 2) * (a + b + c + 3))
    return tot


def eval_poly3(p, x0, x1, x2):
    tot = Fraction(0)
    for (a, b, c), v in p.items():
        tot += v * (x0 ** a) * (x1 ** b) * (x2 ** c)
    return tot


def d_poly3(p, var):
    r = {}
    for (a, b, c), v in p.items():
        if var == 0 and a > 0:
            r[(a - 1, b, c)] = v * a
        elif var == 1 and b > 0:
            r[(a, b - 1, c)] = v * b
        elif var == 2 and c > 0:
            r[(a, b, c - 1)] = v * c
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
            raise RuntimeError(f"Singular matrix at col {col}")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for row in range(n):
            if row != col and A[row][col] != 0:
                fac = A[row][col]
                A[row] = [A[row][j] - fac * A[col][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def build_3d_ref_p3_rt3():
    """
    Exact rational reference matrices for 3D P3 (20 DOFs) and RT3 (70 DOFs) on T_hat.
    """
    vs = [
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1), Fraction(1)),
    ]
    # 20 P3 nodes on T_hat (exact 3x barycentric grid):
    #   0..3:   vertices v0, v1, v2, v3
    #   4..15:  2 edge interior points per edge (a,b) in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
    #           (2*va+vb)/3, (va+2*vb)/3
    #   16..19: 4 face centroids (opposite v0, v1, v2, v3):
    #           (v1+v2+v3)/3, (v0+v2+v3)/3, (v0+v1+v3)/3, (v0+v1+v2)/3
    p3_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    p3_faces = [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]
    p3_nodes = list(vs)
    for (a, b) in p3_edges:
        p3_nodes.append(tuple((2 * vs[a][k] + vs[b][k]) / 3 for k in range(3)))
        p3_nodes.append(tuple((vs[a][k] + 2 * vs[b][k]) / 3 for k in range(3)))
    for (a, b, c) in p3_faces:
        p3_nodes.append(tuple((vs[a][k] + vs[b][k] + vs[c][k]) / 3 for k in range(3)))
    if len(p3_nodes) != 20:
        raise RuntimeError("Expected 20 P3 nodes")

    mons3 = []
    for deg in range(4):
        for a in range(deg, -1, -1):
            for b in range(deg - a, -1, -1):
                c = deg - a - b
                mons3.append((a, b, c))
    if len(mons3) != 20:
        raise RuntimeError("Expected 20 P3 monomials")

    V_p3 = [[(x0**a)*(x1**b)*(x2**c) for (a,b,c) in mons3] for (x0,x1,x2) in p3_nodes]
    C_p3 = exact_mat_inv(V_p3)
    p3_basis = [{mons3[i]: C_p3[i][j] for i in range(20) if C_p3[i][j] != 0} for j in range(20)]

    M_p3 = [[int_T_hat_3d(poly3_mul(p3_basis[i], p3_basis[j])) for j in range(20)] for i in range(20)]
    K_p3 = [
        [[int_T_hat_3d(poly3_mul(d_poly3(p3_basis[i], alpha), d_poly3(p3_basis[j], alpha)))
          for j in range(20)] for i in range(20)]
        for alpha in range(3)
    ]

    # Exact face quadrature weights for P3 on reference triangle T_hat_2 (area 1/2):
    # 10 nodes on (va, vb, vc): va, vb, vc, (2va+vb)/3, (va+2vb)/3, (2va+vc)/3, (va+2vc)/3, (2vb+vc)/3, (vb+2vc)/3, (va+vb+vc)/3
    # In (xi, eta) on T_hat_2: va=(0,0), vb=(1,0), vc=(0,1):
    # Compute exact face quadrature weights via Vandermonde inversion.
    t2_pts = [
        (Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)),
        (Fraction(1,3), Fraction(0)), (Fraction(2,3), Fraction(0)),
        (Fraction(0), Fraction(1,3)), (Fraction(0), Fraction(2,3)),
        (Fraction(2,3), Fraction(1,3)), (Fraction(1,3), Fraction(2,3)),
        (Fraction(1,3), Fraction(1,3)),
    ]
    t2_mons = [(a, b) for d in range(4) for a in range(d, -1, -1) for b in [d - a]]
    Vt2 = [[(xi**a)*(eta**b) for (a,b) in t2_mons] for (xi,eta) in t2_pts]
    Ct2 = exact_mat_inv(Vt2)  # col j is poly for node j
    fquad_w = []
    for j in range(10):
        w = Fraction(0)
        for i, (a, b) in enumerate(t2_mons):
            # \int_{T_hat_2} xi^a eta^b dxi deta = a! b! / (a+b+2)!
            w += Ct2[i][j] * Fraction(math.factorial(a) * math.factorial(b), math.factorial(a + b + 2))
        fquad_w.append(w)
    if sum(fquad_w) != Fraction(1, 2):
        raise RuntimeError("Face quadrature weights must sum to 1/2")

    # RT3 monomial basis (70): 3*20 + 10
    rt_mons = []
    for m in mons3:
        rt_mons.append(({m: Fraction(1)}, {}, {}))
    for m in mons3:
        rt_mons.append(({}, {m: Fraction(1)}, {}))
    for m in mons3:
        rt_mons.append(({}, {}, {m: Fraction(1)}))
    hom3 = [m for m in mons3 if sum(m) == 3]
    if len(hom3) != 10:
        raise RuntimeError("Expected 10 homogeneous degree-3 monomials")
    for (a, b, c) in hom3:
        rt_mons.append((
            {(a+1, b, c): Fraction(1)},
            {(a, b+1, c): Fraction(1)},
            {(a, b, c+1): Fraction(1)},
        ))
    if len(rt_mons) != 70:
        raise RuntimeError("Expected 70 RT3 monomials")

    faces_def = [
        ((1, 2, 3), (Fraction(1),  Fraction(0),  Fraction(0))),
        ((0, 2, 3), (Fraction(-1), Fraction(1),  Fraction(0))),
        ((0, 1, 3), (Fraction(0),  Fraction(-1), Fraction(1))),
        ((0, 1, 2), (Fraction(0),  Fraction(0),  Fraction(-1))),
    ]
    D_rt = [[Fraction(0)] * 70 for _ in range(70)]
    row = 0
    for (ia, ib, ic), nvec in faces_def:
        va, vb, vc = vs[ia], vs[ib], vs[ic]
        fnodes = [
            va, vb, vc,
            tuple((2*va[k] + vb[k]) / 3 for k in range(3)),
            tuple((va[k] + 2*vb[k]) / 3 for k in range(3)),
            tuple((2*va[k] + vc[k]) / 3 for k in range(3)),
            tuple((va[k] + 2*vc[k]) / 3 for k in range(3)),
            tuple((2*vb[k] + vc[k]) / 3 for k in range(3)),
            tuple((vb[k] + 2*vc[k]) / 3 for k in range(3)),
            tuple((va[k] + vb[k] + vc[k]) / 3 for k in range(3)),
        ]
        for (x0, x1, x2) in fnodes:
            for j in range(70):
                D_rt[row][j] = (
                    eval_poly3(rt_mons[j][0], x0, x1, x2) * nvec[0]
                    + eval_poly3(rt_mons[j][1], x0, x1, x2) * nvec[1]
                    + eval_poly3(rt_mons[j][2], x0, x1, x2) * nvec[2]
                )
            row += 1
    p2_mons = [m for m in mons3 if sum(m) <= 2]
    if len(p2_mons) != 10:
        raise RuntimeError("Expected 10 P2 monomials")
    for comp in range(3):
        for pm in p2_mons:
            for j in range(70):
                D_rt[row][j] = int_T_hat_3d(poly3_mul(rt_mons[j][comp], {pm: Fraction(1)}))
            row += 1
    if row != 70:
        raise RuntimeError("Expected 70 RT3 DOF rows")

    # Fast exact rational matrix inversion using flint fmpq_mat!
    from flint import fmpq, fmpq_mat
    D_fm = fmpq_mat(70, 70, [fmpq(x.numerator, x.denominator) for r in D_rt for x in r])
    C_fm = D_fm.inv()
    # Build polynomial Gram matrix on P4 (35 monomials) for ultra-fast exact G_rt computation!
    mons4 = [(a, b, c) for d in range(5) for a in range(d, -1, -1) for b in range(d - a, -1, -1) for c in [d - a - b]]
    if len(mons4) != 35:
        raise RuntimeError("Expected 35 P4 monomials")
    m4_idx = {m: i for i, m in enumerate(mons4)}
    # Gram matrix of P4 monomials on T_hat (35 x 35)
    Gram4 = fmpq_mat(35, 35, [
        fmpq(1, (c1+c2+1)*(b1+b2+c1+c2+2)*(a1+a2+b1+b2+c1+c2+3))
        for (a1,b1,c1) in mons4 for (a2,b2,c2) in mons4
    ])
    # Map each RT3 monomial basis function to P4 coefficients for each component alpha=0,1,2: E_mon[alpha] (35 x 70)
    G_rt = []
    E_rt = []
    for alpha in range(3):
        E_entries = [fmpq(0)] * (35 * 70)
        for j in range(70):
            for m, v in rt_mons[j][alpha].items():
                E_entries[m4_idx[m] * 70 + j] = fmpq(v.numerator, v.denominator)
        E_mon = fmpq_mat(35, 70, E_entries)
        E_b = E_mon * C_fm  # (35 x 70): col j is P4 coeffs of alpha-comp of RT3 basis j
        E_rt.append(E_b)
        G_a = E_b.transpose() * Gram4 * E_b
        G_rt.append([[Fraction(int(G_a[i, j].p), int(G_a[i, j].q)) for j in range(70)] for i in range(70)])

    # Exact Div_nodal (20 x 70): evaluate div(rt_basis_j) at the 20 P3 nodes!
    # Div of rt_mons[j] at node k:
    Div_mon = fmpq_mat(20, 70, [
        fmpq(0) for _ in range(20 * 70)
    ])
    for j in range(70):
        div_mj = poly3_add(poly3_add(d_poly3(rt_mons[j][0], 0), d_poly3(rt_mons[j][1], 1)), d_poly3(rt_mons[j][2], 2))
        for k in range(20):
            val = eval_poly3(div_mj, p3_nodes[k][0], p3_nodes[k][1], p3_nodes[k][2])
            Div_mon[k, j] = fmpq(val.numerator, val.denominator)
    Div_fm = Div_mon * C_fm
    Div_nodal = [[Fraction(int(Div_fm[i, j].p), int(Div_fm[i, j].q)) for j in range(70)] for i in range(20)]
    M_p3_fm = fmpq_mat(20, 20, [fmpq(x.numerator, x.denominator) for r in M_p3 for x in r])
    B_div_fm = M_p3_fm * Div_fm
    B_div = [[Fraction(int(B_div_fm[i, j].p), int(B_div_fm[i, j].q)) for j in range(70)] for i in range(20)]

    # Verify divergence theorem on all 70 basis functions!
    w_mean_p3 = [sum(M_p3[i][j] for j in range(20)) for i in range(20)]
    for j in range(70):
        lhs = sum(w_mean_p3[k] * Div_nodal[k][j] for k in range(20))
        rhs = fquad_w[j % 10] if j < 40 else Fraction(0)
        if lhs != rhs:
            raise RuntimeError(f"3D RT3 div theorem mismatch j={j}: {lhs} != {rhs}")

    return M_p3, K_p3, G_rt, Div_nodal, B_div, fquad_w


def make_graded_knots_3d(R_ub=10, n_neg=8, n_near=8, n_far=10, beta=2.4, denom=1000000):
    neg = [-round(((n_neg - k) / n_neg) ** beta * denom) for k in range(n_neg + 1)]
    neg[0] = -denom; neg[-1] = 0
    neg = sorted(set(neg))

    pos = [0]
    for k in range(1, n_near + 1):
        pos.append(round(((k / n_near) ** beta) * denom))
    for k in range(1, n_far + 1):
        s = k / n_far
        pos.append(denom + round(((R_ub - 1) * (s ** 1.45)) * denom))
    pos[-1] = R_ub * denom
    pos = sorted(set(pos))
    knots_num = neg + pos[1:]
    if not (0 in knots_num and knots_num[0] == -denom and knots_num[-1] == R_ub * denom):
        raise RuntimeError("Invalid 3D knot endpoints")
    return knots_num, denom


def build_c6_mesh(knots_num, idx0):
    M = len(knots_num) - 1
    tet_v = []
    tet_perm = []
    for i0 in range(0, idx0):
        for i1 in range(i0, M):
            for i2 in range(i1, M):
                for pid, p in enumerate(PERMS3):
                    c = [4*i0 + 1, 4*i1 + 1, 4*i2 + 1]
                    c[p[0]] += 2
                    c[p[1]] += 1
                    if not (c[0] < c[1] < c[2]):
                        continue
                    v0 = (i0, i1, i2)
                    v1 = list(v0); v1[p[0]] += 1; v1 = tuple(v1)
                    v2 = list(v1); v2[p[1]] += 1; v2 = tuple(v2)
                    v3 = list(v2); v3[p[2]] += 1; v3 = tuple(v3)
                    tet_v.append((v0, v1, v2, v3))
                    tet_perm.append(pid)
    return tet_v, np.array(tet_perm, dtype=np.int8)


def run_3d_p3_thmb(R_ub=10, n_neg=8, n_near=8, n_far=10, beta=2.4, denom=1000000,
                   lam_star_lo_str="9.17003220", do_rt3=True, save_witness=False):
    t0 = time.time()
    M_p3_f, K_p3_f, G_rt_f, Div_f, B_div_f, fquad_w_f = build_3d_ref_p3_rt3()
    M_p3 = np.array([[float(x) for x in r] for r in M_p3_f])
    K_p3 = [np.array([[float(x) for x in r] for r in K_p3_f[a]]) for a in range(3)]
    G_rt = [np.array([[float(x) for x in r] for r in G_rt_f[a]]) for a in range(3)]
    Div_nodal = np.array([[float(x) for x in r] for r in Div_f])
    B_div = np.array([[float(x) for x in r] for r in B_div_f])
    fquad_w = np.array([float(x) for x in fquad_w_f])
    t_ref = time.time() - t0

    knots_num, denom = make_graded_knots_3d(R_ub, n_neg, n_near, n_far, beta, denom)
    knots = np.array(knots_num, dtype=np.float64) / denom
    idx0 = knots_num.index(0)
    M = len(knots_num) - 1
    hs = np.diff(knots)

    tet_v, tet_perm = build_c6_mesh(knots_num, idx0)
    n_tet = len(tet_v)
    print(f"3D P3+RT3 C_6: R={R_ub}, M={M} (idx0={idx0}), h_min={hs[idx0]:.5f}, n_tet={n_tet} (ref={t_ref:.2f}s)", flush=True)

    # P3 DOFs on 3x integer grid [0, 3*M]^3
    p3_edges = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    p3_faces = [(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
    p3_map = {}
    tet_p3 = np.full((n_tet, 20), -1, dtype=np.int32)
    stride3 = 3 * M + 1
    for t, (v0, v1, v2, v3) in enumerate(tet_v):
        vs = (v0, v1, v2, v3)
        pts3 = [(3*v[0], 3*v[1], 3*v[2]) for v in vs]
        for (a, b) in p3_edges:
            pts3.append((2*vs[a][0]+vs[b][0], 2*vs[a][1]+vs[b][1], 2*vs[a][2]+vs[b][2]))
            pts3.append((vs[a][0]+2*vs[b][0], vs[a][1]+2*vs[b][1], vs[a][2]+2*vs[b][2]))
        for (a, b, c) in p3_faces:
            pts3.append((vs[a][0]+vs[b][0]+vs[c][0], vs[a][1]+vs[b][1]+vs[c][1], vs[a][2]+vs[b][2]+vs[c][2]))
        for loc, (a, b, c) in enumerate(pts3):
            is_dir = (
                a == 0 or b == 0 or c == 0
                or a == 3*M or b == 3*M or c == 3*M
                or (a == 3*idx0 and b >= 3*idx0 and c >= 3*idx0)
                or (b == 3*idx0 and a >= 3*idx0 and c >= 3*idx0)
                or (c == 3*idx0 and a >= 3*idx0 and b >= 3*idx0)
            )
            if not is_dir:
                key = (a * stride3 + b) * stride3 + c
                did = p3_map.get(key)
                if did is None:
                    did = len(p3_map)
                    p3_map[key] = did
                tet_p3[t, loc] = did
    n_p3 = len(p3_map)

    tet_h = np.empty((n_tet, 3), dtype=np.float64)
    for t, (v0, v1, v2, v3) in enumerate(tet_v):
        p = PERMS3[tet_perm[t]]
        hb_raw = (hs[v0[0]], hs[v0[1]], hs[v0[2]])
        tet_h[t] = (hb_raw[p[0]], hb_raw[p[1]], hb_raw[p[2]])
    dets = tet_h[:, 0] * tet_h[:, 1] * tet_h[:, 2]
    inv_h0_sq = dets / (tet_h[:, 0] ** 2)
    inv_h1_sq = dets / (tet_h[:, 1] ** 2)
    inv_h2_sq = dets / (tet_h[:, 2] ** 2)

    rows_l, cols_l, va_l, vm_l = [], [], [], []
    for i in range(20):
        fi = tet_p3[:, i]; mi = fi >= 0
        for j in range(20):
            fj = tet_p3[:, j]; mij = mi & (fj >= 0)
            if not np.any(mij): continue
            rows_l.append(fi[mij]); cols_l.append(fj[mij])
            va_l.append(inv_h0_sq[mij]*K_p3[0][i,j] + inv_h1_sq[mij]*K_p3[1][i,j] + inv_h2_sq[mij]*K_p3[2][i,j])
            vm_l.append(dets[mij] * M_p3[i, j])
    A_p3 = sparse.csc_matrix((np.concatenate(va_l), (np.concatenate(rows_l), np.concatenate(cols_l))), shape=(n_p3, n_p3))
    M_p3_g = sparse.csc_matrix((np.concatenate(vm_l), (np.concatenate(rows_l), np.concatenate(cols_l))), shape=(n_p3, n_p3))
    A_p3.sum_duplicates(); M_p3_g.sum_duplicates()

    t_eig0 = time.time()
    vals, vecs = eigsh(A_p3, k=1, M=M_p3_g, sigma=8.91, which="LM", tol=1e-13)
    u_vec = vecs[:, 0]
    u_vec /= math.sqrt(float(u_vec @ (M_p3_g @ u_vec)))
    if u_vec.sum() < 0:
        u_vec = -u_vec
    lam_ub_flt = float(vals[0])
    print(f"3D P3: n_p3={n_p3}, lam_ub_flt = {lam_ub_flt:.10f} (eig={time.time()-t_eig0:.2f}s)", flush=True)
    if not do_rt3:
        return lam_ub_flt, None

    # Build RT3 faces
    t_f0 = time.time()
    face_map = {}
    face_type = []
    tet_faces = np.empty((n_tet, 4), dtype=np.int32)
    tet_signs = np.empty((n_tet, 4), dtype=np.int8)
    face_defs = [(1, 2, 3, 0), (0, 2, 3, 1), (0, 1, 3, 2), (0, 1, 2, 3)]
    stride1 = M + 1
    def vid1(v):
        return (v[0] * stride1 + v[1]) * stride1 + v[2]

    for t, (v0, v1, v2, v3) in enumerate(tet_v):
        vs = (v0, v1, v2, v3)
        for f, (ia, ib, ic, io) in enumerate(face_defs):
            va, vb, vc, vo = vs[ia], vs[ib], vs[ic], vs[io]
            key = (vid1(va), vid1(vb), vid1(vc))
            fid = face_map.get(key)
            if fid is None:
                fid = len(face_map)
                face_map[key] = fid
                is_phys_dir = (
                    (va[0]==0 and vb[0]==0 and vc[0]==0)
                    or (va[1]==0 and vb[1]==0 and vc[1]==0)
                    or (va[2]==0 and vb[2]==0 and vc[2]==0)
                    or (va[0]==idx0 and vb[0]==idx0 and vc[0]==idx0 and va[1]>=idx0 and vb[1]>=idx0 and vc[1]>=idx0 and va[2]>=idx0 and vb[2]>=idx0 and vc[2]>=idx0)
                    or (va[1]==idx0 and vb[1]==idx0 and vc[1]==idx0 and va[0]>=idx0 and vb[0]>=idx0 and vc[0]>=idx0 and va[2]>=idx0 and vb[2]>=idx0 and vc[2]>=idx0)
                    or (va[2]==idx0 and vb[2]==idx0 and vc[2]==idx0 and va[0]>=idx0 and vb[0]>=idx0 and vc[0]>=idx0 and va[1]>=idx0 and vb[1]>=idx0 and vc[1]>=idx0)
                )
                is_neum = (
                    (va[0]==va[1] and vb[0]==vb[1] and vc[0]==vc[1])
                    or (va[1]==va[2] and vb[1]==vb[2] and vc[1]==vc[2])
                    or (va[0]==M and vb[0]==M and vc[0]==M)
                    or (va[1]==M and vb[1]==M and vc[1]==M)
                    or (va[2]==M and vb[2]==M and vc[2]==M)
                )
                face_type.append(2 if is_phys_dir else (1 if is_neum else 0))
            ux, uy, uz = vb[0]-va[0], vb[1]-va[1], vb[2]-va[2]
            wx, wy, wz = vc[0]-va[0], vc[1]-va[1], vc[2]-va[2]
            nx, ny, nz = uy*wz - uz*wy, uz*wx - ux*wz, ux*wy - uy*wx
            dot = (vo[0]-va[0])*nx + (vo[1]-va[1])*ny + (vo[2]-va[2])*nz
            if dot == 0:
                raise RuntimeError("Degenerate 3D tetrahedron")
            tet_faces[t, f] = fid
            tet_signs[t, f] = 1 if dot < 0 else -1

    n_faces = len(face_map)
    lam_face_id = np.full(n_faces, -1, dtype=np.int32)
    n_lam_faces = 0
    for fid, ft in enumerate(face_type):
        if ft in (0, 1):
            lam_face_id[fid] = n_lam_faces
            n_lam_faces += 1
    n_lam_dof = 10 * n_lam_faces
    print(f"3D RT3 faces={n_faces}, lam_faces={n_lam_faces}, n_lam_dof={n_lam_dof} ({time.time()-t_f0:.2f}s)", flush=True)

    # Static condensation of 90x90 local saddle system (70 q + 20 p) -> 40x40 face block
    t_asm0 = time.time()
    s_inv_cache = {}
    rhs_lam = np.zeros(n_lam_dof, dtype=np.float64)
    max_entries = n_tet * 1600
    rows_h = np.empty(max_entries, dtype=np.int32)
    cols_h = np.empty(max_entries, dtype=np.int32)
    vals_h = np.empty(max_entries, dtype=np.float64)
    ptr = 0

    tet_cache_key = []
    tet_rhs_div = np.empty((n_tet, 20), dtype=np.float64)
    tet_act_info = []

    for t in range(n_tet):
        v0 = tet_v[t][0]
        p = PERMS3[tet_perm[t]]
        dh_raw = (knots_num[v0[0]+1]-knots_num[v0[0]],
                  knots_num[v0[1]+1]-knots_num[v0[1]],
                  knots_num[v0[2]+1]-knots_num[v0[2]])
        ckey = (dh_raw[p[0]], dh_raw[p[1]], dh_raw[p[2]])
        tet_cache_key.append(ckey)

        S_inv = s_inv_cache.get(ckey)
        if S_inv is None:
            ha, hb, hc = ckey[0]/denom, ckey[1]/denom, ckey[2]/denom
            det = ha * hb * hc
            Mq = (ha*ha/det)*G_rt[0] + (hb*hb/det)*G_rt[1] + (hc*hc/det)*G_rt[2]
            S = np.zeros((90, 90), dtype=np.float64)
            S[:70, :70] = Mq
            S[:70, 70:] = -B_div.T
            S[70:, :70] = -B_div
            ds = np.ones(90, dtype=np.float64)
            ds[:70] = 1.0 / np.sqrt(np.diag(Mq))
            S_eq = (S * ds[:, None]) * ds[None, :]
            S_eq_inv = np.linalg.inv(S_eq)
            S_inv = (S_eq_inv * ds[:, None]) * ds[None, :]
            s_inv_cache[ckey] = S_inv

        u_loc = np.array([u_vec[tet_p3[t, i]] if tet_p3[t, i] >= 0 else 0.0 for i in range(20)])
        rdiv = dets[t] * (M_p3 @ u_loc)
        tet_rhs_div[t] = rdiv

        act_loc, act_glob = [], []
        for f in range(4):
            lf = lam_face_id[tet_faces[t, f]]
            if lf >= 0:
                base_l = 10 * f
                base_g = 10 * lf
                for k in range(10):
                    act_loc.append(base_l + k)
                    act_glob.append(base_g + k)
        tet_act_info.append((act_loc, act_glob))
        m = len(act_loc)
        H_loc = S_inv[np.ix_(act_loc, act_loc)]
        g_loc = S_inv[np.ix_(act_loc, range(70, 90))] @ rdiv
        ag = np.array(act_glob, dtype=np.int32)
        rhs_lam[ag] += g_loc
        n2 = m * m
        rows_h[ptr:ptr+n2] = np.repeat(ag, m)
        cols_h[ptr:ptr+n2] = np.tile(ag, m)
        vals_h[ptr:ptr+n2] = H_loc.ravel()
        ptr += n2

    H_glob = sparse.csc_matrix((vals_h[:ptr], (rows_h[:ptr], cols_h[:ptr])), shape=(n_lam_dof, n_lam_dof))
    H_glob.sum_duplicates()
    print(f"3D H_glob assembled: nnz={H_glob.nnz}, unique_tets={len(s_inv_cache)} ({time.time()-t_asm0:.2f}s)", flush=True)

    # Solve H_glob @ lam_vec = rhs_lam via equilibrated spilu + GMRES (handles non-symmetric ILU cleanly!)
    # Plus exact physical initial guess lam_F ~ (1/lam_ub) * M_face * u_h|_F!
    t_sol0 = time.time()
    # Compute 10x10 face P3 mass matrix M_face on T_hat_2 for physical initial guess
    t2_pts = [
        (0.0, 0.0), (1.0, 0.0), (0.0, 1.0),
        (1.0/3, 0.0), (2.0/3, 0.0), (0.0, 1.0/3), (0.0, 2.0/3),
        (2.0/3, 1.0/3), (1.0/3, 2.0/3), (1.0/3, 1.0/3),
    ]
    t2_mons = [(a, b) for d in range(4) for a in range(d, -1, -1) for b in [d - a]]
    Vt2 = np.array([[(xi**a)*(eta**b) for (a,b) in t2_mons] for (xi,eta) in t2_pts], dtype=np.float64)
    Ct2 = np.linalg.inv(Vt2)
    G_t2 = np.array([[math.factorial(a1+a2)*math.factorial(b1+b2)/math.factorial(a1+a2+b1+b2+2)
                      for (a2,b2) in t2_mons] for (a1,b1) in t2_mons], dtype=np.float64)
    M_face = Ct2.T @ G_t2 @ Ct2

    # Build initial guess lam_init from u_vec on each lam_face
    lam_init = np.zeros(n_lam_dof, dtype=np.float64)
    face_p3_idx = [
        [1, 2, 3, 10, 11, 12, 13, 14, 15, 16],  # face 0: (v1, v2, v3)
        [0, 2, 3,  6,  7,  8,  9, 14, 15, 17],  # face 1: (v0, v2, v3)
        [0, 1, 3,  4,  5,  8,  9, 12, 13, 18],  # face 2: (v0, v1, v3)
        [0, 1, 2,  4,  5,  6,  7, 10, 11, 19],  # face 3: (v0, v1, v2)
    ]
    lf_filled = np.zeros(n_lam_faces, dtype=bool)
    for t in range(n_tet):
        for f in range(4):
            lf = lam_face_id[tet_faces[t, f]]
            if lf >= 0 and not lf_filled[lf]:
                lf_filled[lf] = True
                uf = np.array([u_vec[tet_p3[t, idx]] if tet_p3[t, idx] >= 0 else 0.0 for idx in face_p3_idx[f]])
                lam_init[10*lf : 10*lf+10] = (M_face @ uf) / lam_ub_flt

    # Check both +lam_init and -lam_init to pick the sign minimizing residual
    r_pos = np.linalg.norm(rhs_lam - H_glob @ lam_init)
    r_neg = np.linalg.norm(rhs_lam - H_glob @ (-lam_init))
    if r_neg < r_pos:
        lam_init = -lam_init
    print(f"  Initial guess rel_res = {min(r_pos, r_neg)/np.linalg.norm(rhs_lam):.3e}", flush=True)

    d_h = 1.0 / np.sqrt(np.maximum(H_glob.diagonal(), 1e-300))
    D_mat = sparse.diags(d_h, format="csc")
    H_eq = (D_mat @ H_glob @ D_mat).tocsc()
    rhs_eq = d_h * rhs_lam
    y0 = lam_init / d_h

    ilu = spilu(H_eq, drop_tol=2e-3, fill_factor=12)
    M_prec = LinearOperator(H_eq.shape, matvec=ilu.solve)
    it_count = [0]
    y_vec, info = gmres(H_eq, rhs_eq, x0=y0, rtol=1e-12, atol=0.0, restart=60, maxiter=400, M=M_prec,
                        callback=lambda r: it_count.__setitem__(0, it_count[0]+1), callback_type="pr_norm")
    rel_res = np.linalg.norm(rhs_eq - H_eq @ y_vec) / np.linalg.norm(rhs_eq)
    print(f"3D H_glob GMRES: info={info}, iters={it_count[0]}, rel_res={rel_res:.2e} ({time.time()-t_sol0:.2f}s)", flush=True)
    lam_vec = d_h * y_vec

    # Recover Q_face, Q_int + dual graph-Laplacian exact mean-flux polish + interior bubble polish!
    t_rec0 = time.time()
    Q_face = np.zeros((n_faces, 10), dtype=np.float64)
    Q_face_seen = np.zeros(n_faces, dtype=bool)
    Q_int = np.zeros((n_tet, 30), dtype=np.float64)
    max_jump = 0.0
    max_neum = 0.0
    for t in range(n_tet):
        S_inv = s_inv_cache[tet_cache_key[t]]
        act_loc, act_glob = tet_act_info[t]
        rhs90 = np.zeros(90, dtype=np.float64)
        for loc, glob in zip(act_loc, act_glob):
            rhs90[loc] = -lam_vec[glob]
        rhs90[70:] = tet_rhs_div[t]
        q_loc = (S_inv @ rhs90)[:70]
        Q_int[t] = q_loc[40:70]
        for f in range(4):
            fid = tet_faces[t, f]
            val = float(tet_signs[t, f]) * q_loc[10*f : 10*f+10]
            if face_type[fid] == 1:
                max_neum = max(max_neum, float(np.max(np.abs(val))))
            else:
                if not Q_face_seen[fid]:
                    Q_face[fid] = val
                    Q_face_seen[fid] = True
                else:
                    max_jump = max(max_jump, float(np.max(np.abs(Q_face[fid] - val))))
                    Q_face[fid] = 0.5 * (Q_face[fid] + val)

    active_flux_fids = [fid for fid, ft in enumerate(face_type) if ft != 1]
    ffi = np.full(n_faces, -1, dtype=np.int32)
    for idx, fid in enumerate(active_flux_fids):
        ffi[fid] = idx
    n_ff = len(active_flux_fids)

    dr, dc, dv = [], [], []
    for t in range(n_tet):
        for f in range(4):
            idx = ffi[tet_faces[t, f]]
            if idx >= 0:
                dr.append(t); dc.append(idx); dv.append(float(tet_signs[t, f]))
    D_graph = sparse.csc_matrix((dv, (dr, dc)), shape=(n_tet, n_ff))
    L_dual = (D_graph @ D_graph.T).tocsc()
    lu_dual = splu(L_dual)

    w_mean_p3 = M_p3.sum(axis=0)
    for _ in range(2):
        d_mean = np.zeros(n_tet, dtype=np.float64)
        for t in range(n_tet):
            u_loc = np.array([u_vec[tet_p3[t, i]] if tet_p3[t, i] >= 0 else 0.0 for i in range(20)])
            int_u = dets[t] * float(w_mean_p3 @ u_loc)
            int_div = 0.0
            for f in range(4):
                fid = tet_faces[t, f]
                if face_type[fid] != 1:
                    int_div += float(tet_signs[t, f]) * float(fquad_w @ Q_face[fid])
            d_mean[t] = int_u + int_div
        psi = lu_dual.solve(-d_mean)
        delta_c = D_graph.T @ psi  # shifts \int_F by delta_c (since sum(fquad_w)=1/2, add 2*delta_c!)
        Q_face[active_flux_fids] += (2.0 * delta_c)[:, None]

    _, _, Vt = np.linalg.svd(w_mean_p3.reshape(1, 20), full_matrices=True)
    P_mz = Vt[1:, :]  # (19, 20)
    B_mz_f = P_mz @ B_div[:, :40]
    B_mz_i = P_mz @ B_div[:, 40:70]
    s49_cache = {}
    for t in range(n_tet):
        ckey = tet_cache_key[t]
        pair = s49_cache.get(ckey)
        if pair is None:
            ha, hb, hc = ckey[0]/denom, ckey[1]/denom, ckey[2]/denom
            det = ha * hb * hc
            Mq = (ha*ha/det)*G_rt[0] + (hb*hb/det)*G_rt[1] + (hc*hc/det)*G_rt[2]
            S49 = np.zeros((49, 49), dtype=np.float64)
            S49[:30, :30] = Mq[40:70, 40:70]
            S49[:30, 30:] = B_mz_i.T
            S49[30:, :30] = B_mz_i
            ds49 = np.ones(49, dtype=np.float64)
            ds49[:30] = 1.0 / np.sqrt(np.diag(Mq[40:70, 40:70]))
            S49_eq = (S49 * ds49[:, None]) * ds49[None, :]
            S49_inv = (np.linalg.inv(S49_eq) * ds49[:, None]) * ds49[None, :]
            pair = (Mq[40:70, :40], S49, S49_inv)
            s49_cache[ckey] = pair
        Mq_if, S49, S49_inv = pair
        q_f = np.zeros(40, dtype=np.float64)
        for f in range(4):
            fid = tet_faces[t, f]
            if face_type[fid] != 1:
                q_f[10*f : 10*f+10] = float(tet_signs[t, f]) * Q_face[fid]
        r49 = np.zeros(49, dtype=np.float64)
        r49[:30] = -(Mq_if @ q_f)
        r49[30:] = -(P_mz @ tet_rhs_div[t]) - (B_mz_f @ q_f)
        sol49 = S49_inv @ r49
        sol49 += S49_inv @ (r49 - S49 @ sol49)
        Q_int[t] = sol49[:30]

    nu2 = ndu2 = nq2 = nr2 = 0.0
    for t in range(n_tet):
        ha, hb, hc = tet_h[t]
        det = dets[t]
        u_loc = np.array([u_vec[tet_p3[t, i]] if tet_p3[t, i] >= 0 else 0.0 for i in range(20)])
        q_loc = np.zeros(70, dtype=np.float64)
        for f in range(4):
            fid = tet_faces[t, f]
            if face_type[fid] != 1:
                q_loc[10*f : 10*f+10] = float(tet_signs[t, f]) * Q_face[fid]
        q_loc[40:70] = Q_int[t]
        r_loc = u_loc + (Div_nodal @ q_loc) / det
        nu2 += det * float(u_loc @ (M_p3 @ u_loc))
        ndu2 += (det/(ha*ha))*float(u_loc@(K_p3[0]@u_loc)) + (det/(hb*hb))*float(u_loc@(K_p3[1]@u_loc)) + (det/(hc*hc))*float(u_loc@(K_p3[2]@u_loc))
        nq2 += (ha*ha/det)*float(q_loc@(G_rt[0]@q_loc)) + (hb*hb/det)*float(q_loc@(G_rt[1]@q_loc)) + (hc*hc/det)*float(q_loc@(G_rt[2]@q_loc))
        nr2 += det * float(r_loc @ (M_p3 @ r_loc))

    rho = float(lam_star_lo_str)
    lam_t = ndu2 / nu2
    eta0 = math.sqrt(nq2 / nu2)
    r_rel = math.sqrt(nr2 / nu2)
    eta_eff = eta0 + (2.0 * (R_ub + 1.0) / math.pi) * r_rel
    lam_lo_f = (rho - lam_t) / (rho * eta_eff**2 - 1.0)
    print(f"3D RT3 recovery ({time.time()-t_rec0:.2f}s): max_jump={max_jump:.2e}, max_neum={max_neum:.2e}, ||r||/||u||={r_rel:.2e}", flush=True)
    print(f"3D P3+RT3 Theorem B (float): [{lam_lo_f:.8f}, {lam_t:.8f}], width = {lam_t - lam_lo_f:.6f} (total {time.time()-t0:.2f}s)", flush=True)

    if save_witness:
        u_wit = np.ascontiguousarray(u_vec, dtype=np.float64)
        qf_wit = np.ascontiguousarray(Q_face[active_flux_fids], dtype=np.float64)
        qi_wit = np.ascontiguousarray(Q_int, dtype=np.float64)
        if not (np.all(np.isfinite(u_wit)) and np.all(np.isfinite(qf_wit)) and np.all(np.isfinite(qi_wit))):
            raise RuntimeError("Non-finite 3D witness values")
        # Magic "THMB3DP3" = 0x33504433424D4854ULL
        out_path = os.path.join(ROOT_DIR, "witness", "thmb_3d.bin")
        with open(out_path, "wb") as f:
            f.write(struct.pack(
                "<Qqqqqqqq",
                0x33504433424D4854,
                R_ub, denom, len(knots_num), idx0,
                n_p3, n_ff, n_tet
            ))
            np.array(knots_num, dtype=np.int64).tofile(f)
            u_wit.tofile(f)
            qf_wit.ravel().tofile(f)
            qi_wit.ravel().tofile(f)
        sz_mb = os.path.getsize(out_path) / (1024 * 1024)
        print(f"Wrote {out_path} ({sz_mb:.2f} MB)", flush=True)

        # Quick 169-bit flint.arb verification directly on the saved witness arrays!
        t_arb0 = time.time()
        M_p3_a = arb_mat(20, 20, [arb(x.numerator)/arb(x.denominator) for r in M_p3_f for x in r])
        K_p3_a = [arb_mat(20, 20, [arb(x.numerator)/arb(x.denominator) for r in K_p3_f[a] for x in r]) for a in range(3)]
        G_rt_a = [arb_mat(70, 70, [arb(x.numerator)/arb(x.denominator) for r in G_rt_f[a] for x in r]) for a in range(3)]
        Div_a  = arb_mat(20, 70, [arb(x.numerator)/arb(x.denominator) for r in Div_f for x in r])

        # Build U_np (20 x n_tet) and Q_np (70 x n_tet) from witness
        U_np = np.zeros((20, n_tet), dtype=np.float64)
        for i in range(20):
            fi = tet_p3[:, i]; m = fi >= 0
            U_np[i, m] = u_wit[fi[m]]
        Q_np = np.zeros((70, n_tet), dtype=np.float64)
        for f in range(4):
            idx_f = ffi[tet_faces[:, f]]
            m = idx_f >= 0
            sgn_f = tet_signs[m, f].astype(np.float64)[:, None]
            Q_np[10*f : 10*f+10, m] = (sgn_f * qf_wit[idx_f[m]]).T
        Q_np[40:70, :] = qi_wit.T

        # Precompute exact arb step sizes and tet weights
        denom_a = arb(denom)
        hs_a = [arb(knots_num[i+1] - knots_num[i]) / denom_a for i in range(M)]
        # Accumulate in blocks of 2048 tets so memory stays tiny and C arb_mat_mul shines!
        norm_u_sq = arb(0); norm_du_sq = arb(0); norm_q_sq = arb(0); norm_r_sq = arb(0)
        BLK = 2048
        for t0_b in range(0, n_tet, BLK):
            t1_b = min(n_tet, t0_b + BLK)
            nb = t1_b - t0_b
            Ub = arb_mat(20, nb, U_np[:, t0_b:t1_b].ravel().tolist())
            Qb = arb_mat(70, nb, Q_np[:, t0_b:t1_b].ravel().tolist())
            DQb = Div_a * Qb

            det_b = []
            inv_det_b = []
            w_du = [[], [], []]
            w_q = [[], [], []]
            for t in range(t0_b, t1_b):
                v0 = tet_v[t][0]; p = PERMS3[tet_perm[t]]
                h_raw = (hs_a[v0[0]], hs_a[v0[1]], hs_a[v0[2]])
                ha, hb, hc = h_raw[p[0]], h_raw[p[1]], h_raw[p[2]]
                det = ha * hb * hc
                det_b.append(det)
                inv_det_b.append(arb(1) / det)
                w_du[0].append(hb * hc / ha)
                w_du[1].append(ha * hc / hb)
                w_du[2].append(ha * hb / hc)
                w_q[0].append(ha / (hb * hc))
                w_q[1].append(hb / (ha * hc))
                w_q[2].append(hc / (ha * hb))

            # Build Rb = Ub + DQb * diag(inv_det_b)
            Rb = arb_mat(20, nb, [Ub[i, j] + DQb[i, j] * inv_det_b[j] for i in range(20) for j in range(nb)])

            # Use trace identity tr(M * (X * diag(w) * X^T))!
            def quad_trace(Mat_sym, X_m, w_list, dim):
                XW = arb_mat(dim, nb, [X_m[i, j] * w_list[j] for i in range(dim) for j in range(nb)])
                S_m = XW * X_m.transpose()
                tot = arb(0)
                for i in range(dim):
                    for j in range(dim):
                        tot += Mat_sym[i, j] * S_m[i, j]
                return tot

            norm_u_sq += quad_trace(M_p3_a, Ub, det_b, 20)
            for a in range(3):
                norm_du_sq += quad_trace(K_p3_a[a], Ub, w_du[a], 20)
                norm_q_sq  += quad_trace(G_rt_a[a], Qb, w_q[a], 70)
            norm_r_sq += quad_trace(M_p3_a, Rb, det_b, 20)

        rho_a = arb(lam_star_lo_str)
        lam_tilde = norm_du_sq / norm_u_sq
        norm_u = norm_u_sq.sqrt()
        norm_q = norm_q_sq.sqrt()
        norm_r = norm_r_sq.sqrt()
        c_fried = arb(2 * (R_ub + 1)) / arb.pi()
        eta_eff_a = (norm_q + c_fried * norm_r) / norm_u
        lam_lo_a = (rho_a - lam_tilde) / (rho_a * eta_eff_a ** 2 - 1)
        print(f"169-bit arb 3D certification ({time.time()-t_arb0:.2f}s):", flush=True)
        print(f"  ||r||/||u||   <= {float((norm_r/norm_u).upper()):.3e}", flush=True)
        if not (rho_a > lam_tilde and lam_lo_a >= arb("8.91129100") and lam_tilde <= arb("8.91393762")):
            raise ValueError(f"Standalone 3D Layer enclosure failed canonical bounds: [{lam_lo_a}, {lam_tilde}]")
        print(f"  lam_1_lo_cert  = {lam_lo_a.lower().str(15)}", flush=True)
        print(f"  lam_1_hi_cert  = {lam_tilde.upper().str(15)}", flush=True)
        print(f"  width          = {float((lam_tilde - lam_lo_a).upper()):.6f}", flush=True)

    return lam_t, lam_lo_f


if __name__ == "__main__":
    run_3d_p3_thmb(R_ub=11, n_neg=10, n_near=10, n_far=10, beta=2.8, denom=1000000, do_rt3=True, save_witness=True)
