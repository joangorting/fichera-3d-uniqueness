#!/usr/bin/env python3
"""
Independent Verifier B for 3D Fichera layer and cross bound-state uniqueness and enclosures.
Dependencies: Python stdlib, numpy==2.6.0, python-flint==0.9.0, and compiled ldl_b.
Uses 169-bit flint.arb ball arithmetic, exact flint.fmpq_mat reference element
derivations, independent left-looking FE_UPWARD sparse interval LDL^T, pure
graph-topological fill-reducing ordering, and dual-geometry cross-verification.
"""
import argparse
import math
import os
import re
import resource
import struct
import subprocess
import sys
import tempfile
import time
import numpy as np
from flint import arb, arb_mat, ctx, fmpq, fmpq_mat

ctx.prec = 169

_INT_RE = re.compile(r"^[+-]?[0-9]+$")
_DEC_RE = re.compile(r"^[+-]?([0-9]+(\.[0-9]+)?|\.[0-9]+)$")

CANONICAL_CLAIM_KEYS = frozenset({
    "2d_sym_L2_n16_s10",
    "2d_odd_L2_n16_s10",
    "lbend_2d_lambda_star",
    "thma_triv_R2_d05_n12_s103",
    "thma_odd_R2_d05_n12_s103",
    "nc_triv_R2_d05_n12_s90",
    "nc_triv_R2_d05_n12_s115",
    "nc_odd_R2_d05_n12_s104",
    "thma_triv_R25_d05_n12_s41_40",
    "thma_odd_R25_d05_n12_s41_40",
    "nc_triv_R25_d05_n12_s90",
    "nc_triv_R25_d05_n12_s116",
    "nc_odd_R25_d05_n12_s104",
    "thmb_3d_lambda_1",
    "cross_2d_nn_L2_n16_s10",
    "cross_2d_dn_L2_n16_s10",
    "cross_2d_lambda_star",
    "cross_thma_nnn_triv_R2_d05_n10_s103",
    "cross_thma_nnn_odd_R2_d05_n10_s103",
    "cross_thma_dnn_R2_d05_n10_s103",
    "cross_thma_ddn_R2_d05_n10_s103",
    "cross_thma_ddd_R2_d05_n10_s103",
    "cross_nc_nnn_triv_R2_d05_n10_s70",
    "cross_nc_nnn_triv_R2_d05_n10_s138",
    "cross_nc_nnn_odd_R2_d05_n10_s120",
    "cross_nc_dnn_R2_d05_n10_s115",
    "cross_thma_nnn_triv_R25_d05_n10_s41_40",
    "cross_thma_nnn_odd_R25_d05_n10_s41_40",
    "cross_thma_dnn_R25_d05_n10_s41_40",
    "cross_thma_ddn_R25_d05_n10_s41_40",
    "cross_thma_ddd_R25_d05_n10_s41_40",
    "cross_nc_nnn_triv_R25_d05_n10_s70",
    "cross_nc_nnn_triv_R25_d05_n10_s120",
    "cross_nc_nnn_odd_R25_d05_n10_s110",
    "cross_nc_dnn_R25_d05_n10_s110",
    "cross_3d_lambda_1",
    "binding_gap_ratio",
})

G2_INT = np.array([
    [ 1, -1,  0],
    [-1,  2, -1],
    [ 0, -1,  1],
], dtype=np.int64)

G3_INT = np.array([
    [ 1, -1,  0,  0],
    [-1,  2, -1,  0],
    [ 0, -1,  2, -1],
    [ 0,  0, -1,  1],
], dtype=np.int64)

M3_INT = np.array([
    [ 8, -1, -1, -1],
    [-1,  8, -1, -1],
    [-1, -1,  8, -1],
    [-1, -1, -1,  8],
], dtype=np.int64)

PERMS3 = (
    (0, 1, 2), (0, 2, 1), (1, 0, 2),
    (1, 2, 0), (2, 0, 1), (2, 1, 0),
)


def parse_exact_decimal_arb(tok: str) -> arb:
    if not _DEC_RE.match(tok):
        raise ValueError(f"Invalid decimal claim token: {tok}")
    neg = tok.startswith("-")
    body = tok[1:] if tok[0] in "+-" else tok
    if "." in body:
        whole, frac = body.split(".", 1)
        num = int((whole or "0") + frac)
        den = 10 ** len(frac)
    else:
        num = int(body)
        den = 1
    if neg:
        num = -num
    return arb(num) / arb(den)


def fmt_outward_12_arb(val: arb, round_up: bool) -> str:
    scale = 10 ** 12
    scaled = val * arb(scale)
    q = math.ceil(float(scaled.upper())) if round_up else math.floor(float(scaled.lower()))
    if round_up:
        while not (arb(q) / arb(scale) >= val):
            q += 1
    else:
        while not (arb(q) / arb(scale) <= val):
            q -= 1
    if q < 0:
        raise ValueError(f"Negative outward formatted value: {val}")
    return f"{q // scale}.{q % scale:012d}"


def fmt_outward_10_arb(val: arb, round_up: bool) -> str:
    scale = 10 ** 10
    scaled = val * arb(scale)
    q = math.ceil(float(scaled.upper())) if round_up else math.floor(float(scaled.lower()))
    if round_up:
        while not (arb(q) / arb(scale) >= val):
            q += 1
    else:
        while not (arb(q) / arb(scale) <= val):
            q -= 1
    if q < 0:
        raise ValueError(f"Negative outward formatted value: {val}")
    return f"{q // scale}.{q % scale:010d}"


def fmt_outward_8_arb(val: arb, round_up: bool) -> str:
    scale = 10 ** 8
    scaled = val * arb(scale)
    q = math.ceil(float(scaled.upper())) if round_up else math.floor(float(scaled.lower()))
    if round_up:
        while not (arb(q) / arb(scale) >= val):
            q += 1
    else:
        while not (arb(q) / arb(scale) <= val):
            q -= 1
    if q < 0:
        raise ValueError(f"Negative outward formatted value: {val}")
    return f"{q // scale}.{q % scale:08d}"


def fmt_outward_sci_arb(val: arb, digits: int, round_up: bool) -> str:
    if digits < 1 or digits > 12:
        raise ValueError(f"Unsupported scientific digits: {digits}")
    if val == 0:
        return f"0.{'0' * digits}e+00"
    if not (val >= 0):
        raise ValueError(f"Negative outward scientific value: {val}")
    ten_d = 10 ** digits
    ten_d1 = ten_d * 10
    ref_x = float(val.upper()) if round_up else float(val.lower())
    if ref_x <= 0.0:
        ref_x = float(val.mid())
    e = math.floor(math.log10(ref_x))
    while (arb(10) ** (e + 1)) <= val:
        e += 1
    while (arb(10) ** e) > val:
        e -= 1
    scaled = val * (arb(10) ** (digits - e))
    q = math.ceil(float(scaled.upper())) if round_up else math.floor(float(scaled.lower()))
    while q >= ten_d1:
        q = (q + 9) // 10 if round_up else q // 10
        e += 1
    while q < ten_d:
        q *= 10
        e -= 1
    if round_up:
        while not (arb(q) * (arb(10) ** (e - digits)) >= val):
            q += 1
            if q >= ten_d1:
                q = ten_d
                e += 1
    else:
        while not (arb(q) * (arb(10) ** (e - digits)) <= val):
            q -= 1
            if q < ten_d:
                q = ten_d1 - 1
                e -= 1
    return f"{q // ten_d}.{q % ten_d:0{digits}d}e{e:+03d}"


def load_claims(path: str) -> dict:
    claims = {}
    if not os.path.exists(path):
        raise FileNotFoundError(f"Missing claims file: {path}")
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            if len(parts) != 4:
                raise ValueError(f"Malformed line in claims file: {s}")
            key, kind, s1, s2 = parts[0], parts[1], parts[2], parts[3]
            if key in claims:
                raise ValueError(f"Duplicate claim key: {key}")
            if key not in CANONICAL_CLAIM_KEYS:
                raise ValueError(f"Unknown claim key: {key}")
            if kind == "interval":
                v1 = parse_exact_decimal_arb(s1)
                v2 = parse_exact_decimal_arb(s2)
                if not (v1 <= v2):
                    raise ValueError(f"Inverted interval claim: {key}")
                claims[key] = ("interval", v1, v2)
            elif kind == "inertia":
                if not (_INT_RE.match(s1) and _INT_RE.match(s2)):
                    raise ValueError(f"Invalid integer claim token: {s}")
                claims[key] = ("inertia", int(s1), int(s2))
            else:
                raise ValueError(f"Unknown claim kind: {kind}")
    if len(claims) != len(CANONICAL_CLAIM_KEYS):
        missing = sorted(CANONICAL_CLAIM_KEYS - set(claims.keys()))
        raise ValueError(f"Claims file missing required keys: {missing}")
    return claims


def check_interval_claim(claims: dict, verified_keys: set, key: str, lo_arb: arb, hi_arb: arb) -> bool:
    if key not in claims or claims[key][0] != "interval":
        return False
    _, c_lo, c_hi = claims[key]
    ok = bool(c_lo <= lo_arb and hi_arb <= c_hi)
    if ok:
        verified_keys.add(key)
    return ok


def check_inertia_claim(claims: dict, verified_keys: set, key: str, n_neg: int, n_ambig: int) -> bool:
    if key not in claims or claims[key][0] != "inertia":
        return False
    _, exp_neg, exp_ambig = claims[key]
    ok = (n_neg == exp_neg) and (n_ambig == exp_ambig)
    if ok:
        verified_keys.add(key)
    return ok


def check_ldlt_entry(res: dict, claims: dict, verified_keys: set, key: str, exp_neg: int) -> bool:
    return (
        res["fe_up"] and res["finite"] and res["n_ambig"] == 0 and res["n_neg"] == exp_neg
        and check_inertia_claim(claims, verified_keys, key, res["n_neg"], res["n_ambig"])
    )


# =============================================================================
# Pure-NumPy Exact Integer Crouzeix-Raviart Assemblers (Zero SciPy)
# =============================================================================

def deduplicate_upper_int(n_dof: int, rows: np.ndarray, cols: np.ndarray,
                          va: np.ndarray, vm: np.ndarray):
    r = np.minimum(rows, cols).astype(np.int64)
    c = np.maximum(rows, cols).astype(np.int64)
    keys = r * np.int64(n_dof) + c
    order = np.argsort(keys)
    keys = keys[order]
    va = va[order]
    vm = vm[order]

    uniq_mask = np.empty(keys.size, dtype=bool)
    uniq_mask[0] = True
    uniq_mask[1:] = keys[1:] != keys[:-1]
    starts = np.flatnonzero(uniq_mask)
    uk = keys[starts]
    va_s = np.add.reduceat(va, starts)
    vm_s = np.add.reduceat(vm, starts)
    nz = (va_s != 0) | (vm_s != 0)
    uk = uk[nz]
    ur = (uk // np.int64(n_dof)).astype(np.int32)
    uc = (uk % np.int64(n_dof)).astype(np.int32)
    return ur, uc, va_s[nz].astype(np.int64), vm_s[nz].astype(np.int64)


def assemble_2d_cr_int(L: int, n: int, is_odd: bool):
    NL = L * n
    tris = []
    for i0 in range(-n, 0):
        for i1 in range(i0, NL):
            if i0 < i1:
                tris.append(((i0, i1), (i0 + 1, i1), (i0 + 1, i1 + 1)))
            tris.append(((i0, i1), (i0, i1 + 1), (i0 + 1, i1 + 1)))
    verts = np.array(tris, dtype=np.int32)
    n_tri = verts.shape[0]
    stride = NL + n + 1
    vid = (verts[:, :, 0] + n).astype(np.int64) * stride + (verts[:, :, 1] + n).astype(np.int64)
    eidx = [(1, 2), (0, 2), (0, 1)]
    evids = np.stack([vid[:, ei] for ei in eidx], axis=1)
    evids.sort(axis=2)
    ec = np.stack([verts[:, ei, :] for ei in eidx], axis=1)

    is_dir = (
        np.all(ec[:, :, :, 0] == -n, axis=2) |
        (np.all(ec[:, :, :, 0] == 0, axis=2) & np.all(ec[:, :, :, 1] >= 0, axis=2))
    )
    if is_odd:
        is_dir = is_dir | np.all(ec[:, :, :, 0] == ec[:, :, :, 1], axis=2)

    act = ~is_dir
    av = evids[act]
    keys = av[:, 0] * np.int64(stride * stride) + av[:, 1]
    _, inv = np.unique(keys, return_inverse=True)
    n_dof = int(inv.max()) + 1
    td = np.full((n_tri, 3), -1, dtype=np.int32)
    td[act] = inv.astype(np.int32)

    a_scale = np.int64(12 * n * n)
    rl, cl, val, vml = [], [], [], []
    for i in range(3):
        fi = td[:, i]
        mi = fi >= 0
        for j in range(i, 3):
            fj = td[:, j]
            mij = mi & (fj >= 0)
            if not np.any(mij):
                continue
            gij = int(G2_INT[i, j])
            mij_v = 1 if i == j else 0
            if gij == 0 and mij_v == 0:
                continue
            cnt = int(mij.sum())
            rl.append(fi[mij])
            cl.append(fj[mij])
            val.append(np.full(cnt, a_scale * gij, dtype=np.int64))
            vml.append(np.full(cnt, mij_v, dtype=np.int64))
    ur, uc, va, vm = deduplicate_upper_int(
        n_dof, np.concatenate(rl), np.concatenate(cl), np.concatenate(val), np.concatenate(vml)
    )
    return n_dof, ur, uc, va, vm


def assemble_3d_cr_int(NR: int, N_strip: int, n: int,
                       a_out_num: int, a_strip_num: int,
                       m_out_num: int, m_strip_num: int,
                       is_odd: bool):
    coords = np.arange(-n, NR, dtype=np.int32)
    I0, I1, I2 = np.meshgrid(coords, coords, coords, indexing="ij")
    mask = ((I0 < 0) | (I1 < 0) | (I2 < 0)) & (I0 <= I1)
    if not is_odd:
        mask = mask & (I1 <= I2)
    c0, c1, c2 = I0[mask], I1[mask], I2[mask]
    cube_strip = (
        ((c0 >= N_strip) & (c1 < 0) & (c2 < 0)) |
        ((c1 >= N_strip) & (c0 < 0) & (c2 < 0)) |
        ((c2 >= N_strip) & (c0 < 0) & (c1 < 0))
    )
    base = np.stack([c0, c1, c2], axis=1)
    verts_list, strip_list = [], []
    for p in PERMS3:
        r = np.array([1, 1, 1], dtype=np.int32)
        r[p[0]] += 2
        r[p[1]] += 1
        c4 = 4 * base + r
        if is_odd:
            sel = c4[:, 0] < c4[:, 1]
        else:
            sel = (c4[:, 0] < c4[:, 1]) & (c4[:, 1] < c4[:, 2])
        if not np.any(sel):
            continue
        bs = base[sel]
        e0 = np.zeros(3, dtype=np.int32); e0[p[0]] = 1
        e1 = np.zeros(3, dtype=np.int32); e1[p[1]] = 1
        e2 = np.zeros(3, dtype=np.int32); e2[p[2]] = 1
        v0 = bs; v1 = v0 + e0; v2 = v1 + e1; v3 = v2 + e2
        verts_list.append(np.stack([v0, v1, v2, v3], axis=1))
        strip_list.append(cube_strip[sel])

    verts = np.concatenate(verts_list, axis=0)
    is_strip = np.concatenate(strip_list, axis=0)
    n_tet = verts.shape[0]

    stride = NR + n + 1
    vid = (
        (verts[:, :, 0] + n).astype(np.int64) * (stride * stride)
        + (verts[:, :, 1] + n).astype(np.int64) * stride
        + (verts[:, :, 2] + n).astype(np.int64)
    )
    fidx = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    fvids = np.stack([vid[:, fi] for fi in fidx], axis=1)
    fvids.sort(axis=2)
    fc = np.stack([verts[:, fi, :] for fi in fidx], axis=1)

    is_outer = np.any(np.all(fc == -n, axis=2), axis=2)
    all_eq0 = np.all(fc == 0, axis=2)
    all_ge0 = np.all(fc >= 0, axis=2)
    is_inner = (
        (all_eq0[:, :, 0] & all_ge0[:, :, 1] & all_ge0[:, :, 2]) |
        (all_eq0[:, :, 1] & all_ge0[:, :, 0] & all_ge0[:, :, 2]) |
        (all_eq0[:, :, 2] & all_ge0[:, :, 0] & all_ge0[:, :, 1])
    )
    is_dir = is_outer | is_inner
    if is_odd:
        is_dir = is_dir | np.all(fc[:, :, :, 0] == fc[:, :, :, 1], axis=2)

    act = ~is_dir
    av = fvids[act]
    if (stride ** 3) < (1 << 21):
        keys = (av[:, 0] << 42) | (av[:, 1] << 21) | av[:, 2]
        _, inv = np.unique(keys, return_inverse=True)
    else:
        dt = np.dtype((np.void, av.dtype.itemsize * 3))
        _, inv = np.unique(np.ascontiguousarray(av).view(dt).ravel(), return_inverse=True)
    n_dof = int(inv.max()) + 1
    tf = np.full((n_tet, 4), -1, dtype=np.int32)
    tf[act] = inv.astype(np.int32)

    a_T = np.where(is_strip, np.int64(a_strip_num), np.int64(a_out_num)) * np.int64(180 * n * n)
    m_T = np.where(is_strip, np.int64(m_strip_num), np.int64(m_out_num))

    rl, cl, val, vml = [], [], [], []
    for i in range(4):
        fi = tf[:, i]
        mi = fi >= 0
        for j in range(i, 4):
            fj = tf[:, j]
            mij = mi & (fj >= 0)
            if not np.any(mij):
                continue
            rl.append(fi[mij])
            cl.append(fj[mij])
            val.append(a_T[mij] * np.int64(G3_INT[i, j]))
            vml.append(m_T[mij] * np.int64(M3_INT[i, j]))

    ur, uc, va, vm = deduplicate_upper_int(
        n_dof, np.concatenate(rl), np.concatenate(cl), np.concatenate(val), np.concatenate(vml)
    )
    return n_dof, ur, uc, va, vm


def assemble_2d_cross_cr_int(L: int, n: int, dir_x0: bool, dir_x1: bool):
    if L < 1 or n <= 0 or (n % 2) != 0:
        raise ValueError("2D Cross CR requires L >= 1 and positive even n")
    Nh = n // 2
    NL = L * n
    tris = []
    for i0 in range(0, NL):
        for i1 in range(0, NL):
            if i0 < Nh or i1 < Nh:
                tris.append(((i0, i1), (i0 + 1, i1), (i0 + 1, i1 + 1)))
                tris.append(((i0, i1), (i0, i1 + 1), (i0 + 1, i1 + 1)))
    verts = np.array(tris, dtype=np.int32)
    n_tri = verts.shape[0]
    stride = NL + 1
    vid = verts[:, :, 0].astype(np.int64) * stride + verts[:, :, 1].astype(np.int64)
    eidx = [(1, 2), (0, 2), (0, 1)]
    evids = np.stack([vid[:, ei] for ei in eidx], axis=1)
    evids.sort(axis=2)
    ec = np.stack([verts[:, ei, :] for ei in eidx], axis=1)

    is_dir = (
        (np.all(ec[:, :, :, 0] == Nh, axis=2) & np.all(ec[:, :, :, 1] >= Nh, axis=2)) |
        (np.all(ec[:, :, :, 1] == Nh, axis=2) & np.all(ec[:, :, :, 0] >= Nh, axis=2))
    )
    if dir_x0:
        is_dir = is_dir | np.all(ec[:, :, :, 0] == 0, axis=2)
    if dir_x1:
        is_dir = is_dir | np.all(ec[:, :, :, 1] == 0, axis=2)

    act = ~is_dir
    av = evids[act]
    keys = av[:, 0] * np.int64(stride * stride) + av[:, 1]
    _, inv = np.unique(keys, return_inverse=True)
    n_dof = int(inv.max()) + 1
    td = np.full((n_tri, 3), -1, dtype=np.int32)
    td[act] = inv.astype(np.int32)

    a_scale = np.int64(12 * n * n)
    rl, cl, val, vml = [], [], [], []
    for i in range(3):
        fi = td[:, i]
        mi = fi >= 0
        for j in range(i, 3):
            fj = td[:, j]
            mij = mi & (fj >= 0)
            if not np.any(mij):
                continue
            gij = int(G2_INT[i, j])
            mij_v = 1 if i == j else 0
            if gij == 0 and mij_v == 0:
                continue
            cnt = int(mij.sum())
            rl.append(fi[mij])
            cl.append(fj[mij])
            val.append(np.full(cnt, a_scale * gij, dtype=np.int64))
            vml.append(np.full(cnt, mij_v, dtype=np.int64))
    ur, uc, va, vm = deduplicate_upper_int(
        n_dof, np.concatenate(rl), np.concatenate(cl), np.concatenate(val), np.concatenate(vml)
    )
    return n_dof, ur, uc, va, vm


def assemble_3d_cross_cr_int(NR: int, N_strip: int, n: int,
                             a_out_num: int, a_strip_num: int,
                             m_out_num: int, m_strip_num: int,
                             dir_x0: bool, dir_x1: bool, dir_x2: bool):
    if n <= 0 or (n % 2) != 0:
        raise ValueError("3D Cross CR requires positive even n")
    Nh = n // 2
    if NR <= Nh or N_strip < Nh or N_strip >= NR:
        raise ValueError("3D Cross CR invalid NR/N_strip geometry")

    coords = np.arange(0, NR, dtype=np.int32)
    I0, I1, I2 = np.meshgrid(coords, coords, coords, indexing="ij")
    mask = (I0 < Nh) | (I1 < Nh) | (I2 < Nh)
    c0, c1, c2 = I0[mask], I1[mask], I2[mask]
    cube_strip = (
        ((c0 >= N_strip) & (c1 < Nh) & (c2 < Nh)) |
        ((c1 >= N_strip) & (c0 < Nh) & (c2 < Nh)) |
        ((c2 >= N_strip) & (c0 < Nh) & (c1 < Nh))
    )
    base = np.stack([c0, c1, c2], axis=1)
    verts_list, strip_list = [], []
    for p in PERMS3:
        e0 = np.zeros(3, dtype=np.int32); e0[p[0]] = 1
        e1 = np.zeros(3, dtype=np.int32); e1[p[1]] = 1
        e2 = np.zeros(3, dtype=np.int32); e2[p[2]] = 1
        v0 = base; v1 = v0 + e0; v2 = v1 + e1; v3 = v2 + e2
        verts_list.append(np.stack([v0, v1, v2, v3], axis=1))
        strip_list.append(cube_strip)

    verts = np.concatenate(verts_list, axis=0)
    is_strip = np.concatenate(strip_list, axis=0)
    n_tet = verts.shape[0]

    stride = NR + 1
    vid = (
        verts[:, :, 0].astype(np.int64) * (stride * stride)
        + verts[:, :, 1].astype(np.int64) * stride
        + verts[:, :, 2].astype(np.int64)
    )
    fidx = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    fvids = np.stack([vid[:, fi] for fi in fidx], axis=1)
    fvids.sort(axis=2)
    fc = np.stack([verts[:, fi, :] for fi in fidx], axis=1)

    all_eq_h = np.all(fc == Nh, axis=2)
    all_ge_h = np.all(fc >= Nh, axis=2)
    is_dir = (
        (all_eq_h[:, :, 0] & all_ge_h[:, :, 1] & all_ge_h[:, :, 2]) |
        (all_eq_h[:, :, 1] & all_ge_h[:, :, 0] & all_ge_h[:, :, 2]) |
        (all_eq_h[:, :, 2] & all_ge_h[:, :, 0] & all_ge_h[:, :, 1])
    )
    if dir_x0:
        is_dir = is_dir | np.all(fc[:, :, :, 0] == 0, axis=2)
    if dir_x1:
        is_dir = is_dir | np.all(fc[:, :, :, 1] == 0, axis=2)
    if dir_x2:
        is_dir = is_dir | np.all(fc[:, :, :, 2] == 0, axis=2)

    act = ~is_dir
    av = fvids[act]
    if (stride ** 3) < (1 << 21):
        keys = (av[:, 0] << 42) | (av[:, 1] << 21) | av[:, 2]
        _, inv = np.unique(keys, return_inverse=True)
    else:
        dt = np.dtype((np.void, av.dtype.itemsize * 3))
        _, inv = np.unique(np.ascontiguousarray(av).view(dt).ravel(), return_inverse=True)
    n_dof = int(inv.max()) + 1
    tf = np.full((n_tet, 4), -1, dtype=np.int32)
    tf[act] = inv.astype(np.int32)

    a_T = np.where(is_strip, np.int64(a_strip_num), np.int64(a_out_num)) * np.int64(180 * n * n)
    m_T = np.where(is_strip, np.int64(m_strip_num), np.int64(m_out_num))

    rl, cl, val, vml = [], [], [], []
    for i in range(4):
        fi = tf[:, i]
        mi = fi >= 0
        for j in range(i, 4):
            fj = tf[:, j]
            mij = mi & (fj >= 0)
            if not np.any(mij):
                continue
            rl.append(fi[mij])
            cl.append(fj[mij])
            val.append(a_T[mij] * np.int64(G3_INT[i, j]))
            vml.append(m_T[mij] * np.int64(M3_INT[i, j]))

    ur, uc, va, vm = deduplicate_upper_int(
        n_dof, np.concatenate(rl), np.concatenate(cl), np.concatenate(val), np.concatenate(vml)
    )
    return n_dof, ur, uc, va, vm


def assemble_3d_cross_nnn_s3_int(NR: int, N_strip: int, n: int,
                                 a_out_num: int, a_strip_num: int,
                                 m_out_num: int, m_strip_num: int,
                                 is_odd: bool):
    if n <= 0 or (n % 2) != 0:
        raise ValueError("3D Cross NNN S3 CR requires positive even n")
    Nh = n // 2
    if NR <= Nh or N_strip < Nh or N_strip >= NR:
        raise ValueError("3D Cross NNN S3 CR invalid NR/N_strip geometry")

    coords = np.arange(0, NR, dtype=np.int32)
    I0, I1, I2 = np.meshgrid(coords, coords, coords, indexing="ij")
    mask = ((I0 < Nh) | (I1 < Nh) | (I2 < Nh)) & (I0 <= I1)
    if not is_odd:
        mask = mask & (I1 <= I2)
    c0, c1, c2 = I0[mask], I1[mask], I2[mask]
    cube_strip = (
        ((c0 >= N_strip) & (c1 < Nh) & (c2 < Nh)) |
        ((c1 >= N_strip) & (c0 < Nh) & (c2 < Nh)) |
        ((c2 >= N_strip) & (c0 < Nh) & (c1 < Nh))
    )
    base = np.stack([c0, c1, c2], axis=1)
    verts_list, strip_list = [], []
    for p in PERMS3:
        r = np.array([1, 1, 1], dtype=np.int32)
        r[p[0]] += 2
        r[p[1]] += 1
        c4 = 4 * base + r
        if is_odd:
            sel = c4[:, 0] < c4[:, 1]
        else:
            sel = (c4[:, 0] < c4[:, 1]) & (c4[:, 1] < c4[:, 2])
        if not np.any(sel):
            continue
        bs = base[sel]
        e0 = np.zeros(3, dtype=np.int32); e0[p[0]] = 1
        e1 = np.zeros(3, dtype=np.int32); e1[p[1]] = 1
        e2 = np.zeros(3, dtype=np.int32); e2[p[2]] = 1
        v0 = bs; v1 = v0 + e0; v2 = v1 + e1; v3 = v2 + e2
        verts_list.append(np.stack([v0, v1, v2, v3], axis=1))
        strip_list.append(cube_strip[sel])

    verts = np.concatenate(verts_list, axis=0)
    is_strip = np.concatenate(strip_list, axis=0)
    n_tet = verts.shape[0]

    stride = NR + 1
    vid = (
        verts[:, :, 0].astype(np.int64) * (stride * stride)
        + verts[:, :, 1].astype(np.int64) * stride
        + verts[:, :, 2].astype(np.int64)
    )
    fidx = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]
    fvids = np.stack([vid[:, fi] for fi in fidx], axis=1)
    fvids.sort(axis=2)
    fc = np.stack([verts[:, fi, :] for fi in fidx], axis=1)

    all_eq_h = np.all(fc == Nh, axis=2)
    all_ge_h = np.all(fc >= Nh, axis=2)
    is_dir = (
        (all_eq_h[:, :, 0] & all_ge_h[:, :, 1] & all_ge_h[:, :, 2]) |
        (all_eq_h[:, :, 1] & all_ge_h[:, :, 0] & all_ge_h[:, :, 2]) |
        (all_eq_h[:, :, 2] & all_ge_h[:, :, 0] & all_ge_h[:, :, 1])
    )
    if is_odd:
        is_dir = is_dir | np.all(fc[:, :, :, 0] == fc[:, :, :, 1], axis=2)

    act = ~is_dir
    av = fvids[act]
    if (stride ** 3) < (1 << 21):
        keys = (av[:, 0] << 42) | (av[:, 1] << 21) | av[:, 2]
        _, inv = np.unique(keys, return_inverse=True)
    else:
        dt = np.dtype((np.void, av.dtype.itemsize * 3))
        _, inv = np.unique(np.ascontiguousarray(av).view(dt).ravel(), return_inverse=True)
    n_dof = int(inv.max()) + 1
    tf = np.full((n_tet, 4), -1, dtype=np.int32)
    tf[act] = inv.astype(np.int32)

    a_T = np.where(is_strip, np.int64(a_strip_num), np.int64(a_out_num)) * np.int64(180 * n * n)
    m_T = np.where(is_strip, np.int64(m_strip_num), np.int64(m_out_num))

    rl, cl, val, vml = [], [], [], []
    for i in range(4):
        fi = tf[:, i]
        mi = fi >= 0
        for j in range(i, 4):
            fj = tf[:, j]
            mij = mi & (fj >= 0)
            if not np.any(mij):
                continue
            rl.append(fi[mij])
            cl.append(fj[mij])
            val.append(a_T[mij] * np.int64(G3_INT[i, j]))
            vml.append(m_T[mij] * np.int64(M3_INT[i, j]))

    ur, uc, va, vm = deduplicate_upper_int(
        n_dof, np.concatenate(rl), np.concatenate(cl), np.concatenate(val), np.concatenate(vml)
    )
    return n_dof, ur, uc, va, vm


def run_ldl_b(exe_path: str, order_mode: str, n_dof: int,
              ur: np.ndarray, uc: np.ndarray, va: np.ndarray, vm: np.ndarray,
              shifts: list, ldl_log_lines: list):
    with tempfile.NamedTemporaryFile(suffix=".bin", delete=False) as tf:
        bin_path = tf.name
        tf.write(struct.pack("<Qqq", 0x4241524548434946, n_dof, int(ur.size)))
        ur.astype(np.int32).tofile(tf)
        uc.astype(np.int32).tofile(tf)
        va.astype(np.int64).tofile(tf)
        vm.astype(np.int64).tofile(tf)
    try:
        cmd = [exe_path, bin_path, order_mode]
        for p, q in shifts:
            cmd.extend([str(p), str(q)])
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            raise RuntimeError(f"ldl_b failed rc={proc.returncode}: {proc.stderr}\n{proc.stdout}")
        results = []
        for line in proc.stdout.strip().splitlines():
            ldl_log_lines.append(line)
            kv = {}
            for tok in line.split()[1:]:
                k, v = tok.split("=", 1)
                kv[k] = v
            results.append({
                "p": int(kv["p"]),
                "q": int(kv["q"]),
                "N": int(kv["N"]),
                "nnz_L": int(kv["nnz_L"]),
                "fe_up": kv["fe_up"] == "PASS",
                "finite": kv["finite"] == "PASS",
                "n_neg": int(kv["n_neg"]),
                "n_ambig": int(kv["n_ambig"]),
                "n_pos": int(kv["n_pos"]),
            })
        return results
    finally:
        if os.path.exists(bin_path):
            os.remove(bin_path)


# =============================================================================
# 169-bit flint.arb Goerisch-Temple Verifiers (2D P2+RT2 and 3D P3+RT3)
# =============================================================================

def fmpq_mat_to_arb(M: fmpq_mat) -> arb_mat:
    r, c = M.nrows(), M.ncols()
    return arb_mat(r, c, [arb(int(M[i, j].p)) / arb(int(M[i, j].q)) for i in range(r) for j in range(c)])


def quad_trace_arb(Mat_sym: arb_mat, X_m: arb_mat, w_list: list, dim: int, nb: int) -> arb:
    XW = arb_mat(dim, nb, [X_m[i, j] * w_list[j] for i in range(dim) for j in range(nb)])
    S_m = XW * X_m.transpose()
    tot = arb(0)
    for i in range(dim):
        for j in range(dim):
            tot += Mat_sym[i, j] * S_m[i, j]
    return tot


def build_ref_2d_arb():
    p2_nodes = [
        (fmpq(0), fmpq(0)), (fmpq(1), fmpq(0)), (fmpq(1), fmpq(1)),
        (fmpq(1, 2), fmpq(0)), (fmpq(1, 2), fmpq(1, 2)), (fmpq(1), fmpq(1, 2)),
    ]
    mons2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    V_p2 = fmpq_mat(6, 6, [(x0**a)*(x1**b) for (x0, x1) in p2_nodes for (a, b) in mons2])
    C_p2 = V_p2.inv()

    def im2(a, b):
        return fmpq(1, (b + 1) * (a + b + 2))

    G2_m = fmpq_mat(6, 6, [im2(a1+a2, b1+b2) for (a1, b1) in mons2 for (a2, b2) in mons2])
    G2_k0 = fmpq_mat(6, 6, [
        fmpq(a1*a2) * im2(a1+a2-2, b1+b2) if (a1 > 0 and a2 > 0) else fmpq(0)
        for (a1, b1) in mons2 for (a2, b2) in mons2
    ])
    G2_k1 = fmpq_mat(6, 6, [
        fmpq(b1*b2) * im2(a1+a2, b1+b2-2) if (b1 > 0 and b2 > 0) else fmpq(0)
        for (a1, b1) in mons2 for (a2, b2) in mons2
    ])
    M_p2 = C_p2.transpose() * G2_m * C_p2
    K_p2 = [C_p2.transpose() * G2_k0 * C_p2, C_p2.transpose() * G2_k1 * C_p2]

    rt_mons = [(m, None) for m in mons2] + [(None, m) for m in mons2] + [
        ((a+1, b), (a, b+1)) for (a, b) in [(2, 0), (1, 1), (0, 2)]
    ]

    def ev(m, x0, x1):
        return fmpq(0) if m is None else (x0**m[0])*(x1**m[1])

    edges = [
        (lambda t: (fmpq(1), t), (fmpq(1), fmpq(0))),
        (lambda t: (t, t),       (fmpq(-1), fmpq(1))),
        (lambda t: (t, fmpq(0)), (fmpq(0), fmpq(-1))),
    ]
    ts = [fmpq(0), fmpq(1, 2), fmpq(1)]
    D_entries = []
    for param, nvec in edges:
        for t in ts:
            x0, x1 = param(t)
            for j in range(15):
                D_entries.append(ev(rt_mons[j][0], x0, x1)*nvec[0] + ev(rt_mons[j][1], x0, x1)*nvec[1])
    for comp in range(2):
        for pm in [(0, 0), (1, 0), (0, 1)]:
            for j in range(15):
                m = rt_mons[j][comp]
                D_entries.append(fmpq(0) if m is None else im2(m[0]+pm[0], m[1]+pm[1]))
    D_rt = fmpq_mat(15, 15, D_entries)
    C_rt = D_rt.inv()

    mons3 = [(a, d-a) for d in range(4) for a in range(d, -1, -1)]
    m3_idx = {m: i for i, m in enumerate(mons3)}
    Gram3 = fmpq_mat(10, 10, [im2(a1+a2, b1+b2) for (a1, b1) in mons3 for (a2, b2) in mons3])
    G_rt = []
    for alpha in range(2):
        E_ent = [fmpq(0)] * (10 * 15)
        for j in range(15):
            m = rt_mons[j][alpha]
            if m is not None:
                E_ent[m3_idx[m] * 15 + j] = fmpq(1)
        E_b = fmpq_mat(10, 15, E_ent) * C_rt
        G_rt.append(E_b.transpose() * Gram3 * E_b)

    Div_ent = []
    for (x0, x1) in p2_nodes:
        for j in range(15):
            val = fmpq(0)
            m0, m1 = rt_mons[j]
            if m0 is not None and m0[0] > 0:
                val += fmpq(m0[0]) * (x0**(m0[0]-1)) * (x1**m0[1])
            if m1 is not None and m1[1] > 0:
                val += fmpq(m1[1]) * (x0**m1[0]) * (x1**(m1[1]-1))
            Div_ent.append(val)
    Div_fm = fmpq_mat(6, 15, Div_ent) * C_rt

    return (
        fmpq_mat_to_arb(M_p2),
        [fmpq_mat_to_arb(K_p2[0]), fmpq_mat_to_arb(K_p2[1])],
        [fmpq_mat_to_arb(G_rt[0]), fmpq_mat_to_arb(G_rt[1])],
        fmpq_mat_to_arb(Div_fm),
    )


def verify_2d_witness_arb(path: str, is_cross: bool, ref2d=None):
    expected_magic = 0x32443253534F5243 if is_cross else 0x324432444E45424C
    label = "2D Cross" if is_cross else "2D"
    with open(path, "rb") as f:
        magic, L_ub, denom, n_knots, idx_c, n_p2, n_fe, n_tri = struct.unpack("<Qqqqqqqq", f.read(64))
        if magic != expected_magic:
            raise ValueError(f"Invalid {label} witness magic")
        knots_num = np.fromfile(f, dtype=np.int64, count=n_knots)
        u_wit = np.fromfile(f, dtype=np.float64, count=n_p2)
        qe_wit = np.fromfile(f, dtype=np.float64, count=n_fe * 3).reshape(n_fe, 3)
        qi_wit = np.fromfile(f, dtype=np.float64, count=n_tri * 6).reshape(n_tri, 6)
        if f.read(1):
            raise ValueError(f"Trailing bytes in {label} witness file")

    if denom <= 0 or idx_c <= 0 or idx_c >= n_knots - 1 or L_ub <= 0:
        raise ValueError(f"Invalid {label} knot parameters")
    if is_cross:
        if (denom % 2) != 0 or not (knots_num[0] == 0 and knots_num[idx_c] == denom // 2 and knots_num[-1] == L_ub * denom):
            raise ValueError("Invalid 2D Cross knot endpoints")
    else:
        if not (knots_num[0] == -denom and knots_num[idx_c] == 0 and knots_num[-1] == L_ub * denom):
            raise ValueError("Invalid 2D knot endpoints")
    if not np.all(np.diff(knots_num) > 0):
        raise ValueError(f"Non-increasing {label} knots")
    if not (np.all(np.isfinite(u_wit)) and np.all(np.isfinite(qe_wit)) and np.all(np.isfinite(qi_wit))):
        raise ValueError(f"Non-finite {label} witness values")

    M = n_knots - 1
    tri_list = []
    for i0 in range(0, idx_c):
        for i1 in range(i0, M):
            if i0 < i1:
                tri_list.append(((i0, i1), (i0 + 1, i1), (i0 + 1, i1 + 1), 0))
            tri_list.append(((i0, i1), (i0, i1 + 1), (i0 + 1, i1 + 1), 1))
    if len(tri_list) != n_tri:
        raise ValueError(f"{label} triangle count mismatch")

    p2_map = {}
    tri_p2 = np.full((n_tri, 6), -1, dtype=np.int32)
    edge_map = {}
    edge_type = []
    edge_touch = []
    edge_sign_sum = []
    tri_edges = np.empty((n_tri, 3), dtype=np.int32)
    tri_signs = np.empty((n_tri, 3), dtype=np.int8)

    for t, (v0, v1, v2, perm) in enumerate(tri_list):
        pts2 = [
            (2*v0[0], 2*v0[1]), (2*v1[0], 2*v1[1]), (2*v2[0], 2*v2[1]),
            (v0[0]+v1[0], v0[1]+v1[1]), (v0[0]+v2[0], v0[1]+v2[1]), (v1[0]+v2[0], v1[1]+v2[1]),
        ]
        for loc, (a, b) in enumerate(pts2):
            if is_cross:
                is_dir = (a == 2 * idx_c) or (b == 2 * M)
            else:
                is_dir = (a == 0) or (a == 2 * idx_c and b >= 2 * idx_c) or (b == 2 * M)
            if not is_dir:
                did = p2_map.get((a, b))
                if did is None:
                    did = len(p2_map)
                    p2_map[(a, b)] = did
                tri_p2[t, loc] = did
        vs = (v0, v1, v2)
        for f_idx, (ia, ib, io) in enumerate(((1, 2, 0), (0, 2, 1), (0, 1, 2))):
            va, vb, vo = vs[ia], vs[ib], vs[io]
            if not (va < vb):
                raise ValueError(f"{label} edge orientation violation")
            eid = edge_map.get((va, vb))
            if eid is None:
                eid = len(edge_type)
                edge_map[(va, vb)] = eid
                if is_cross:
                    is_pd = (va[0] == idx_c and vb[0] == idx_c)
                    is_nm = (
                        (va[0] == 0 and vb[0] == 0)
                        or (va[0] == va[1] and vb[0] == vb[1])
                        or (va[1] == M and vb[1] == M)
                    )
                else:
                    is_pd = (va[0] == 0 and vb[0] == 0) or (va[0] == idx_c and vb[0] == idx_c and va[1] >= idx_c and vb[1] >= idx_c)
                    is_nm = (va[0] == va[1] and vb[0] == vb[1]) or (va[1] == M and vb[1] == M)
                edge_type.append(2 if is_pd else (1 if is_nm else 0))
                edge_touch.append(0)
                edge_sign_sum.append(0)
            dot = (vo[0] - va[0]) * (vb[1] - va[1]) - (vo[1] - va[1]) * (vb[0] - va[0])
            if dot == 0:
                raise ValueError(f"Degenerate {label} triangle")
            sgn = 1 if dot < 0 else -1
            tri_edges[t, f_idx] = eid
            tri_signs[t, f_idx] = sgn
            edge_touch[eid] += 1
            edge_sign_sum[eid] += sgn

    if len(p2_map) != n_p2:
        raise ValueError(f"{label} P2 DOF count mismatch")
    fei = np.full(len(edge_type), -1, dtype=np.int32)
    fe_cnt = 0
    for eid, et in enumerate(edge_type):
        if et == 0:
            if edge_touch[eid] != 2 or edge_sign_sum[eid] != 0:
                raise ValueError(f"{label} interior edge continuity check failed")
        else:
            if edge_touch[eid] != 1:
                raise ValueError(f"{label} boundary edge touch count failed")
        if et != 1:
            fei[eid] = fe_cnt
            fe_cnt += 1
    if fe_cnt != n_fe:
        raise ValueError(f"{label} flux edge count mismatch")

    M_p2_a, K_p2_a, G_rt_a, Div_a = ref2d if ref2d is not None else build_ref_2d_arb()
    U_np = np.zeros((6, n_tri), dtype=np.float64)
    for i in range(6):
        fi = tri_p2[:, i]; m = fi >= 0
        U_np[i, m] = u_wit[fi[m]]
    Q_np = np.zeros((15, n_tri), dtype=np.float64)
    for f_idx in range(3):
        idx_f = fei[tri_edges[:, f_idx]]
        m = idx_f >= 0
        sgn_f = tri_signs[m, f_idx].astype(np.float64)[:, None]
        Q_np[3*f_idx : 3*f_idx+3, m] = (sgn_f * qe_wit[idx_f[m]]).T
    Q_np[9:15, :] = qi_wit.T

    denom_a = arb(int(denom))
    hs_a = [arb(int(knots_num[i+1] - knots_num[i])) / denom_a for i in range(M)]
    norm_u_sq = arb(0); norm_du_sq = arb(0); norm_q_sq = arb(0); norm_r_sq = arb(0)
    BLK = 4096
    for t0 in range(0, n_tri, BLK):
        t1 = min(n_tri, t0 + BLK)
        nb = t1 - t0
        Ub = arb_mat(6, nb, U_np[:, t0:t1].ravel().tolist())
        Qb = arb_mat(15, nb, Q_np[:, t0:t1].ravel().tolist())
        DQb = Div_a * Qb
        det_b, inv_det_b, r0_b, r1_b = [], [], [], []
        for t in range(t0, t1):
            v0, _, _, perm = tri_list[t]
            ha = hs_a[v0[0]] if perm == 0 else hs_a[v0[1]]
            hb = hs_a[v0[1]] if perm == 0 else hs_a[v0[0]]
            det = ha * hb
            det_b.append(det)
            inv_det_b.append(arb(1) / det)
            r0_b.append(hb / ha)
            r1_b.append(ha / hb)
        Rb = arb_mat(6, nb, [Ub[i, j] + DQb[i, j] * inv_det_b[j] for i in range(6) for j in range(nb)])
        norm_u_sq += quad_trace_arb(M_p2_a, Ub, det_b, 6, nb)
        norm_du_sq += quad_trace_arb(K_p2_a[0], Ub, r0_b, 6, nb) + quad_trace_arb(K_p2_a[1], Ub, r1_b, 6, nb)
        norm_q_sq += quad_trace_arb(G_rt_a[0], Qb, r1_b, 15, nb) + quad_trace_arb(G_rt_a[1], Qb, r0_b, 15, nb)
        norm_r_sq += quad_trace_arb(M_p2_a, Rb, det_b, 6, nb)

    pi = arb.pi()
    rho = pi ** 2
    lam_tilde = norm_du_sq / norm_u_sq
    norm_u = norm_u_sq.sqrt()
    norm_q = norm_q_sq.sqrt()
    norm_r = norm_r_sq.sqrt()
    r_rel = norm_r / norm_u
    if not (r_rel <= arb("1e-10")):
        raise ValueError(f"{label} residual ||r||/||u|| exceeds 1e-10")
    if is_cross:
        c_fried = arb(2) * arb(2).sqrt() / pi
    else:
        c_fried = arb(2 * (int(L_ub) + 1)) / pi
    eta_eff = (norm_q + c_fried * norm_r) / norm_u
    num_gt = rho - lam_tilde
    den_gt = rho * (eta_eff ** 2) - 1
    if not (num_gt > 0 and den_gt > 0):
        raise ValueError(f"{label} Goerisch-Temple hypothesis violated")
    lam_lo = num_gt / den_gt
    return lam_lo, lam_tilde, r_rel, n_tri, n_p2


def build_ref_3d_arb():
    vs = [
        (fmpq(0), fmpq(0), fmpq(0)), (fmpq(1), fmpq(0), fmpq(0)),
        (fmpq(1), fmpq(1), fmpq(0)), (fmpq(1), fmpq(1), fmpq(1)),
    ]
    p3_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    p3_faces = [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]
    p3_nodes = list(vs)
    for (a, b) in p3_edges:
        p3_nodes.append(tuple((2*vs[a][k] + vs[b][k]) / 3 for k in range(3)))
        p3_nodes.append(tuple((vs[a][k] + 2*vs[b][k]) / 3 for k in range(3)))
    for (a, b, c) in p3_faces:
        p3_nodes.append(tuple((vs[a][k] + vs[b][k] + vs[c][k]) / 3 for k in range(3)))

    mons3 = [
        (a, b, d-a-b) for d in range(4) for a in range(d, -1, -1) for b in range(d-a, -1, -1)
    ]
    V_p3 = fmpq_mat(20, 20, [
        (x0**a)*(x1**b)*(x2**c) for (x0, x1, x2) in p3_nodes for (a, b, c) in mons3
    ])
    C_p3 = V_p3.inv()

    def im3(a, b, c):
        return fmpq(1, (c + 1) * (b + c + 2) * (a + b + c + 3))

    G3_m = fmpq_mat(20, 20, [
        im3(a1+a2, b1+b2, c1+c2) for (a1, b1, c1) in mons3 for (a2, b2, c2) in mons3
    ])
    M_p3 = C_p3.transpose() * G3_m * C_p3
    K_p3 = []
    for alpha in range(3):
        ent = []
        for m1 in mons3:
            for m2 in mons3:
                if m1[alpha] > 0 and m2[alpha] > 0:
                    e = [m1[0]+m2[0], m1[1]+m2[1], m1[2]+m2[2]]
                    e[alpha] -= 2
                    ent.append(fmpq(m1[alpha] * m2[alpha]) * im3(e[0], e[1], e[2]))
                else:
                    ent.append(fmpq(0))
        K_p3.append(C_p3.transpose() * fmpq_mat(20, 20, ent) * C_p3)

    rt_mons = (
        [(m, None, None) for m in mons3]
        + [(None, m, None) for m in mons3]
        + [(None, None, m) for m in mons3]
        + [((a+1, b, c), (a, b+1, c), (a, b, c+1)) for (a, b, c) in mons3 if a+b+c == 3]
    )

    def ev3(m, pt):
        return fmpq(0) if m is None else (pt[0]**m[0])*(pt[1]**m[1])*(pt[2]**m[2])

    nvecs = [
        (fmpq(1), fmpq(0), fmpq(0)), (fmpq(-1), fmpq(1), fmpq(0)),
        (fmpq(0), fmpq(-1), fmpq(1)), (fmpq(0), fmpq(0), fmpq(-1)),
    ]
    D_ent = []
    for (ia, ib, ic), nv in zip(p3_faces, nvecs):
        va, vb, vc = vs[ia], vs[ib], vs[ic]
        fnodes = [
            va, vb, vc,
            tuple((2*va[k]+vb[k])/3 for k in range(3)),
            tuple((va[k]+2*vb[k])/3 for k in range(3)),
            tuple((2*va[k]+vc[k])/3 for k in range(3)),
            tuple((va[k]+2*vc[k])/3 for k in range(3)),
            tuple((2*vb[k]+vc[k])/3 for k in range(3)),
            tuple((vb[k]+2*vc[k])/3 for k in range(3)),
            tuple((va[k]+vb[k]+vc[k])/3 for k in range(3)),
        ]
        for pt in fnodes:
            for j in range(70):
                D_ent.append(sum(ev3(rt_mons[j][k], pt)*nv[k] for k in range(3)))
    p2_mons = [m for m in mons3 if sum(m) <= 2]
    for comp in range(3):
        for pm in p2_mons:
            for j in range(70):
                m = rt_mons[j][comp]
                D_ent.append(fmpq(0) if m is None else im3(m[0]+pm[0], m[1]+pm[1], m[2]+pm[2]))
    C_rt = fmpq_mat(70, 70, D_ent).inv()

    mons4 = [
        (a, b, d-a-b) for d in range(5) for a in range(d, -1, -1) for b in range(d-a, -1, -1)
    ]
    m4_idx = {m: i for i, m in enumerate(mons4)}
    Gram4 = fmpq_mat(35, 35, [
        im3(a1+a2, b1+b2, c1+c2) for (a1, b1, c1) in mons4 for (a2, b2, c2) in mons4
    ])
    G_rt = []
    for alpha in range(3):
        E_ent = [fmpq(0)] * (35 * 70)
        for j in range(70):
            m = rt_mons[j][alpha]
            if m is not None:
                E_ent[m4_idx[m] * 70 + j] = fmpq(1)
        E_b = fmpq_mat(35, 70, E_ent) * C_rt
        G_rt.append(E_b.transpose() * Gram4 * E_b)

    Div_ent = []
    for pt in p3_nodes:
        for j in range(70):
            val = fmpq(0)
            for c in range(3):
                m = rt_mons[j][c]
                if m is not None and m[c] > 0:
                    e = list(m); mult = e[c]; e[c] -= 1
                    val += fmpq(mult) * (pt[0]**e[0]) * (pt[1]**e[1]) * (pt[2]**e[2])
            Div_ent.append(val)
    Div_fm = fmpq_mat(20, 70, Div_ent) * C_rt

    return (
        fmpq_mat_to_arb(M_p3),
        [fmpq_mat_to_arb(K_p3[a]) for a in range(3)],
        [fmpq_mat_to_arb(G_rt[a]) for a in range(3)],
        fmpq_mat_to_arb(Div_fm),
    )


def verify_3d_witness_arb(path: str, lam_star_lo: arb, is_cross: bool, ref3d=None):
    expected_magic = 0x33503353534F5243 if is_cross else 0x33504433424D4854
    label = "3D Cross" if is_cross else "3D"
    with open(path, "rb") as f:
        magic, R_ub, denom, n_knots, idx_c, n_p3, n_ff, n_tet = struct.unpack("<Qqqqqqqq", f.read(64))
        if magic != expected_magic:
            raise ValueError(f"Invalid {label} witness magic")
        knots_num = np.fromfile(f, dtype=np.int64, count=n_knots)
        u_wit = np.fromfile(f, dtype=np.float64, count=n_p3)
        qf_wit = np.fromfile(f, dtype=np.float64, count=n_ff * 10).reshape(n_ff, 10)
        qi_wit = np.fromfile(f, dtype=np.float64, count=n_tet * 30).reshape(n_tet, 30)
        if f.read(1):
            raise ValueError(f"Trailing bytes in {label} witness file")

    if denom <= 0 or idx_c <= 0 or idx_c >= n_knots - 1 or R_ub <= 0:
        raise ValueError(f"Invalid {label} knot parameters")
    if is_cross:
        if (denom % 2) != 0 or not (knots_num[0] == 0 and knots_num[idx_c] == denom // 2 and knots_num[-1] == R_ub * denom):
            raise ValueError("Invalid 3D Cross knot endpoints")
    else:
        if not (knots_num[0] == -denom and knots_num[idx_c] == 0 and knots_num[-1] == R_ub * denom):
            raise ValueError("Invalid 3D knot endpoints")
    if not np.all(np.diff(knots_num) > 0):
        raise ValueError(f"Non-increasing {label} knots")
    if not (np.all(np.isfinite(u_wit)) and np.all(np.isfinite(qf_wit)) and np.all(np.isfinite(qi_wit))):
        raise ValueError(f"Non-finite {label} witness values")

    M = n_knots - 1
    tet_v = []
    tet_perm = []
    for i0 in range(0, idx_c):
        for i1 in range(i0, M):
            for i2 in range(i1, M):
                for pid, p in enumerate(PERMS3):
                    c = [4*i0 + 1, 4*i1 + 1, 4*i2 + 1]
                    c[p[0]] += 2; c[p[1]] += 1
                    if not (c[0] < c[1] < c[2]):
                        continue
                    v0 = (i0, i1, i2)
                    v1 = list(v0); v1[p[0]] += 1; v1 = tuple(v1)
                    v2 = list(v1); v2[p[1]] += 1; v2 = tuple(v2)
                    v3 = list(v2); v3[p[2]] += 1; v3 = tuple(v3)
                    tet_v.append((v0, v1, v2, v3))
                    tet_perm.append(pid)
    if len(tet_v) != n_tet:
        raise ValueError(f"{label} tetrahedron count mismatch")

    p3_edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    fdefs = ((1, 2, 3, 0), (0, 2, 3, 1), (0, 1, 3, 2), (0, 1, 2, 3))
    s3 = 3 * M + 1
    s1 = M + 1

    def vid1(v):
        return (v[0] * s1 + v[1]) * s1 + v[2]

    p3_map = {}
    tet_p3 = np.full((n_tet, 20), -1, dtype=np.int32)
    face_map = {}
    face_type = []
    face_touch = []
    face_sign_sum = []
    tet_faces = np.empty((n_tet, 4), dtype=np.int32)
    tet_signs = np.empty((n_tet, 4), dtype=np.int8)

    for t, (v0, v1, v2, v3) in enumerate(tet_v):
        vs = (v0, v1, v2, v3)
        pts3 = [(3*v[0], 3*v[1], 3*v[2]) for v in vs]
        for (a, b) in p3_edges:
            pts3.append((2*vs[a][0]+vs[b][0], 2*vs[a][1]+vs[b][1], 2*vs[a][2]+vs[b][2]))
            pts3.append((vs[a][0]+2*vs[b][0], vs[a][1]+2*vs[b][1], vs[a][2]+2*vs[b][2]))
        for (a, b, c, _) in fdefs:
            pts3.append((vs[a][0]+vs[b][0]+vs[c][0], vs[a][1]+vs[b][1]+vs[c][1], vs[a][2]+vs[b][2]+vs[c][2]))
        for loc, (a, b, c) in enumerate(pts3):
            if is_cross:
                is_dir = (a == 3 * idx_c) or (c == 3 * M)
            else:
                is_dir = (
                    a == 0 or b == 0 or c == 0
                    or a == 3*M or b == 3*M or c == 3*M
                    or (a == 3*idx_c and b >= 3*idx_c and c >= 3*idx_c)
                    or (b == 3*idx_c and a >= 3*idx_c and c >= 3*idx_c)
                    or (c == 3*idx_c and a >= 3*idx_c and b >= 3*idx_c)
                )
            if not is_dir:
                key = (a * s3 + b) * s3 + c
                did = p3_map.get(key)
                if did is None:
                    did = len(p3_map)
                    p3_map[key] = did
                tet_p3[t, loc] = did
        for f_idx, (ia, ib, ic, io) in enumerate(fdefs):
            va, vb, vc, vo = vs[ia], vs[ib], vs[ic], vs[io]
            ida, idb, idc = vid1(va), vid1(vb), vid1(vc)
            if not (ida < idb < idc):
                raise ValueError(f"{label} face vertex ordering violation")
            key = (ida, idb, idc)
            fid = face_map.get(key)
            if fid is None:
                fid = len(face_type)
                face_map[key] = fid
                if is_cross:
                    is_pd = (va[0] == idx_c and vb[0] == idx_c and vc[0] == idx_c)
                    is_nm = (
                        (va[0] == 0 and vb[0] == 0 and vc[0] == 0)
                        or (va[0] == va[1] and vb[0] == vb[1] and vc[0] == vc[1])
                        or (va[1] == va[2] and vb[1] == vb[2] and vc[1] == vc[2])
                        or (va[2] == M and vb[2] == M and vc[2] == M)
                    )
                else:
                    is_pd = (
                        (va[0] == 0 and vb[0] == 0 and vc[0] == 0)
                        or (va[1] == 0 and vb[1] == 0 and vc[1] == 0)
                        or (va[2] == 0 and vb[2] == 0 and vc[2] == 0)
                        or (va[0] == idx_c and vb[0] == idx_c and vc[0] == idx_c and va[1] >= idx_c and vb[1] >= idx_c and vc[1] >= idx_c and va[2] >= idx_c and vb[2] >= idx_c and vc[2] >= idx_c)
                        or (va[1] == idx_c and vb[1] == idx_c and vc[1] == idx_c and va[0] >= idx_c and vb[0] >= idx_c and vc[0] >= idx_c and va[2] >= idx_c and vb[2] >= idx_c and vc[2] >= idx_c)
                        or (va[2] == idx_c and vb[2] == idx_c and vc[2] == idx_c and va[0] >= idx_c and vb[0] >= idx_c and vc[0] >= idx_c and va[1] >= idx_c and vb[1] >= idx_c and vc[1] >= idx_c)
                    )
                    is_nm = (
                        (va[0] == va[1] and vb[0] == vb[1] and vc[0] == vc[1])
                        or (va[1] == va[2] and vb[1] == vb[2] and vc[1] == vc[2])
                        or (va[0] == M and vb[0] == M and vc[0] == M)
                        or (va[1] == M and vb[1] == M and vc[1] == M)
                        or (va[2] == M and vb[2] == M and vc[2] == M)
                    )
                face_type.append(2 if is_pd else (1 if is_nm else 0))
                face_touch.append(0)
                face_sign_sum.append(0)
            ux, uy, uz = vb[0]-va[0], vb[1]-va[1], vb[2]-va[2]
            wx, wy, wz = vc[0]-va[0], vc[1]-va[1], vc[2]-va[2]
            nx, ny, nz = uy*wz - uz*wy, uz*wx - ux*wz, ux*wy - uy*wx
            dot = (vo[0]-va[0])*nx + (vo[1]-va[1])*ny + (vo[2]-va[2])*nz
            if dot == 0:
                raise ValueError(f"Degenerate {label} tetrahedron")
            sgn = 1 if dot < 0 else -1
            tet_faces[t, f_idx] = fid
            tet_signs[t, f_idx] = sgn
            face_touch[fid] += 1
            face_sign_sum[fid] += sgn

    if len(p3_map) != n_p3:
        raise ValueError(f"{label} P3 DOF count mismatch")
    ffi = np.full(len(face_type), -1, dtype=np.int32)
    ff_cnt = 0
    for fid, ft in enumerate(face_type):
        if ft == 0:
            if face_touch[fid] != 2 or face_sign_sum[fid] != 0:
                raise ValueError(f"{label} interior face continuity check failed")
        else:
            if face_touch[fid] != 1:
                raise ValueError(f"{label} boundary face touch count failed")
        if ft != 1:
            ffi[fid] = ff_cnt
            ff_cnt += 1
    if ff_cnt != n_ff:
        raise ValueError(f"{label} flux face count mismatch")

    M_p3_a, K_p3_a, G_rt_a, Div_a = ref3d if ref3d is not None else build_ref_3d_arb()
    U_np = np.zeros((20, n_tet), dtype=np.float64)
    for i in range(20):
        fi = tet_p3[:, i]; m = fi >= 0
        U_np[i, m] = u_wit[fi[m]]
    Q_np = np.zeros((70, n_tet), dtype=np.float64)
    for f_idx in range(4):
        idx_f = ffi[tet_faces[:, f_idx]]
        m = idx_f >= 0
        sgn_f = tet_signs[m, f_idx].astype(np.float64)[:, None]
        Q_np[10*f_idx : 10*f_idx+10, m] = (sgn_f * qf_wit[idx_f[m]]).T
    Q_np[40:70, :] = qi_wit.T

    denom_a = arb(int(denom))
    hs_a = [arb(int(knots_num[i+1] - knots_num[i])) / denom_a for i in range(M)]
    norm_u_sq = arb(0); norm_du_sq = arb(0); norm_q_sq = arb(0); norm_r_sq = arb(0)
    BLK = 2048
    for t0 in range(0, n_tet, BLK):
        t1 = min(n_tet, t0 + BLK)
        nb = t1 - t0
        Ub = arb_mat(20, nb, U_np[:, t0:t1].ravel().tolist())
        Qb = arb_mat(70, nb, Q_np[:, t0:t1].ravel().tolist())
        DQb = Div_a * Qb
        det_b, inv_det_b = [], []
        w_du = [[], [], []]
        w_q = [[], [], []]
        for t in range(t0, t1):
            v0 = tet_v[t][0]; p = PERMS3[tet_perm[t]]
            hraw = (hs_a[v0[0]], hs_a[v0[1]], hs_a[v0[2]])
            ha, hb, hc = hraw[p[0]], hraw[p[1]], hraw[p[2]]
            det = ha * hb * hc
            det_b.append(det)
            inv_det_b.append(arb(1) / det)
            w_du[0].append(hb * hc / ha)
            w_du[1].append(ha * hc / hb)
            w_du[2].append(ha * hb / hc)
            w_q[0].append(ha / (hb * hc))
            w_q[1].append(hb / (ha * hc))
            w_q[2].append(hc / (ha * hb))
        Rb = arb_mat(20, nb, [Ub[i, j] + DQb[i, j] * inv_det_b[j] for i in range(20) for j in range(nb)])
        norm_u_sq += quad_trace_arb(M_p3_a, Ub, det_b, 20, nb)
        for a in range(3):
            norm_du_sq += quad_trace_arb(K_p3_a[a], Ub, w_du[a], 20, nb)
            norm_q_sq += quad_trace_arb(G_rt_a[a], Qb, w_q[a], 70, nb)
        norm_r_sq += quad_trace_arb(M_p3_a, Rb, det_b, 20, nb)

    rho = lam_star_lo
    lam_tilde = norm_du_sq / norm_u_sq
    norm_u = norm_u_sq.sqrt()
    norm_q = norm_q_sq.sqrt()
    norm_r = norm_r_sq.sqrt()
    r_rel = norm_r / norm_u
    if not (r_rel <= arb("1e-10")):
        raise ValueError(f"{label} residual ||r||/||u|| exceeds 1e-10")
    if is_cross:
        c_fried = arb(3) * arb(3).sqrt() / arb.pi()
    else:
        c_fried = arb(2 * (int(R_ub) + 1)) / arb.pi()
    eta_eff = (norm_q + c_fried * norm_r) / norm_u
    num_gt = rho - lam_tilde
    den_gt = rho * (eta_eff ** 2) - 1
    if not (num_gt > 0 and den_gt > 0):
        raise ValueError(f"{label} Goerisch-Temple hypothesis violated")
    lam_lo = num_gt / den_gt
    return lam_lo, lam_tilde, r_rel, n_tet, n_p3


# =============================================================================
# 169-bit flint.arb 3D Analytic Tail / Strip / Projection Chain (Layer & Cross)
# =============================================================================

def certify_3d_analytic_arb(lam_star_hi: arb, m_out_num: int,
                            R_num: int, R_den: int,
                            d_num: int, d_den: int, n_grid: int,
                            a1_num: int, a2_num: int,
                            theta_num: int, mu_num: int,
                            p_cert: int, q_cert: int,
                            is_cross: bool = False):
    D = 10_000_000
    lam_hi = arb(m_out_num) / arb(D)
    if not (lam_hi >= lam_star_hi):
        raise ValueError(f"Pinned m_out_num={m_out_num} does not upper-bound self-certified lam_star_hi")
    a_out_num = D
    a_strip_num = D - theta_num
    m_strip_num = m_out_num + mu_num

    pi = arb.pi()
    pi2 = pi ** 2
    R_a = arb(R_num) / arb(R_den)
    d_a = arb(d_num) / arb(d_den)
    n_a = arb(n_grid)
    theta = arb(theta_num) / arb(D)
    mu = arb(mu_num) / arb(D)

    gamma = (pi2 - lam_hi).sqrt()
    arm_len = (R_a - arb(1) / 2) if is_cross else R_a
    C_core = lam_hi if is_cross else (lam_hi - pi2 / 2)
    e0 = (-2 * gamma * arm_len).exp()
    c_R = 2 * C_core * e0
    d_R = c_R * e0 / (1 + e0)

    a1_c = arb(a1_num) / arb(D)
    a2_c = arb(a2_num) / arb(D)
    c1 = 2 * gamma * a1_c - c_R
    c2 = 4 * gamma * a2_c + d_R - (a1_c + a2_c) ** 2
    if not (c1 > 0 and c2 > 0):
        raise ValueError(f"3D tail Riccati cert failed for R={R_num}/{R_den}")
    alpha_c = a1_c + a2_c

    beta = (mu / theta).sqrt()
    strip_lhs = (theta * mu).sqrt() * (beta * d_a).tanh()
    strip_margin = strip_lhs - alpha_c
    if not (strip_margin > 0):
        raise ValueError(f"3D strip Riccati cert failed for R={R_num}/{R_den}")

    kappa_sq = 3 / pi2 + arb(1) / 72
    max_ratio = (lam_hi + mu) / (1 - theta)
    eps = kappa_sq / (n_a ** 2) * max_ratio
    inv_s = arb(p_cert) / arb(q_cert)
    slack = 1 - (inv_s + eps)
    if not (slack > 0):
        raise ValueError(f"3D CR projection gate failed for R={R_num}/{R_den}")

    return {
        "a_out_num": a_out_num,
        "a_strip_num": a_strip_num,
        "m_out_num": m_out_num,
        "m_strip_num": m_strip_num,
        "a1_num": a1_num,
        "a2_num": a2_num,
        "alpha_c": alpha_c,
        "strip_margin": strip_margin,
        "eps": eps,
        "slack": slack,
    }


def verify_one_trace_row_arb(is_cross_neumann: bool,
                             g_num: int, g_den: int,
                             a_num: int, a_den: int,
                             B_int: int,
                             b_nums, b_den: int,
                             external_mu_hi=None):
    pi = arb.pi()
    pi2 = pi ** 2
    sqrt2 = arb(2).sqrt()
    g = arb(g_num) / arb(g_den)
    a = arb(a_num) / arb(a_den)
    B = arb(B_int)
    p1 = (pi / 2) if is_cross_neumann else pi
    L = p1 ** 2 - g ** 2
    if not (L > 0):
        raise ValueError("One-trace L <= 0")

    if external_mu_hi is not None:
        if not (L > external_mu_hi):
            raise ValueError("One-trace external mu_hi >= L")
        P_val = external_mu_hi - L
    else:
        M = len(b_nums)
        bv = [arb(bn) / arb(b_den) for bn in b_nums]
        pv = [((arb(2 * (idx + 1) - 1) / 2) * pi if is_cross_neumann else arb(idx + 1) * pi) for idx in range(M)]
        gv = [(p ** 2 - L).sqrt() for p in pv]
        diag = arb(0)
        for idx in range(M):
            gi = gv[idx]
            hprime = (gi * gi.tanh()) if is_cross_neumann else (gi / gi.tanh())
            diag += (bv[idx] ** 2) * (gi + hprime)
        dbl = arb(0)
        for i in range(M):
            si = 1 if ((i + 1) % 2 == 0) else -1
            for j in range(M):
                sj = 1 if ((j + 1) % 2 == 0) else -1
                num = arb(2 * si * sj) * bv[i] * bv[j] * pv[i] * pv[j]
                den = pv[i] ** 2 + pv[j] ** 2 - L
                dbl += num / den
        P_val = diag - dbl
        if not (P_val < 0):
            raise ValueError("One-trace planar trial P >= 0")

    nu = arb(0) if is_cross_neumann else (pi2 / 2)
    nu_prime = pi2 if is_cross_neumann else (arb(5) * pi2 / 2)
    C = L - nu
    delta = nu_prime - L
    m_mass = arb(1) / arb(20)
    k = (C + m_mass).sqrt()
    ka = k * a
    if not (C > 0 and k < p1 and ka < pi / 2):
        raise ValueError("One-trace cube/near domain condition failed")

    D0 = (-k * k.tan()) if is_cross_neumann else (k / k.tan())
    A = k / ka.tan()
    trace_gain = A + D0 / 3
    if not (trace_gain > 0):
        raise ValueError("One-trace A + D0/3 <= 0")

    W0 = arb(1) / (4 * B ** 2)
    b0 = arb(1) / (2 * (B + a))
    if not (W0 < m_mass):
        raise ValueError("One-trace W0 >= m")
    if not (W0 + b0 * (1 / a + 1) < delta):
        raise ValueError("One-trace near orthogonal bound failed")
    near_prism = g ** 2 - (W0 + b0 * (2 / a + sqrt2))
    if not (near_prism > 0 and sqrt2 * b0 < 1):
        raise ValueError("One-trace near prism bound failed")

    rho = b0 / g
    ga = g * a
    if not (rho < ga.tanh()):
        raise ValueError("One-trace rho >= tanh(ga)")

    H0 = C * (-2 * ga).exp() / (2 * sqrt2 * g ** 2)
    J = H0 * (1 + rho) / ((1 - rho) ** 3)
    if not (J < 1):
        raise ValueError("One-trace far Volterra J >= 1")

    odd_margin = arb(0)
    if is_cross_neumann:
        odd_margin = 1 - (L + W0) / (p1 ** 2) - 1 / (2 * B)
        if not (odd_margin > 0):
            raise ValueError("One-trace cross coordinate-odd margin <= 0")

    return {
        "P": P_val,
        "trace_gain": trace_gain,
        "H0": H0,
        "J": J,
        "odd_margin": odd_margin,
        "near_prism": near_prism,
    }


def certify_localized_core_stability_arb(an_r20: dict):
    pi2 = arb.pi() ** 2
    D = arb(10_000_000)
    lam_hi = arb(an_r20["m_out_num"]) / D
    theta = arb(10_000_000 - an_r20["a_strip_num"]) / D
    mu = arb(an_r20["m_strip_num"] - an_r20["m_out_num"]) / D
    kappa_refl_sq = 1 / pi2 + arb(1) / 72
    eps_refl = (kappa_refl_sq / 144) * ((lam_hi + mu) / (1 - theta))
    b = 1 - arb(100) / arb(103) - eps_refl
    if not (b > 0 and b < 1):
        raise ValueError("Localized core stability margin b out of (0,1)")
    coeff = (b / (1 - b)) * lam_hi
    lam2_N = lam_hi + coeff
    if not (coeff > arb("0.194521366308") and lam2_N > arb("9.364573966308")):
        raise ValueError("Localized core stability threshold failed")
    return coeff, lam2_N


def main():
    ap = argparse.ArgumentParser(description="Independent Verifier B (169-bit flint.arb + left-looking LDL^T)")
    ap.add_argument("--dir", default=".", help="Base directory containing data/ and witness/")
    ap.add_argument("--exe", default=None, help="Path to compiled ldl_b binary")
    ap.add_argument("--order", default="bfs_nd", choices=("bfs_nd", "rcm"), help="Fill-reducing ordering")
    ap.add_argument("--quick", action="store_true", help="Fast smoke verification mode")
    ap.add_argument("--ldl-log", default=None, help="Write deterministic LDL^T lines to file")
    ap.add_argument("--timing", action="store_true", help="Print wall time and peak RSS to stderr")
    args = ap.parse_args()

    t0 = time.time()
    base = args.dir
    exe = args.exe if args.exe else os.path.join(base, "b", "ldl_b")
    claims = load_claims(os.path.join(base, "data", "claims.tsv"))
    verified_keys = set()
    ldl_logs = []
    all_ok = True

    ref2d = build_ref_2d_arb()
    ref3d = build_ref_3d_arb()

    # =========================================================================
    # PART I: 3D FICHERA LAYER (Unit-Width)
    # =========================================================================

    pi = arb.pi()
    pi2 = pi ** 2
    kappa2d_sq = 2 / pi2 + arb(1) / 36
    gate_2d_slack = 1 / pi2 - (arb(1) / 10 + kappa2d_sq / (16 * 16))
    if not (gate_2d_slack >= arb("4.2110495e-4")):
        raise RuntimeError("2D CR projection gate failed")

    n2s, r2s, c2s, a2s, m2s = assemble_2d_cr_int(2, 16, False)
    res_2s = run_ldl_b(exe, args.order, n2s, r2s, c2s, a2s, m2s, [(1, 10)], ldl_logs)[0]
    n2o, r2o, c2o, a2o, m2o = assemble_2d_cr_int(2, 16, True)
    res_2o = run_ldl_b(exe, args.order, n2o, r2o, c2o, a2o, m2o, [(1, 10)], ldl_logs)[0]

    all_ok = (
        all_ok
        and check_ldlt_entry(res_2s, claims, verified_keys, "2d_sym_L2_n16_s10", 1)
        and check_ldlt_entry(res_2o, claims, verified_keys, "2d_odd_L2_n16_s10", 0)
    )

    lb_lo, lb_hi, lb_rrel, lb_ntri, lb_np2 = verify_2d_witness_arb(
        os.path.join(base, "witness", "lbend_2d.bin"), False, ref2d
    )
    all_ok = all_ok and check_interval_claim(claims, verified_keys, "lbend_2d_lambda_star", lb_lo, lb_hi)

    an_r25 = certify_3d_analytic_arb(lb_hi, 91_700_526, 5, 2, 1, 2, 12, 773_180, 12_650, 221_000, 3_082_000, 40, 41, False)
    an_r20 = certify_3d_analytic_arb(lb_hi, 91_700_526, 2, 1, 1, 2, 12, 1_784_475, 72_733, 508_000, 7_413_000, 100, 103, False)
    core_coeff, core_lam2_N = certify_localized_core_stability_arb(an_r20)

    nt25, rt25, ct25, at25, mt25 = assemble_3d_cr_int(
        30, 24, 12, an_r25["a_out_num"], an_r25["a_strip_num"],
        an_r25["m_out_num"], an_r25["m_strip_num"], False
    )
    triv25_shifts = [(40, 41)] if args.quick else [(40, 41), (100, 90), (100, 116)]
    res_t25_all = run_ldl_b(exe, args.order, nt25, rt25, ct25, at25, mt25, triv25_shifts, ldl_logs)
    res_t25 = res_t25_all[0]
    all_ok = all_ok and check_ldlt_entry(res_t25, claims, verified_keys, "thma_triv_R25_d05_n12_s41_40", 1)

    res_nc25_90 = res_nc25_116 = res_o25 = res_nco25_104 = None
    res_t20 = res_nc20_90 = res_nc20_115 = res_o20 = res_nco20_104 = None
    if not args.quick:
        res_nc25_90, res_nc25_116 = res_t25_all[1], res_t25_all[2]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_nc25_90, claims, verified_keys, "nc_triv_R25_d05_n12_s90", 0)
            and check_ldlt_entry(res_nc25_116, claims, verified_keys, "nc_triv_R25_d05_n12_s116", 2)
        )

        no25, ro25, co25, ao25, mo25 = assemble_3d_cr_int(
            30, 24, 12, an_r25["a_out_num"], an_r25["a_strip_num"],
            an_r25["m_out_num"], an_r25["m_strip_num"], True
        )
        res_o25_all = run_ldl_b(exe, args.order, no25, ro25, co25, ao25, mo25, [(40, 41), (100, 104)], ldl_logs)
        res_o25, res_nco25_104 = res_o25_all[0], res_o25_all[1]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_o25, claims, verified_keys, "thma_odd_R25_d05_n12_s41_40", 0)
            and check_ldlt_entry(res_nco25_104, claims, verified_keys, "nc_odd_R25_d05_n12_s104", 1)
        )

        nt20, rt20, ct20, at20, mt20 = assemble_3d_cr_int(
            24, 18, 12, an_r20["a_out_num"], an_r20["a_strip_num"],
            an_r20["m_out_num"], an_r20["m_strip_num"], False
        )
        res_t20_all = run_ldl_b(exe, args.order, nt20, rt20, ct20, at20, mt20, [(100, 103), (100, 90), (100, 115)], ldl_logs)
        res_t20, res_nc20_90, res_nc20_115 = res_t20_all[0], res_t20_all[1], res_t20_all[2]
        no20, ro20, co20, ao20, mo20 = assemble_3d_cr_int(
            24, 18, 12, an_r20["a_out_num"], an_r20["a_strip_num"],
            an_r20["m_out_num"], an_r20["m_strip_num"], True
        )
        res_o20_all = run_ldl_b(exe, args.order, no20, ro20, co20, ao20, mo20, [(100, 103), (100, 104)], ldl_logs)
        res_o20, res_nco20_104 = res_o20_all[0], res_o20_all[1]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_t20, claims, verified_keys, "thma_triv_R2_d05_n12_s103", 1)
            and check_ldlt_entry(res_nc20_90, claims, verified_keys, "nc_triv_R2_d05_n12_s90", 0)
            and check_ldlt_entry(res_nc20_115, claims, verified_keys, "nc_triv_R2_d05_n12_s115", 2)
            and check_ldlt_entry(res_o20, claims, verified_keys, "thma_odd_R2_d05_n12_s103", 0)
            and check_ldlt_entry(res_nco20_104, claims, verified_keys, "nc_odd_R2_d05_n12_s104", 1)
        )

    rho_layer_canon = claims["lbend_2d_lambda_star"][1]
    all_ok = all_ok and bool(rho_layer_canon <= lb_lo)
    tb_lo, tb_hi, tb_rrel, tb_ntet, tb_np3 = verify_3d_witness_arb(
        os.path.join(base, "witness", "thmb_3d.bin"), rho_layer_canon, False, ref3d
    )
    all_ok = all_ok and bool(tb_hi < rho_layer_canon) and check_interval_claim(claims, verified_keys, "thmb_3d_lambda_1", tb_lo, tb_hi)

    # =========================================================================
    # PART II: 3D FICHERA CROSS (Self-Certified 2D Threshold + Dual-Geom Thm A + Thm B)
    # =========================================================================

    nc2_nn, rc2_nn, cc2_nn, ac2_nn, mc2_nn = assemble_2d_cross_cr_int(2, 16, False, False)
    res_c2_nn = run_ldl_b(exe, args.order, nc2_nn, rc2_nn, cc2_nn, ac2_nn, mc2_nn, [(1, 10)], ldl_logs)[0]
    nc2_dn, rc2_dn, cc2_dn, ac2_dn, mc2_dn = assemble_2d_cross_cr_int(2, 16, True, False)
    res_c2_dn = run_ldl_b(exe, args.order, nc2_dn, rc2_dn, cc2_dn, ac2_dn, mc2_dn, [(1, 10)], ldl_logs)[0]

    all_ok = (
        all_ok
        and check_ldlt_entry(res_c2_nn, claims, verified_keys, "cross_2d_nn_L2_n16_s10", 1)
        and check_ldlt_entry(res_c2_dn, claims, verified_keys, "cross_2d_dn_L2_n16_s10", 0)
    )

    c2_lo, c2_hi, c2_rrel, c2_ntri, c2_np2 = verify_2d_witness_arb(
        os.path.join(base, "witness", "cross_2d.bin"), True, ref2d
    )
    all_ok = all_ok and check_interval_claim(claims, verified_keys, "cross_2d_lambda_star", c2_lo, c2_hi)

    an_c1 = certify_3d_analytic_arb(c2_hi, 65_100_551, 2, 1, 1, 2, 10, 145_341, 0, 50_000, 520_000, 100, 103, True)
    an_c2 = certify_3d_analytic_arb(c2_hi, 65_100_551, 5, 2, 1, 2, 10, 23_249, 2, 10_000, 80_000, 40, 41, True)

    # Geometry G1_cross (R=2.0, delta=0.5, n=10, s=103/100); NNN split via S_3 into NNN_triv + NNN_odd
    n_c1_ntriv, r_c1_ntriv, c_c1_ntriv, a_c1_ntriv, m_c1_ntriv = assemble_3d_cross_nnn_s3_int(
        20, 15, 10, an_c1["a_out_num"], an_c1["a_strip_num"],
        an_c1["m_out_num"], an_c1["m_strip_num"], False
    )
    c1_ntriv_shifts = [(100, 103)] if args.quick else [(100, 103), (100, 70), (100, 138)]
    res_c1_ntriv_all = run_ldl_b(exe, args.order, n_c1_ntriv, r_c1_ntriv, c_c1_ntriv, a_c1_ntriv, m_c1_ntriv, c1_ntriv_shifts, ldl_logs)
    res_c1_ntriv = res_c1_ntriv_all[0]
    all_ok = all_ok and check_ldlt_entry(res_c1_ntriv, claims, verified_keys, "cross_thma_nnn_triv_R2_d05_n10_s103", 1)

    res_c1_nc70 = res_c1_nc138 = res_c1_nodd = res_c1_nc_nodd120 = None
    res_c1_dnn = res_c1_nc_dnn115 = res_c1_ddn = res_c1_ddd = None
    res_c2_ntriv = res_c2_nc70 = res_c2_nc120 = res_c2_nodd = res_c2_nc_nodd110 = None
    res_c2_dnn = res_c2_nc_dnn110 = res_c2_ddn = res_c2_ddd = None

    if not args.quick:
        res_c1_nc70, res_c1_nc138 = res_c1_ntriv_all[1], res_c1_ntriv_all[2]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_c1_nc70, claims, verified_keys, "cross_nc_nnn_triv_R2_d05_n10_s70", 0)
            and check_ldlt_entry(res_c1_nc138, claims, verified_keys, "cross_nc_nnn_triv_R2_d05_n10_s138", 2)
        )

        n_c1_nodd, r_c1_nodd, c_c1_nodd, a_c1_nodd, m_c1_nodd = assemble_3d_cross_nnn_s3_int(
            20, 15, 10, an_c1["a_out_num"], an_c1["a_strip_num"],
            an_c1["m_out_num"], an_c1["m_strip_num"], True
        )
        res_c1_nodd_all = run_ldl_b(exe, args.order, n_c1_nodd, r_c1_nodd, c_c1_nodd, a_c1_nodd, m_c1_nodd, [(100, 103), (100, 120)], ldl_logs)
        res_c1_nodd, res_c1_nc_nodd120 = res_c1_nodd_all[0], res_c1_nodd_all[1]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_c1_nodd, claims, verified_keys, "cross_thma_nnn_odd_R2_d05_n10_s103", 0)
            and check_ldlt_entry(res_c1_nc_nodd120, claims, verified_keys, "cross_nc_nnn_odd_R2_d05_n10_s120", 1)
        )

        n_c1_dnn, r_c1_dnn, c_c1_dnn, a_c1_dnn, m_c1_dnn = assemble_3d_cross_cr_int(
            20, 15, 10, an_c1["a_out_num"], an_c1["a_strip_num"],
            an_c1["m_out_num"], an_c1["m_strip_num"], True, False, False
        )
        res_c1_dnn_all = run_ldl_b(exe, args.order, n_c1_dnn, r_c1_dnn, c_c1_dnn, a_c1_dnn, m_c1_dnn, [(100, 103), (100, 115)], ldl_logs)
        res_c1_dnn, res_c1_nc_dnn115 = res_c1_dnn_all[0], res_c1_dnn_all[1]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_c1_dnn, claims, verified_keys, "cross_thma_dnn_R2_d05_n10_s103", 0)
            and check_ldlt_entry(res_c1_nc_dnn115, claims, verified_keys, "cross_nc_dnn_R2_d05_n10_s115", 1)
        )

        n_c1_ddn, r_c1_ddn, c_c1_ddn, a_c1_ddn, m_c1_ddn = assemble_3d_cross_cr_int(
            20, 15, 10, an_c1["a_out_num"], an_c1["a_strip_num"],
            an_c1["m_out_num"], an_c1["m_strip_num"], True, True, False
        )
        res_c1_ddn = run_ldl_b(exe, args.order, n_c1_ddn, r_c1_ddn, c_c1_ddn, a_c1_ddn, m_c1_ddn, [(100, 103)], ldl_logs)[0]
        all_ok = all_ok and check_ldlt_entry(res_c1_ddn, claims, verified_keys, "cross_thma_ddn_R2_d05_n10_s103", 0)

        n_c1_ddd, r_c1_ddd, c_c1_ddd, a_c1_ddd, m_c1_ddd = assemble_3d_cross_cr_int(
            20, 15, 10, an_c1["a_out_num"], an_c1["a_strip_num"],
            an_c1["m_out_num"], an_c1["m_strip_num"], True, True, True
        )
        res_c1_ddd = run_ldl_b(exe, args.order, n_c1_ddd, r_c1_ddd, c_c1_ddd, a_c1_ddd, m_c1_ddd, [(100, 103)], ldl_logs)[0]
        all_ok = all_ok and check_ldlt_entry(res_c1_ddd, claims, verified_keys, "cross_thma_ddd_R2_d05_n10_s103", 0)

        # Geometry G2_cross (R=2.5, delta=0.5, n=10, s=41/40); NNN split via S_3 into NNN_triv + NNN_odd
        n_c2_ntriv, r_c2_ntriv, c_c2_ntriv, a_c2_ntriv, m_c2_ntriv = assemble_3d_cross_nnn_s3_int(
            25, 20, 10, an_c2["a_out_num"], an_c2["a_strip_num"],
            an_c2["m_out_num"], an_c2["m_strip_num"], False
        )
        res_c2_ntriv_all = run_ldl_b(exe, args.order, n_c2_ntriv, r_c2_ntriv, c_c2_ntriv, a_c2_ntriv, m_c2_ntriv, [(40, 41), (100, 70), (100, 120)], ldl_logs)
        res_c2_ntriv, res_c2_nc70, res_c2_nc120 = res_c2_ntriv_all[0], res_c2_ntriv_all[1], res_c2_ntriv_all[2]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_c2_ntriv, claims, verified_keys, "cross_thma_nnn_triv_R25_d05_n10_s41_40", 1)
            and check_ldlt_entry(res_c2_nc70, claims, verified_keys, "cross_nc_nnn_triv_R25_d05_n10_s70", 0)
            and check_ldlt_entry(res_c2_nc120, claims, verified_keys, "cross_nc_nnn_triv_R25_d05_n10_s120", 2)
        )

        n_c2_nodd, r_c2_nodd, c_c2_nodd, a_c2_nodd, m_c2_nodd = assemble_3d_cross_nnn_s3_int(
            25, 20, 10, an_c2["a_out_num"], an_c2["a_strip_num"],
            an_c2["m_out_num"], an_c2["m_strip_num"], True
        )
        res_c2_nodd_all = run_ldl_b(exe, args.order, n_c2_nodd, r_c2_nodd, c_c2_nodd, a_c2_nodd, m_c2_nodd, [(40, 41), (100, 110)], ldl_logs)
        res_c2_nodd, res_c2_nc_nodd110 = res_c2_nodd_all[0], res_c2_nodd_all[1]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_c2_nodd, claims, verified_keys, "cross_thma_nnn_odd_R25_d05_n10_s41_40", 0)
            and check_ldlt_entry(res_c2_nc_nodd110, claims, verified_keys, "cross_nc_nnn_odd_R25_d05_n10_s110", 1)
        )

        n_c2_dnn, r_c2_dnn, c_c2_dnn, a_c2_dnn, m_c2_dnn = assemble_3d_cross_cr_int(
            25, 20, 10, an_c2["a_out_num"], an_c2["a_strip_num"],
            an_c2["m_out_num"], an_c2["m_strip_num"], True, False, False
        )
        res_c2_dnn_all = run_ldl_b(exe, args.order, n_c2_dnn, r_c2_dnn, c_c2_dnn, a_c2_dnn, m_c2_dnn, [(40, 41), (100, 110)], ldl_logs)
        res_c2_dnn, res_c2_nc_dnn110 = res_c2_dnn_all[0], res_c2_dnn_all[1]
        all_ok = (
            all_ok
            and check_ldlt_entry(res_c2_dnn, claims, verified_keys, "cross_thma_dnn_R25_d05_n10_s41_40", 0)
            and check_ldlt_entry(res_c2_nc_dnn110, claims, verified_keys, "cross_nc_dnn_R25_d05_n10_s110", 1)
        )

        n_c2_ddn, r_c2_ddn, c_c2_ddn, a_c2_ddn, m_c2_ddn = assemble_3d_cross_cr_int(
            25, 20, 10, an_c2["a_out_num"], an_c2["a_strip_num"],
            an_c2["m_out_num"], an_c2["m_strip_num"], True, True, False
        )
        res_c2_ddn = run_ldl_b(exe, args.order, n_c2_ddn, r_c2_ddn, c_c2_ddn, a_c2_ddn, m_c2_ddn, [(40, 41)], ldl_logs)[0]
        all_ok = all_ok and check_ldlt_entry(res_c2_ddn, claims, verified_keys, "cross_thma_ddn_R25_d05_n10_s41_40", 0)

        n_c2_ddd, r_c2_ddd, c_c2_ddd, a_c2_ddd, m_c2_ddd = assemble_3d_cross_cr_int(
            25, 20, 10, an_c2["a_out_num"], an_c2["a_strip_num"],
            an_c2["m_out_num"], an_c2["m_strip_num"], True, True, True
        )
        res_c2_ddd = run_ldl_b(exe, args.order, n_c2_ddd, r_c2_ddd, c_c2_ddd, a_c2_ddd, m_c2_ddd, [(40, 41)], ldl_logs)[0]
        all_ok = all_ok and check_ldlt_entry(res_c2_ddd, claims, verified_keys, "cross_thma_ddd_R25_d05_n10_s41_40", 0)

    rho_cross_canon = claims["cross_2d_lambda_star"][1]
    all_ok = all_ok and bool(rho_cross_canon <= c2_lo)
    c3_lo, c3_hi, c3_rrel, c3_ntet, c3_np3 = verify_3d_witness_arb(
        os.path.join(base, "witness", "cross_3d.bin"), rho_cross_canon, True, ref3d
    )
    all_ok = all_ok and bool(c3_hi < rho_cross_canon) and check_interval_claim(claims, verified_keys, "cross_3d_lambda_1", c3_lo, c3_hi)

    # Certified Unit-Width Cross-to-Layer Binding-Gap Ratio
    gap_layer_lo = lb_lo - tb_hi
    gap_layer_hi = lb_hi - tb_lo
    gap_cross_lo = c2_lo - c3_hi
    gap_cross_hi = c2_hi - c3_lo
    gap_ratio_lo = gap_cross_lo / gap_layer_hi
    gap_ratio_hi = gap_cross_hi / gap_layer_lo
    all_ok = (
        all_ok
        and bool(gap_layer_lo > 0 and gap_cross_lo > 0)
        and check_interval_claim(claims, verified_keys, "binding_gap_ratio", gap_ratio_lo, gap_ratio_hi)
    )

    # Independent 169-bit flint.arb Certification of ALL Analytic 1-Scalar-Trace Inequalities
    ot_layer_unp = verify_one_trace_row_arb(False, 31, 40, 13, 20, 50, [10, -1], 10)
    ot_cross_crit = verify_one_trace_row_arb(True, 43, 50, 2, 5, 8, [1], 1)
    ot_layer_crit = verify_one_trace_row_arb(False, 33, 40, 33, 50, 8, [1000, -110, 50, -29, 20, -14, 11, -8], 1000)
    ot_layer_cert = verify_one_trace_row_arb(False, 209, 250, 13, 20, 8, [], 1, external_mu_hi=lb_hi)

    trunc_layer_ok = bool((arb(1838) / arb(100)) * 16 * (-arb(99) / arb(20)).exp() < pi2 / 4 - arb(1) / 4)
    trunc_cross_ok = bool((arb(3456) / arb(1000)) * (-arb(258) / arb(25)).exp() < arb(1) / arb(8 * 14 * 14))
    one_trace_ok = (
        trunc_layer_ok and trunc_cross_ok
        and bool(ot_layer_unp["trace_gain"] > arb("0.043") and ot_layer_unp["H0"] < arb("0.932") and ot_layer_unp["J"] < arb("0.981") and ot_layer_unp["near_prism"] > arb("0.55"))
        and bool(ot_cross_crit["trace_gain"] > arb("0.421") and ot_cross_crit["H0"] < arb("0.416") and ot_cross_crit["J"] < arb("0.551") and ot_cross_crit["near_prism"] > arb("0.35") and ot_cross_crit["odd_margin"] > arb("0.23566"))
        and bool(ot_layer_crit["trace_gain"] > arb("0.042") and ot_layer_crit["H0"] < arb("0.744") and ot_layer_crit["J"] < arb("0.990") and ot_layer_crit["near_prism"] > arb("0.41"))
        and bool(ot_layer_cert["trace_gain"] > arb("0.097") and ot_layer_cert["H0"] < arb("0.723") and ot_layer_cert["J"] < arb("0.959") and ot_layer_cert["near_prism"] > arb("0.43"))
    )
    all_ok = all_ok and one_trace_ok
    if (not args.quick) and (verified_keys != CANONICAL_CLAIM_KEYS):
        all_ok = False

    if args.ldl_log:
        with open(args.ldl_log, "w", encoding="utf-8", newline="\n") as lf:
            for ln in ldl_logs:
                lf.write(ln + "\n")

    print(f"VERIFIER_B_MODE {'QUICK' if args.quick else 'FULL'} ORDER {args.order}")
    print(f"GATE_2D_SLACK_LO {fmt_outward_sci_arb(gate_2d_slack, 12, False)}")
    print(f"CR_2D_SYM N={res_2s['N']} nnz_L={res_2s['nnz_L']} n_neg={res_2s['n_neg']} n_ambig={res_2s['n_ambig']}")
    print(f"CR_2D_ODD N={res_2o['N']} nnz_L={res_2o['nnz_L']} n_neg={res_2o['n_neg']} n_ambig={res_2o['n_ambig']}")
    print(f"LBEND_B n_tri={lb_ntri} n_p2={lb_np2} lo={fmt_outward_12_arb(lb_lo, False)} hi={fmt_outward_12_arb(lb_hi, True)} "
          f"width={fmt_outward_sci_arb(lb_hi - lb_lo, 6, True)} r_rel_hi={fmt_outward_sci_arb(lb_rrel, 3, True)}")
    print(f"ANALYTIC_3D_R25 m_out_num={an_r25['m_out_num']} a1_num={an_r25['a1_num']} a2_num={an_r25['a2_num']} alpha_hi={fmt_outward_10_arb(an_r25['alpha_c'], True)} "
          f"strip_margin_lo={fmt_outward_sci_arb(an_r25['strip_margin'], 6, False)} eps_hi={fmt_outward_10_arb(an_r25['eps'], True)} slack_lo={fmt_outward_10_arb(an_r25['slack'], False)}")
    print(f"ANALYTIC_3D_R20 m_out_num={an_r20['m_out_num']} a1_num={an_r20['a1_num']} a2_num={an_r20['a2_num']} alpha_hi={fmt_outward_10_arb(an_r20['alpha_c'], True)} "
          f"strip_margin_lo={fmt_outward_sci_arb(an_r20['strip_margin'], 6, False)} eps_hi={fmt_outward_10_arb(an_r20['eps'], True)} slack_lo={fmt_outward_10_arb(an_r20['slack'], False)}")
    print(f"LOCALIZED_CORE_STABILITY_B coeff_lo={fmt_outward_12_arb(core_coeff, False)} lam2_N_lo={fmt_outward_12_arb(core_lam2_N, False)} PASS=1")
    print(f"THMA_TRIV_R25_S41_40 N={res_t25['N']} nnz_L={res_t25['nnz_L']} n_neg={res_t25['n_neg']} n_ambig={res_t25['n_ambig']}")
    if not args.quick:
        print(f"NC_TRIV_R25_S90 N={res_nc25_90['N']} n_neg={res_nc25_90['n_neg']} n_ambig={res_nc25_90['n_ambig']}")
        print(f"NC_TRIV_R25_S116 N={res_nc25_116['N']} n_neg={res_nc25_116['n_neg']} n_ambig={res_nc25_116['n_ambig']}")
        print(f"THMA_ODD_R25_S41_40 N={res_o25['N']} nnz_L={res_o25['nnz_L']} n_neg={res_o25['n_neg']} n_ambig={res_o25['n_ambig']}")
        print(f"NC_ODD_R25_S104 N={res_nco25_104['N']} n_neg={res_nco25_104['n_neg']} n_ambig={res_nco25_104['n_ambig']}")
        print(f"THMA_TRIV_R20_S103 N={res_t20['N']} nnz_L={res_t20['nnz_L']} n_neg={res_t20['n_neg']} n_ambig={res_t20['n_ambig']}")
        print(f"NC_TRIV_R20_S90 N={res_nc20_90['N']} n_neg={res_nc20_90['n_neg']} n_ambig={res_nc20_90['n_ambig']}")
        print(f"NC_TRIV_R20_S115 N={res_nc20_115['N']} n_neg={res_nc20_115['n_neg']} n_ambig={res_nc20_115['n_ambig']}")
        print(f"THMA_ODD_R20_S103 N={res_o20['N']} nnz_L={res_o20['nnz_L']} n_neg={res_o20['n_neg']} n_ambig={res_o20['n_ambig']}")
        print(f"NC_ODD_R20_S104 N={res_nco20_104['N']} n_neg={res_nco20_104['n_neg']} n_ambig={res_nco20_104['n_ambig']}")
    print(f"THMB_B n_tet={tb_ntet} n_p3={tb_np3} lo={fmt_outward_12_arb(tb_lo, False)} hi={fmt_outward_12_arb(tb_hi, True)} "
          f"width={fmt_outward_sci_arb(tb_hi - tb_lo, 6, True)} r_rel_hi={fmt_outward_sci_arb(tb_rrel, 3, True)}")

    print(f"CROSS_2D_NN N={res_c2_nn['N']} nnz_L={res_c2_nn['nnz_L']} n_neg={res_c2_nn['n_neg']} n_ambig={res_c2_nn['n_ambig']}")
    print(f"CROSS_2D_DN N={res_c2_dn['N']} nnz_L={res_c2_dn['nnz_L']} n_neg={res_c2_dn['n_neg']} n_ambig={res_c2_dn['n_ambig']}")
    print(f"CROSS2D_B n_tri={c2_ntri} n_p2={c2_np2} lo={fmt_outward_12_arb(c2_lo, False)} hi={fmt_outward_12_arb(c2_hi, True)} "
          f"width={fmt_outward_sci_arb(c2_hi - c2_lo, 6, True)} r_rel_hi={fmt_outward_sci_arb(c2_rrel, 3, True)}")
    print(f"ANALYTIC_CROSS_R2 m_out_num={an_c1['m_out_num']} a1_num={an_c1['a1_num']} a2_num={an_c1['a2_num']} alpha_hi={fmt_outward_10_arb(an_c1['alpha_c'], True)} "
          f"strip_margin_lo={fmt_outward_sci_arb(an_c1['strip_margin'], 6, False)} eps_hi={fmt_outward_10_arb(an_c1['eps'], True)} slack_lo={fmt_outward_10_arb(an_c1['slack'], False)}")
    print(f"ANALYTIC_CROSS_R25 m_out_num={an_c2['m_out_num']} a1_num={an_c2['a1_num']} a2_num={an_c2['a2_num']} alpha_hi={fmt_outward_10_arb(an_c2['alpha_c'], True)} "
          f"strip_margin_lo={fmt_outward_sci_arb(an_c2['strip_margin'], 6, False)} eps_hi={fmt_outward_10_arb(an_c2['eps'], True)} slack_lo={fmt_outward_10_arb(an_c2['slack'], False)}")
    print(f"CROSS_THMA_NNN_TRIV_R2_S103 N={res_c1_ntriv['N']} nnz_L={res_c1_ntriv['nnz_L']} n_neg={res_c1_ntriv['n_neg']} n_ambig={res_c1_ntriv['n_ambig']}")
    if not args.quick:
        print(f"CROSS_NC_NNN_TRIV_R2_S70 N={res_c1_nc70['N']} n_neg={res_c1_nc70['n_neg']} n_ambig={res_c1_nc70['n_ambig']}")
        print(f"CROSS_NC_NNN_TRIV_R2_S138 N={res_c1_nc138['N']} n_neg={res_c1_nc138['n_neg']} n_ambig={res_c1_nc138['n_ambig']}")
        print(f"CROSS_THMA_NNN_ODD_R2_S103 N={res_c1_nodd['N']} nnz_L={res_c1_nodd['nnz_L']} n_neg={res_c1_nodd['n_neg']} n_ambig={res_c1_nodd['n_ambig']}")
        print(f"CROSS_NC_NNN_ODD_R2_S120 N={res_c1_nc_nodd120['N']} n_neg={res_c1_nc_nodd120['n_neg']} n_ambig={res_c1_nc_nodd120['n_ambig']}")
        print(f"CROSS_THMA_DNN_R2_S103 N={res_c1_dnn['N']} nnz_L={res_c1_dnn['nnz_L']} n_neg={res_c1_dnn['n_neg']} n_ambig={res_c1_dnn['n_ambig']}")
        print(f"CROSS_NC_DNN_R2_S115 N={res_c1_nc_dnn115['N']} n_neg={res_c1_nc_dnn115['n_neg']} n_ambig={res_c1_nc_dnn115['n_ambig']}")
        print(f"CROSS_THMA_DDN_R2_S103 N={res_c1_ddn['N']} nnz_L={res_c1_ddn['nnz_L']} n_neg={res_c1_ddn['n_neg']} n_ambig={res_c1_ddn['n_ambig']}")
        print(f"CROSS_THMA_DDD_R2_S103 N={res_c1_ddd['N']} nnz_L={res_c1_ddd['nnz_L']} n_neg={res_c1_ddd['n_neg']} n_ambig={res_c1_ddd['n_ambig']}")
        print(f"CROSS_THMA_NNN_TRIV_R25_S41_40 N={res_c2_ntriv['N']} nnz_L={res_c2_ntriv['nnz_L']} n_neg={res_c2_ntriv['n_neg']} n_ambig={res_c2_ntriv['n_ambig']}")
        print(f"CROSS_NC_NNN_TRIV_R25_S70 N={res_c2_nc70['N']} n_neg={res_c2_nc70['n_neg']} n_ambig={res_c2_nc70['n_ambig']}")
        print(f"CROSS_NC_NNN_TRIV_R25_S120 N={res_c2_nc120['N']} n_neg={res_c2_nc120['n_neg']} n_ambig={res_c2_nc120['n_ambig']}")
        print(f"CROSS_THMA_NNN_ODD_R25_S41_40 N={res_c2_nodd['N']} nnz_L={res_c2_nodd['nnz_L']} n_neg={res_c2_nodd['n_neg']} n_ambig={res_c2_nodd['n_ambig']}")
        print(f"CROSS_NC_NNN_ODD_R25_S110 N={res_c2_nc_nodd110['N']} n_neg={res_c2_nc_nodd110['n_neg']} n_ambig={res_c2_nc_nodd110['n_ambig']}")
        print(f"CROSS_THMA_DNN_R25_S41_40 N={res_c2_dnn['N']} nnz_L={res_c2_dnn['nnz_L']} n_neg={res_c2_dnn['n_neg']} n_ambig={res_c2_dnn['n_ambig']}")
        print(f"CROSS_NC_DNN_R25_S110 N={res_c2_nc_dnn110['N']} n_neg={res_c2_nc_dnn110['n_neg']} n_ambig={res_c2_nc_dnn110['n_ambig']}")
        print(f"CROSS_THMA_DDN_R25_S41_40 N={res_c2_ddn['N']} nnz_L={res_c2_ddn['nnz_L']} n_neg={res_c2_ddn['n_neg']} n_ambig={res_c2_ddn['n_ambig']}")
        print(f"CROSS_THMA_DDD_R25_S41_40 N={res_c2_ddd['N']} nnz_L={res_c2_ddd['nnz_L']} n_neg={res_c2_ddd['n_neg']} n_ambig={res_c2_ddd['n_ambig']}")
    print(f"CROSS3D_B n_tet={c3_ntet} n_p3={c3_np3} lo={fmt_outward_12_arb(c3_lo, False)} hi={fmt_outward_12_arb(c3_hi, True)} "
          f"width={fmt_outward_sci_arb(c3_hi - c3_lo, 6, True)} r_rel_hi={fmt_outward_sci_arb(c3_rrel, 3, True)}")
    print(f"BINDING_GAP_RATIO_B lo={fmt_outward_12_arb(gap_ratio_lo, False)} hi={fmt_outward_12_arb(gap_ratio_hi, True)}")
    print(f"ONE_TRACE_ANALYTIC_B layer_unp_J_hi={fmt_outward_8_arb(ot_layer_unp['J'], True)} "
          f"cross_crit_J_hi={fmt_outward_8_arb(ot_cross_crit['J'], True)} "
          f"layer_crit_J_hi={fmt_outward_8_arb(ot_layer_crit['J'], True)} "
          f"layer_cert_J_hi={fmt_outward_8_arb(ot_layer_cert['J'], True)} "
          f"cross_odd_lo={fmt_outward_8_arb(ot_cross_crit['odd_margin'], False)} "
          f"trunc_ok={1 if (trunc_layer_ok and trunc_cross_ok) else 0} PASS={1 if one_trace_ok else 0}")
    print(f"CLAIMS_VERIFIED_COUNT {len(verified_keys)}/{len(claims)}")
    print(f"CLAIMS_CHECK {'PASS' if all_ok else 'FAIL'}")

    if args.timing:
        rss_self = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024.0 * 1024.0)
        rss_child = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (1024.0 * 1024.0)
        print(f"TIMING wall_s={time.time() - t0:.3f} peak_rss_self_mb={rss_self:.1f} peak_rss_child_mb={rss_child:.1f}",
              file=sys.stderr)
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
