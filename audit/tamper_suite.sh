#!/usr/bin/env bash
set -euo pipefail

# Expanded 15-Scenario Hostile Semantic Tamper Suite for
# fichera-3d-uniqueness v1.0.0 (Unified 3D Fichera Layer & Cross).
# Operates strictly inside a private mktemp -d sandbox; never mutates release files.

export OMP_NUM_THREADS=2
export OPENBLAS_NUM_THREADS=2
export VECLIB_MAXIMUM_THREADS=2
export MKL_NUM_THREADS=2
export LEAN_NUM_THREADS=2
export RAYON_NUM_THREADS=2

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

TMPD="$(mktemp -d "${TMPDIR:-/tmp}/fichera_tamper.XXXXXX")"
export TMPDIR="${TMPD}"
trap 'chmod -R u+w "${TMPD}" 2>/dev/null || true; rm -rf "${TMPD}"' EXIT
cd "${TMPD}"

CXX="${CXX:-/usr/bin/clang++}"
COMMON_FLAGS=(-std=c++20 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -frounding-math)
OPT_FLAGS=(-O3 -ftrapv)
SAN_FLAGS=(-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)

# Resolve Lean 4.36.0 toolchain binary directory
if [[ -n "${LEAN_TOOLCHAIN_BIN:-}" && -x "${LEAN_TOOLCHAIN_BIN}/lean" ]]; then
  TC_BIN="${LEAN_TOOLCHAIN_BIN}"
elif [[ -x "${HOME}/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]]; then
  TC_BIN="${HOME}/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
elif command -v lean >/dev/null 2>&1; then
  TC_BIN="$(cd "$(dirname "$(command -v lean)")" && pwd)"
else
  echo "FATAL: Could not locate Lean 4.36.0 toolchain binaries." >&2
  exit 2
fi
export PATH="${TC_BIN}:${PATH}"

# Reuse or compile verifier binaries into TMPD/bin
BIN_DIR="${TMPD}/bin"
mkdir -p "${BIN_DIR}"
if [[ -n "${FICHERA_BIN_DIR:-}" && -x "${FICHERA_BIN_DIR}/verify_a" && -x "${FICHERA_BIN_DIR}/verify_sa" && -x "${FICHERA_BIN_DIR}/ldl_b" && -x "${FICHERA_BIN_DIR}/ldl_sb" ]]; then
  BIN_DIR="${FICHERA_BIN_DIR}"
else
  "${CXX}" "${COMMON_FLAGS[@]}" "${OPT_FLAGS[@]}" "${ROOT_DIR}/a/main.cpp" -o "${BIN_DIR}/verify_a"
  "${CXX}" "${COMMON_FLAGS[@]}" "${SAN_FLAGS[@]}" "${ROOT_DIR}/a/main.cpp" -o "${BIN_DIR}/verify_sa"
  "${CXX}" "${COMMON_FLAGS[@]}" "${OPT_FLAGS[@]}" "${ROOT_DIR}/b/ldl_b.cpp" -o "${BIN_DIR}/ldl_b"
  "${CXX}" "${COMMON_FLAGS[@]}" "${SAN_FLAGS[@]}" "${ROOT_DIR}/b/ldl_b.cpp" -o "${BIN_DIR}/ldl_sb"
fi

# Resolve offline Python 3.12 with python-flint and numpy (strictly zero writes outside TMPD)
provision_offline_python() {
  local venv_dir="$1"
  if [[ -n "${FICHERA_PYTHON:-}" && -x "${FICHERA_PYTHON}" ]]; then
    printf '%s\n' "${FICHERA_PYTHON}"
    return 0
  fi
  if command -v python3 >/dev/null 2>&1 && \
     python3 -c 'import flint, numpy, sys; sys.exit(0 if (getattr(flint, "__version__", "") == "0.9.0" and getattr(numpy, "__version__", "") == "2.6.0") else 1)' >/dev/null 2>&1; then
    command -v python3
    return 0
  fi
  local src_cache="${UV_CACHE_DIR:-${HOME}/.cache/uv}"
  local dst_cache="${TMPD}/uv_cache"
  rm -rf "${dst_cache}"
  mkdir -p "${dst_cache}"
  if [[ -d "${src_cache}" ]]; then
    local item base
    for item in "${src_cache}"/*; do
      [[ -e "${item}" ]] || continue
      base="$(basename "${item}")"
      case "${base}" in
        archive-v*)
          ln -s "${item}" "${dst_cache}/${base}"
          ;;
        simple-v*|wheels-v*|interpreter-v*|sdists-v*)
          cp -cR "${item}" "${dst_cache}/${base}" 2>/dev/null || cp -R "${item}" "${dst_cache}/${base}"
          ;;
        CACHEDIR.TAG)
          cp "${item}" "${dst_cache}/${base}"
          ;;
      esac
    done
  fi
  UV_CACHE_DIR="${dst_cache}" uv venv --offline --cache-dir "${dst_cache}" --python 3.12 "${venv_dir}" >/dev/null
  UV_CACHE_DIR="${dst_cache}" uv pip install --offline --cache-dir "${dst_cache}" --link-mode=copy \
    --python "${venv_dir}/bin/python" python-flint==0.9.0 numpy==2.6.0 >/dev/null
  rm -rf "${dst_cache}"
  printf '%s\n' "${venv_dir}/bin/python"
}
PY_B="$(provision_offline_python "${TMPD}/venv")"

make_case_dir() {
  local name="$1"
  local d="${TMPD}/case_${name}"
  mkdir -p "${d}/data" "${d}/witness"
  cp "${ROOT_DIR}/data/claims.tsv" "${d}/data/claims.tsv"
  chmod u+w "${d}/data/claims.tsv"
  for wf in lbend_2d.bin thmb_3d.bin cross_2d.bin cross_3d.bin; do
    ln -s "${ROOT_DIR}/witness/${wf}" "${d}/witness/${wf}"
  done
  echo "${d}"
}

expect_fail() {
  local label="$1"
  shift
  if "$@" >/dev/null 2>&1; then
    echo "FAIL [${label}]: command unexpectedly succeeded!" >&2
    exit 1
  fi
}

replace_exact() {
  local file="$1"
  local old="$2"
  local new="$3"
  "${PY_B}" - "${file}" "${old}" "${new}" <<'PY'
import sys
p, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(p, "r", encoding="utf-8").read()
if old not in txt:
    raise RuntimeError(f"Expected substring not found in {p}: {old!r}")
out = txt.replace(old, new, 1)
open(p, "w", encoding="utf-8", newline="\n").write(out)
PY
}

echo "=== Hostile Semantic Tamper Suite (15 Scenarios) ==="

# ---------------------------------------------------------------------------
# T1: Verifier A — tightened 3D Layer claims.tsv interval
# ---------------------------------------------------------------------------
D1="$(make_case_dir t1)"
replace_exact "${D1}/data/claims.tsv" \
  "$(printf 'thmb_3d_lambda_1\tinterval\t8.91129100\t8.91393762')" \
  "$(printf 'thmb_3d_lambda_1\tinterval\t8.91200000\t8.91393762')"
expect_fail "T1_layer_3d_tight" "${BIN_DIR}/verify_a" --quick --dir "${D1}"
echo "PASS T1: Verifier A rejected tightened thmb_3d_lambda_1 lower bound"

# ---------------------------------------------------------------------------
# T2: Verifier A — tightened 2D Layer AND 2D Cross claims.tsv intervals
# ---------------------------------------------------------------------------
D2A="$(make_case_dir t2a)"
replace_exact "${D2A}/data/claims.tsv" \
  "$(printf 'lbend_2d_lambda_star\tinterval\t9.17003220\t9.17005250')" \
  "$(printf 'lbend_2d_lambda_star\tinterval\t9.17003220\t9.17005000')"
expect_fail "T2a_layer_2d_tight" "${BIN_DIR}/verify_a" --quick --dir "${D2A}"

D2B="$(make_case_dir t2b)"
replace_exact "${D2B}/data/claims.tsv" \
  "$(printf 'cross_2d_lambda_star\tinterval\t6.51005150\t6.51005500')" \
  "$(printf 'cross_2d_lambda_star\tinterval\t6.51005400\t6.51005500')"
expect_fail "T2b_cross_2d_tight" "${BIN_DIR}/verify_a" --quick --dir "${D2B}"
echo "PASS T2: Verifier A rejected tightened 2D Layer and 2D Cross intervals"

# ---------------------------------------------------------------------------
# T3: Verifier A — tightened 3D Cross AND binding_gap_ratio intervals
# ---------------------------------------------------------------------------
D3A="$(make_case_dir t3a)"
replace_exact "${D3A}/data/claims.tsv" \
  "$(printf 'cross_3d_lambda_1\tinterval\t5.09542660\t5.09585860')" \
  "$(printf 'cross_3d_lambda_1\tinterval\t5.09560000\t5.09585860')"
expect_fail "T3a_cross_3d_tight" "${BIN_DIR}/verify_a" --quick --dir "${D3A}"

D3B="$(make_case_dir t3b)"
replace_exact "${D3B}/data/claims.tsv" \
  "$(printf 'binding_gap_ratio\tinterval\t5.4652\t5.5239')" \
  "$(printf 'binding_gap_ratio\tinterval\t5.5000\t5.5239')"
expect_fail "T3b_ratio_tight" "${BIN_DIR}/verify_a" --quick --dir "${D3B}"
echo "PASS T3: Verifier A rejected tightened 3D Cross and binding_gap_ratio intervals"

# ---------------------------------------------------------------------------
# T4: Verifier A — flipped 2D Layer AND 2D Cross inertia claims
# ---------------------------------------------------------------------------
D4A="$(make_case_dir t4a)"
replace_exact "${D4A}/data/claims.tsv" \
  "$(printf '2d_sym_L2_n16_s10\tinertia\t1\t0')" \
  "$(printf '2d_sym_L2_n16_s10\tinertia\t0\t0')"
expect_fail "T4a_flip_layer_2d" "${BIN_DIR}/verify_a" --quick --dir "${D4A}"

D4B="$(make_case_dir t4b)"
replace_exact "${D4B}/data/claims.tsv" \
  "$(printf 'cross_2d_nn_L2_n16_s10\tinertia\t1\t0')" \
  "$(printf 'cross_2d_nn_L2_n16_s10\tinertia\t0\t0')"
expect_fail "T4b_flip_cross_2d" "${BIN_DIR}/verify_a" --quick --dir "${D4B}"
echo "PASS T4: Verifier A rejected flipped 2D Layer and 2D Cross inertia claims"

# ---------------------------------------------------------------------------
# T5: Verifier A — duplicate, partial-int, extra-token, unknown & missing keys
# ---------------------------------------------------------------------------
D5_DUP="$(make_case_dir t5_dup)"
printf 'thmb_3d_lambda_1\tinterval\t8.91200000\t8.91393762\n' >> "${D5_DUP}/data/claims.tsv"
expect_fail "T5_dup_key" "${BIN_DIR}/verify_a" --quick --dir "${D5_DUP}"

D5_PART="$(make_case_dir t5_part)"
replace_exact "${D5_PART}/data/claims.tsv" \
  "$(printf '2d_sym_L2_n16_s10\tinertia\t1\t0')" \
  "$(printf '2d_sym_L2_n16_s10\tinertia\t1x\t0')"
expect_fail "T5_partial_int" "${BIN_DIR}/verify_a" --quick --dir "${D5_PART}"

D5_EXTRA="$(make_case_dir t5_extra)"
replace_exact "${D5_EXTRA}/data/claims.tsv" \
  "$(printf '2d_sym_L2_n16_s10\tinertia\t1\t0')" \
  "$(printf '2d_sym_L2_n16_s10\tinertia\t1\t0\textra')"
expect_fail "T5_extra_token" "${BIN_DIR}/verify_a" --quick --dir "${D5_EXTRA}"

D5_UNK="$(make_case_dir t5_unk)"
printf 'bogus_unknown_key\tinertia\t0\t0\n' >> "${D5_UNK}/data/claims.tsv"
expect_fail "T5_unknown_key" "${BIN_DIR}/verify_a" --quick --dir "${D5_UNK}"

D5_MISS="$(make_case_dir t5_miss)"
"${PY_B}" - "${D5_MISS}/data/claims.tsv" <<'PY'
import sys
p = sys.argv[1]
lines = [ln for ln in open(p, "r", encoding="utf-8") if not ln.startswith("thmb_3d_lambda_1\t")]
open(p, "w", encoding="utf-8", newline="\n").writelines(lines)
PY
expect_fail "T5_missing_key" "${BIN_DIR}/verify_a" --quick --dir "${D5_MISS}"
echo "PASS T5: Verifier A rejected duplicate, partial-int, extra-token, unknown & missing claim keys"

# ---------------------------------------------------------------------------
# T6: Verifier A — corrupted witness magic & trailing byte across Layer & Cross
# ---------------------------------------------------------------------------
corrupt_magic() {
  local d="$1" wf="$2"
  rm -f "${d}/witness/${wf}"
  cp "${ROOT_DIR}/witness/${wf}" "${d}/witness/${wf}"
  chmod u+w "${d}/witness/${wf}"
  "${PY_B}" - "${d}/witness/${wf}" <<'PY'
import sys
with open(sys.argv[1], "r+b") as f:
    b = bytearray(f.read(8))
    b[0] ^= 0xFF
    f.seek(0)
    f.write(b)
PY
}

append_byte() {
  local d="$1" wf="$2"
  rm -f "${d}/witness/${wf}"
  cp "${ROOT_DIR}/witness/${wf}" "${d}/witness/${wf}"
  chmod u+w "${d}/witness/${wf}"
  printf '\x00' >> "${d}/witness/${wf}"
}

D6A="$(make_case_dir t6a)"; corrupt_magic "${D6A}" "thmb_3d.bin"
expect_fail "T6a_layer_magic" "${BIN_DIR}/verify_a" --quick --dir "${D6A}"

D6B="$(make_case_dir t6b)"; append_byte "${D6B}" "lbend_2d.bin"
expect_fail "T6b_layer_trail" "${BIN_DIR}/verify_a" --quick --dir "${D6B}"

D6C="$(make_case_dir t6c)"; corrupt_magic "${D6C}" "cross_3d.bin"
expect_fail "T6c_cross_magic" "${BIN_DIR}/verify_a" --quick --dir "${D6C}"

D6D="$(make_case_dir t6d)"; append_byte "${D6D}" "cross_2d.bin"
expect_fail "T6d_cross_trail" "${BIN_DIR}/verify_a" --quick --dir "${D6D}"
echo "PASS T6: Verifier A rejected corrupted magic & trailing byte on Layer and Cross witnesses"

# ---------------------------------------------------------------------------
# T7: Verifier A — perturbed flux witness DOF on Layer AND Cross
# ---------------------------------------------------------------------------
perturb_flux_3d() {
  local d="$1" wf="$2"
  rm -f "${d}/witness/${wf}"
  cp "${ROOT_DIR}/witness/${wf}" "${d}/witness/${wf}"
  chmod u+w "${d}/witness/${wf}"
  "${PY_B}" - "${d}/witness/${wf}" <<'PY'
import struct, sys
with open(sys.argv[1], "r+b") as f:
    hdr = f.read(64)
    magic, R_ub, denom, n_knots, idx0, n_p3, n_ff, n_tet = struct.unpack("<Qqqqqqqq", hdr)
    qf_offset = 64 + 8 * n_knots + 8 * n_p3 + 8 * 100
    f.seek(qf_offset)
    val = struct.unpack("<d", f.read(8))[0]
    f.seek(qf_offset)
    f.write(struct.pack("<d", val + 1.0))
PY
}

D7A="$(make_case_dir t7a)"; perturb_flux_3d "${D7A}" "thmb_3d.bin"
expect_fail "T7a_layer_flux" "${BIN_DIR}/verify_a" --quick --dir "${D7A}"

D7B="$(make_case_dir t7b)"; perturb_flux_3d "${D7B}" "cross_3d.bin"
expect_fail "T7b_cross_flux" "${BIN_DIR}/verify_a" --quick --dir "${D7B}"
echo "PASS T7: Verifier A rejected perturbed 3D RT3 flux DOFs on Layer and Cross"

# ---------------------------------------------------------------------------
# T8: Verifier B — tightened Layer/Cross/ratio intervals, flipped 2D inertia,
#     AND duplicate/partial-int/extra-token/unknown/missing claim keys
# ---------------------------------------------------------------------------
expect_fail "T8a_b_cross3d_tight" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D3A}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8b_b_layer3d_tight" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D1}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8c_b_layer2d_tight" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D2A}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8d_b_ratio_tight"   "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D3B}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8e_b_flip_layer2d"  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D4A}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8f_b_flip_cross2d"  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D4B}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8g_b_dup_key"       "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D5_DUP}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8h_b_partial_int"   "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D5_PART}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8i_b_extra_token"   "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D5_EXTRA}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8j_b_unknown_key"   "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D5_UNK}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T8k_b_missing_key"   "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D5_MISS}" --exe "${BIN_DIR}/ldl_b"
echo "PASS T8: Verifier B rejected tightened Layer/Cross/ratio claims, flipped 2D inertia, duplicate/partial-int/extra-token/unknown/missing keys"

# ---------------------------------------------------------------------------
# T9: Verifier B — corrupted magic, trailing byte & perturbed flux DOFs
#     across BOTH Layer and Cross witnesses (incl. 1e-10 residual gate!)
# ---------------------------------------------------------------------------
expect_fail "T9a_b_layer3d_magic" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D6A}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T9b_b_layer2d_trail" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D6B}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T9c_b_cross3d_magic" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D6C}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T9d_b_cross2d_trail" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D6D}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T9e_b_layer3d_flux"  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D7A}" --exe "${BIN_DIR}/ldl_b"
expect_fail "T9f_b_cross3d_flux"  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D7B}" --exe "${BIN_DIR}/ldl_b"
# Small 1e-10 flux perturbation on Layer 3D testing the explicit 1e-10 residual gate in BOTH A and B
D9G="$(make_case_dir t9g_resgate)"
rm -f "${D9G}/witness/thmb_3d.bin"
cp "${ROOT_DIR}/witness/thmb_3d.bin" "${D9G}/witness/thmb_3d.bin"
chmod u+w "${D9G}/witness/thmb_3d.bin"
"${PY_B}" - "${D9G}/witness/thmb_3d.bin" <<'PY'
import struct, sys
with open(sys.argv[1], "r+b") as f:
    hdr = f.read(64)
    magic, R_ub, denom, n_knots, idx0, n_p3, n_ff, n_tet = struct.unpack("<Qqqqqqqq", hdr)
    qf_offset = 64 + 8 * n_knots + 8 * n_p3
    f.seek(qf_offset)
    val = struct.unpack("<d", f.read(8))[0]
    f.seek(qf_offset)
    f.write(struct.pack("<d", val + 1e-10))
PY
expect_fail "T9g_a_layer3d_resgate" "${BIN_DIR}/verify_a" --quick --dir "${D9G}"
expect_fail "T9h_b_layer3d_resgate" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D9G}" --exe "${BIN_DIR}/ldl_b"
# Small 1e-10 flux perturbation on Cross 3D testing the explicit 1e-10 residual gate in BOTH A and B
D9I="$(make_case_dir t9i_cross_resgate)"
rm -f "${D9I}/witness/cross_3d.bin"
cp "${ROOT_DIR}/witness/cross_3d.bin" "${D9I}/witness/cross_3d.bin"
chmod u+w "${D9I}/witness/cross_3d.bin"
"${PY_B}" - "${D9I}/witness/cross_3d.bin" <<'PY'
import struct, sys
with open(sys.argv[1], "r+b") as f:
    hdr = f.read(64)
    magic, R_ub, denom, n_knots, idx0, n_p3, n_ff, n_tet = struct.unpack("<Qqqqqqqq", hdr)
    qf_offset = 64 + 8 * n_knots + 8 * n_p3
    f.seek(qf_offset)
    val = struct.unpack("<d", f.read(8))[0]
    f.seek(qf_offset)
    f.write(struct.pack("<d", val + 1e-10))
PY
expect_fail "T9i_a_cross3d_resgate" "${BIN_DIR}/verify_a" --quick --dir "${D9I}"
expect_fail "T9j_b_cross3d_resgate" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D9I}" --exe "${BIN_DIR}/ldl_b"
echo "PASS T9: Verifier A & B rejected corrupted magic, trailing bytes, perturbed flux DOFs & 1e-10 residual gate on BOTH Layer and Cross"

# ---------------------------------------------------------------------------
# Prepare isolated Lean sandbox for T10 and T11
# ---------------------------------------------------------------------------
LEAN_WORK="${TMPD}/lean_work"
if [[ -n "${FICHERA_LEAN_BUILD_DIR:-}" && -d "${FICHERA_LEAN_BUILD_DIR}/.lake" ]]; then
  cp -R "${FICHERA_LEAN_BUILD_DIR}" "${LEAN_WORK}"
  chmod -R u+w "${LEAN_WORK}"
else
  cp -R "${ROOT_DIR}/lean" "${LEAN_WORK}"
  chmod -R u+w "${LEAN_WORK}"
  (cd "${LEAN_WORK}" && lake build --wfail >/dev/null 2>&1)
fi
cp "${LEAN_WORK}/Fichera/MainTheorems.lean" "${TMPD}/MainTheorems.orig.lean"

# ---------------------------------------------------------------------------
# T10: Lean 4 — sorry injection rejected by lake build --wfail
# ---------------------------------------------------------------------------
cat >> "${LEAN_WORK}/Fichera/MainTheorems.lean" <<'EOF'

namespace Fichera
theorem tamper_sorry_probe : False := by sorry
end Fichera
EOF
expect_fail "T10_lean_sorry" bash -c "cd '${LEAN_WORK}' && lake build --wfail"
echo "PASS T10: Lean 4 lake build --wfail rejected sorry injection"

# ---------------------------------------------------------------------------
# T11: Lean 4 — illicit axiom injection rejected by AxiomAudit AND nanoda_bin
# ---------------------------------------------------------------------------
cp "${TMPD}/MainTheorems.orig.lean" "${LEAN_WORK}/Fichera/MainTheorems.lean"
"${PY_B}" - "${LEAN_WORK}/Fichera/MainTheorems.lean" <<'PY'
import sys
p = sys.argv[1]
txt = open(p, "r", encoding="utf-8").read()
target = """  certified_binding_gap_ratio F hL_star_lo hL_star_hi hL_1_lo hL_1_hi
    hC_star_lo hC_star_hi hC_1_lo hC_1_hi"""
repl = """  tamper_illicit_axiom (certified_binding_gap_ratio F hL_star_lo hL_star_hi hL_1_lo hL_1_hi
    hC_star_lo hC_star_hi hC_1_lo hC_1_hi)"""
if target not in txt:
    raise RuntimeError("Target body of fichera_unified_binding_gap_ratio not found")
txt = txt.replace(
    "namespace Fichera\n",
    "namespace Fichera\naxiom tamper_illicit_axiom : ∀ {P : Prop}, P → P\n",
    1,
)
txt = txt.replace(target, repl, 1)
open(p, "w", encoding="utf-8", newline="\n").write(txt)
PY

(cd "${LEAN_WORK}" && lake build --wfail >/dev/null 2>&1)
LEAN_LIB_DIR="$(lean --print-libdir)"
export LEAN_PATH="${LEAN_WORK}/.lake/build/lib/lean:${LEAN_LIB_DIR}"

lean "${LEAN_WORK}/Fichera/AxiomAudit.lean" > "${TMPD}/t11_axioms.txt" 2>&1
if ! grep -q "tamper_illicit_axiom" "${TMPD}/t11_axioms.txt"; then
  echo "FAIL [T11a]: AxiomAudit.lean did not report tamper_illicit_axiom!" >&2
  exit 1
fi
# Strict allowlist check must reject the tampered axiom output
expect_fail "T11a_allowlist_reject" "${PY_B}" - "${TMPD}/t11_axioms.txt" <<'PY'
import re, sys
ok_re = re.compile(r"^'[^']+' (does not depend on any axioms|depends on axioms: \[propext\])$")
for ln in open(sys.argv[1], "r", encoding="utf-8"):
    ln = ln.strip()
    if ln and not ok_re.match(ln):
        sys.exit(1)
sys.exit(0)
PY

(cd "${LEAN_WORK}" && leanexport Fichera -- Fichera.fichera_unified_binding_gap_ratio > "${TMPD}/t11_export.ndjson")
cat > "${TMPD}/t11_nanoda.json" <<EOF
{
  "export_file_path": "${TMPD}/t11_export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF
expect_fail "T11b_nanoda_illicit_axiom" nanoda_bin "${TMPD}/t11_nanoda.json"
echo "PASS T11: AxiomAudit and nanoda_bin (permitted=[propext]) rejected illicit axiom injection"

# ---------------------------------------------------------------------------
# T12: Non-Empty Binary FMA Audit (ARM64 scalar/vector + x86 AVX FMA) + self-test
# ---------------------------------------------------------------------------
"${PY_B}" - <<'PY'
import re
insn_re = re.compile(r'^\s*[0-9a-fA-F]+:\s')
fma_re = re.compile(
    r'(?:^|[^A-Za-z0-9_])(fmadd|fmsub|fnmadd|fnmsub|fmla|fmls|fmlal2?|fmlsl2?|'
    r'v?f[nm]{1,2}(?:add|sub|addsub|subadd)[0-9]{0,3}[a-z]{0,3})(?:[^A-Za-z0-9_]|$)',
    re.IGNORECASE,
)
must_catch = [
    "10000100: 1f420c20 fmadd d0, d1, d2, d3",
    "10000104: 4e62cc20 fmla v0.2d, v1.2d, v2.2d",
    "10000108: 4ee2cc20 fmls v0.2d, v1.2d, v2.2d",
    "1000010c: 0e22ec20 fmlal v0.4s, v1.4h, v2.4h",
    "10000110: c4e2e999 vfmadd132sd xmm0, xmm1, xmm2",
    "10000114: c4e2e9bd vfnmadd231pd ymm0, ymm1, ymm2",
]
must_allow = [
    "10000118: 1e622820 fadd d0, d1, d2",
    "1000011c: 1e623820 fsub d0, d1, d2",
    "10000120: 1e620820 fmul d0, d1, d2",
]
for ln in must_catch:
    if not (insn_re.match(ln) and fma_re.search(ln)):
        raise RuntimeError(f"FMA detector failed to catch: {ln}")
for ln in must_allow:
    if fma_re.search(ln):
        raise RuntimeError(f"FMA detector false-positived on: {ln}")
PY

for bname in verify_a verify_sa ldl_b ldl_sb; do
  asm_file="${TMPD}/${bname}.asm"
  objdump -d "${BIN_DIR}/${bname}" > "${asm_file}"
  if [[ ! -s "${asm_file}" ]]; then
    echo "FAIL [T12]: Empty disassembly for ${bname}!" >&2
    exit 1
  fi
  counts="$("${PY_B}" - "${asm_file}" <<'PY'
import re, sys
insn_re = re.compile(r'^\s*[0-9a-fA-F]+:\s')
fma_re = re.compile(
    r'(?:^|[^A-Za-z0-9_])(fmadd|fmsub|fnmadd|fnmsub|fmla|fmls|fmlal2?|fmlsl2?|'
    r'v?f[nm]{1,2}(?:add|sub|addsub|subadd)[0-9]{0,3}[a-z]{0,3})(?:[^A-Za-z0-9_]|$)',
    re.IGNORECASE,
)
n_insn = 0
n_fma = 0
with open(sys.argv[1], "r", encoding="utf-8", errors="ignore") as f:
    for ln in f:
        if insn_re.match(ln):
            n_insn += 1
            if fma_re.search(ln):
                n_fma += 1
print(f"{n_insn} {n_fma}")
PY
)"
  n_insn="${counts%% *}"
  fma_count="${counts##* }"
  if [[ "${n_insn}" -lt 100 ]]; then
    echo "FAIL [T12]: Decoded instruction count for ${bname} unexpectedly tiny (${n_insn})!" >&2
    exit 1
  fi
  if [[ "${fma_count}" -ne 0 ]]; then
    echo "FAIL [T12]: ${bname} contains ${fma_count} FMA instructions!" >&2
    exit 1
  fi
done
# Positive long-stream FMA control: 1 early fmadd followed by 100,000 fadd instructions
# (Guards against SIGPIPE/early-exit false negatives in BOTH verify_all.sh and T12.)
CC_BIN="${CC:-/usr/bin/clang}"
FMA_CTRL_OBJ="${TMPD}/fma_ctrl_100k.o"
if [[ "$(uname -m)" == "arm64" || "$(uname -m)" == "aarch64" ]] && command -v "${CC_BIN}" >/dev/null 2>&1; then
  cat > "${TMPD}/fma_ctrl_100k.s" <<'ASM'
.text
.globl _fma_ctrl_probe
_fma_ctrl_probe:
  fmadd d0, d1, d2, d3
.rept 100000
  fadd d0, d1, d2
.endr
  ret
ASM
  "${CC_BIN}" -c "${TMPD}/fma_ctrl_100k.s" -o "${FMA_CTRL_OBJ}"
  objdump -d "${FMA_CTRL_OBJ}" > "${TMPD}/fma_ctrl_100k.asm"
  ctrl_counts="$("${PY_B}" - "${TMPD}/fma_ctrl_100k.asm" <<'PY'
import re, sys
insn_re = re.compile(r'^\s*[0-9a-fA-F]+:\s')
fma_re = re.compile(
    r'(?:^|[^A-Za-z0-9_])(fmadd|fmsub|fnmadd|fnmsub|fmla|fmls|fmlal2?|fmlsl2?|'
    r'v?f[nm]{1,2}(?:add|sub|addsub|subadd)[0-9]{0,3}[a-z]{0,3})(?:[^A-Za-z0-9_]|$)',
    re.IGNORECASE,
)
n_insn = 0
n_fma = 0
with open(sys.argv[1], "r", encoding="utf-8", errors="ignore") as f:
    for ln in f:
        if insn_re.match(ln):
            n_insn += 1
            if fma_re.search(ln):
                n_fma += 1
print(f"{n_insn} {n_fma}")
PY
)"
  ctrl_insn="${ctrl_counts%% *}"
  ctrl_fma="${ctrl_counts##* }"
  if [[ "${ctrl_insn}" -lt 100000 || "${ctrl_fma}" -ne 1 ]]; then
    echo "FAIL [T12_ctrl_py]: expected >=100000 insns & 1 FMA, got ${ctrl_counts}" >&2
    exit 1
  fi
  # Exercise the exact check_zero_fma helper from verify_all.sh on the 100,002-instruction object
  sed -n '/^check_zero_fma()/,/^}/p' "${ROOT_DIR}/verify_all.sh" > "${TMPD}/check_fma_helper.sh"
  expect_fail "T12_verify_all_100k_fma_ctrl" bash -euo pipefail -c "
    TMPD='${TMPD}'
    source '${TMPD}/check_fma_helper.sh'
    check_zero_fma '${FMA_CTRL_OBJ}' 'fma_ctrl_100k'
  "
else
  # Non-arm64 fallback: synthetic 100,002-line disassembly with early fmadd
  "${PY_B}" - "${TMPD}/fma_ctrl_100k.asm" <<'PY'
import sys
with open(sys.argv[1], "w", encoding="utf-8") as f:
    f.write("00000000: 1f420c20 fmadd d0, d1, d2, d3\n")
    for i in range(1, 100001):
        f.write(f"{4*i:08x}: 1e622820 fadd d0, d1, d2\n")
    f.write("00061a84: d65f03c0 ret\n")
PY
  expect_fail "T12_synth_100k_fma_ctrl" bash -euo pipefail -c '
    n_fma="$(grep -ciE "^[[:space:]]*[0-9a-fA-F]+:[[:space:]].*[^[:alnum:]_](fmadd|fmsub|fnmadd|fnmsub|fmla|fmls|fmlal2?|fmlsl2?|v?f[nm]{1,2}(add|sub|addsub|subadd)[0-9]{0,3}[a-z]{0,3})([^[:alnum:]_]|$)" "$1")"
    [[ "${n_fma}" -eq 0 ]]
  ' _ "${TMPD}/fma_ctrl_100k.asm"
fi
echo "PASS T12: Non-empty decoded instructions (>=100), ARM64/x86 + 100k-insn compiled FMA self-test (both T12 & verify_all.sh), and exact 0 FMA across verify_a, verify_sa, ldl_b, ldl_sb"

# ---------------------------------------------------------------------------
# T13: Zero ast.Assert Audit Across All 5 Python Files
# ---------------------------------------------------------------------------
"${PY_B}" - "${ROOT_DIR}" <<'PY'
import ast, pathlib, sys
root = pathlib.Path(sys.argv[1])
targets = [
    root / "b/verify_b.py",
    root / "gen/gen_lbend_2d.py",
    root / "gen/gen_thmb_3d_p3.py",
    root / "gen/gen_cross_2d.py",
    root / "gen/gen_cross_3d_p3.py",
]
for p in targets:
    if not p.is_file():
        raise RuntimeError(f"Missing Python file: {p}")
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    n = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    if n != 0:
        raise RuntimeError(f"{p} contains {n} ast.Assert nodes")
PY
echo "PASS T13: Exact 0 ast.Assert nodes across b/verify_b.py and all 4 gen/*.py files"

# ---------------------------------------------------------------------------
# T14: Sanitizer & Cross-Build Determinism (A==SA, B==SB incl. LDL^T logs)
# ---------------------------------------------------------------------------
"${BIN_DIR}/verify_a"  --quick --dir "${ROOT_DIR}" > "${TMPD}/quick_a.out"
"${BIN_DIR}/verify_sa" --quick --dir "${ROOT_DIR}" > "${TMPD}/quick_sa.out"
diff -u "${TMPD}/quick_a.out" "${TMPD}/quick_sa.out"

"${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${ROOT_DIR}" \
  --exe "${BIN_DIR}/ldl_b"  --ldl-log "${TMPD}/ldl_b_q.log"  > "${TMPD}/quick_b.out"
"${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${ROOT_DIR}" \
  --exe "${BIN_DIR}/ldl_sb" --ldl-log "${TMPD}/ldl_sb_q.log" > "${TMPD}/quick_sb.out"
diff -u "${TMPD}/quick_b.out" "${TMPD}/quick_sb.out"
diff -u "${TMPD}/ldl_b_q.log" "${TMPD}/ldl_sb_q.log"
echo "PASS T14: Byte-identical cross-build determinism (A==SA and B==SB stdout & LDL^T logs)"

# ---------------------------------------------------------------------------
# T15: Negative-Control Witness Integrity (14 negative controls + odd/DN flips)
# ---------------------------------------------------------------------------
"${PY_B}" - "${ROOT_DIR}/data/claims.tsv" <<'PY'
import sys
expected_nc = {
    "nc_triv_R2_d05_n12_s90",
    "nc_triv_R2_d05_n12_s115",
    "nc_odd_R2_d05_n12_s104",
    "nc_triv_R25_d05_n12_s90",
    "nc_triv_R25_d05_n12_s116",
    "nc_odd_R25_d05_n12_s104",
    "cross_nc_nnn_triv_R2_d05_n10_s70",
    "cross_nc_nnn_triv_R2_d05_n10_s138",
    "cross_nc_nnn_odd_R2_d05_n10_s120",
    "cross_nc_dnn_R2_d05_n10_s115",
    "cross_nc_nnn_triv_R25_d05_n10_s70",
    "cross_nc_nnn_triv_R25_d05_n10_s120",
    "cross_nc_nnn_odd_R25_d05_n10_s110",
    "cross_nc_dnn_R25_d05_n10_s110",
}
found = set()
for ln in open(sys.argv[1], "r", encoding="utf-8"):
    if not ln.strip() or ln.startswith("#"):
        continue
    key = ln.split("\t")[0]
    if key in expected_nc:
        found.add(key)
if found != expected_nc:
    raise RuntimeError(f"Missing negative controls: {sorted(expected_nc - found)}")
PY

D15A="$(make_case_dir t15a)"
replace_exact "${D15A}/data/claims.tsv" \
  "$(printf '2d_odd_L2_n16_s10\tinertia\t0\t0')" \
  "$(printf '2d_odd_L2_n16_s10\tinertia\t1\t0')"
expect_fail "T15a_a_flip_2d_odd" "${BIN_DIR}/verify_a" --quick --dir "${D15A}"
expect_fail "T15b_b_flip_2d_odd" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D15A}" --exe "${BIN_DIR}/ldl_b"

D15B="$(make_case_dir t15b)"
replace_exact "${D15B}/data/claims.tsv" \
  "$(printf 'cross_2d_dn_L2_n16_s10\tinertia\t0\t0')" \
  "$(printf 'cross_2d_dn_L2_n16_s10\tinertia\t1\t0')"
expect_fail "T15c_a_flip_cross_2d_dn" "${BIN_DIR}/verify_a" --quick --dir "${D15B}"
expect_fail "T15d_b_flip_cross_2d_dn" "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --order bfs_nd --dir "${D15B}" --exe "${BIN_DIR}/ldl_b"
echo "PASS T15: All 14 inertia negative controls present and both A & B rejected 2D odd/DN flips"

echo ""
echo "TAMPER_SUITE_ALL_15_PASS"
