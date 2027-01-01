#!/usr/bin/env bash
set -euo pipefail

# One-Command Clean-Room Offline Verification Harness for
# fichera-3d-uniqueness v1.0.0 (Unified 3D Fichera Layer & Cross).
# Runs cleanly from any read-only directory; writes all temporary build artifacts
# into a private mktemp -d workdir and never mutates the release tree.

export OMP_NUM_THREADS=2
export OPENBLAS_NUM_THREADS=2
export VECLIB_MAXIMUM_THREADS=2
export MKL_NUM_THREADS=2
export LEAN_NUM_THREADS=2
export RAYON_NUM_THREADS=2

SKIP_MANIFEST=0
FULL_SB=0

for arg in "$@"; do
  case "${arg}" in
    --skip-manifest) SKIP_MANIFEST=1 ;;
    --full-sb)       FULL_SB=1 ;;
    -h|--help)
      echo "Usage: $0 [--skip-manifest] [--full-sb]"
      exit 0
      ;;
    *)
      echo "Unknown option: ${arg}" >&2
      exit 2
      ;;
  esac
done

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPD="$(mktemp -d "${TMPDIR:-/tmp}/fichera_verify.XXXXXX")"
export TMPDIR="${TMPD}"
trap 'chmod -R u+w "${TMPD}" 2>/dev/null || true; rm -rf "${TMPD}"' EXIT
cd "${TMPD}"

CXX="${CXX:-/usr/bin/clang++}"
COMMON_FLAGS=(-std=c++20 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -frounding-math)
OPT_FLAGS=(-O3 -ftrapv)
SAN_FLAGS=(-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)

check_zero_fma() {
  local bin_path="$1"
  local bname="$2"
  local asm_file="${TMPD}/${bname}.asm"
  if ! objdump -d "${bin_path}" > "${asm_file}"; then
    echo "FATAL: objdump failed for ${bname}!" >&2
    exit 1
  fi
  if [[ ! -s "${asm_file}" ]]; then
    echo "FATAL: objdump produced empty disassembly for ${bname}!" >&2
    exit 1
  fi
  local n_insn=0
  local rc_insn=0
  n_insn="$(grep -cE '^[[:space:]]*[0-9a-fA-F]+:[[:space:]]' "${asm_file}")" || rc_insn=$?
  if [[ "${rc_insn}" -gt 1 ]]; then
    echo "FATAL: Instruction count scan failed (exit ${rc_insn}) for ${bname}!" >&2
    exit 1
  fi
  if [[ "${n_insn}" -lt 100 ]]; then
    echo "FATAL: Decoded instruction count for ${bname} too small (${n_insn} instructions)!" >&2
    exit 1
  fi
  # Catch ALL ARM64 scalar/vector FMA (fmadd, fmsub, fnmadd, fnmsub, fmla, fmls, fmlal, fmlsl, fmlal2, fmlsl2)
  # AND ALL x86/AVX numbered FMA mnemonics (v?fmadd*, v?fmsub*, v?fnmadd*, v?fnmsub*, v?fmaddsub*, v?fmsubadd*).
  # Single-pass scan directly on the saved disassembly file (no pipe, zero SIGPIPE risk).
  local n_fma=0
  local rc_fma=0
  n_fma="$(grep -ciE '^[[:space:]]*[0-9a-fA-F]+:[[:space:]].*[^[:alnum:]_](fmadd|fmsub|fnmadd|fnmsub|fmla|fmls|fmlal2?|fmlsl2?|v?f[nm]{1,2}(add|sub|addsub|subadd)[0-9]{0,3}[a-z]{0,3})([^[:alnum:]_]|$)' "${asm_file}")" || rc_fma=$?
  if [[ "${rc_fma}" -gt 1 ]]; then
    echo "FATAL: FMA disassembly scan failed (exit ${rc_fma}) for ${bname}!" >&2
    exit 1
  fi
  if [[ "${rc_fma}" -eq 0 || "${n_fma}" -ne 0 ]]; then
    echo "FATAL: ${bname} contains ${n_fma} forbidden FMA instructions!" >&2
    exit 1
  fi
  echo "  FMA count (${bname}): 0 (verified across ${n_insn} decoded instructions)"
}

echo "=================================================================="
echo "fichera-3d-uniqueness v1.0.0 — Clean-Room Offline Audit"
echo "Root: ${ROOT_DIR}"
echo "Work: ${TMPD}"
echo "=================================================================="

# ---------------------------------------------------------------------------
# Stage 1: Manifest SHA-256 Integrity Check
# ---------------------------------------------------------------------------
echo ""
echo "=== [1/6] Manifest Integrity Check ==="
if [[ "${SKIP_MANIFEST}" -eq 1 ]]; then
  echo "SKIPPED (--skip-manifest)"
else
  (cd "${ROOT_DIR}" && shasum -a 256 -c MANIFEST.sha256)
  echo "MANIFEST_CHECK PASS"
fi

# ---------------------------------------------------------------------------
# Stage 2: Verifier A & SA (Pure C++20, Zero Python)
# ---------------------------------------------------------------------------
echo ""
echo "=== [2/6] Verifier A & SA (Pure C++20, 0 FMA, Byte-Identical Determinism) ==="
BIN_DIR="${TMPD}/bin"
mkdir -p "${BIN_DIR}"

"${CXX}" "${COMMON_FLAGS[@]}" "${OPT_FLAGS[@]}" "${ROOT_DIR}/a/main.cpp" -o "${BIN_DIR}/verify_a"
"${CXX}" "${COMMON_FLAGS[@]}" "${SAN_FLAGS[@]}" "${ROOT_DIR}/a/main.cpp" -o "${BIN_DIR}/verify_sa"

check_zero_fma "${BIN_DIR}/verify_a"  "verify_a"
check_zero_fma "${BIN_DIR}/verify_sa" "verify_sa"

"${BIN_DIR}/verify_a"  --timing --dir "${ROOT_DIR}" > "${TMPD}/out_a.txt"
cat "${TMPD}/out_a.txt"
grep -q "^CLAIMS_VERIFIED_COUNT 37/37$" "${TMPD}/out_a.txt"
grep -q "^CLAIMS_CHECK PASS$" "${TMPD}/out_a.txt"

"${BIN_DIR}/verify_sa" --timing --dir "${ROOT_DIR}" > "${TMPD}/out_sa.txt"
diff -u "${TMPD}/out_a.txt" "${TMPD}/out_sa.txt"
echo "VERIFIER_A_AND_SA PASS (byte-identical full runs)"

# ---------------------------------------------------------------------------
# Stage 3: Verifier B & SB (169-bit flint.arb + Left-Looking C++20 LDL^T)
# ---------------------------------------------------------------------------
echo ""
echo "=== [3/6] Verifier B & SB (169-bit flint.arb + Left-Looking LDL^T, 0 FMA) ==="
"${CXX}" "${COMMON_FLAGS[@]}" "${OPT_FLAGS[@]}" "${ROOT_DIR}/b/ldl_b.cpp" -o "${BIN_DIR}/ldl_b"
"${CXX}" "${COMMON_FLAGS[@]}" "${SAN_FLAGS[@]}" "${ROOT_DIR}/b/ldl_b.cpp" -o "${BIN_DIR}/ldl_sb"

check_zero_fma "${BIN_DIR}/ldl_b"  "ldl_b"
check_zero_fma "${BIN_DIR}/ldl_sb" "ldl_sb"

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

"${PY_B}" "${ROOT_DIR}/b/verify_b.py" --dir "${ROOT_DIR}" --exe "${BIN_DIR}/ldl_b" \
  --order bfs_nd --ldl-log "${TMPD}/ldl_b.log" --timing > "${TMPD}/out_b.txt"
cat "${TMPD}/out_b.txt"
grep -q "^CLAIMS_VERIFIED_COUNT 37/37$" "${TMPD}/out_b.txt"
grep -q "^CLAIMS_CHECK PASS$" "${TMPD}/out_b.txt"

if [[ "${FULL_SB}" -eq 1 ]]; then
  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --dir "${ROOT_DIR}" --exe "${BIN_DIR}/ldl_sb" \
    --order bfs_nd --ldl-log "${TMPD}/ldl_sb.log" --timing > "${TMPD}/out_sb.txt"
  diff -u "${TMPD}/out_b.txt" "${TMPD}/out_sb.txt"
  diff -u "${TMPD}/ldl_b.log" "${TMPD}/ldl_sb.log"
  echo "VERIFIER_B_AND_SB PASS (byte-identical full runs)"
else
  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --dir "${ROOT_DIR}" --exe "${BIN_DIR}/ldl_b" \
    --order bfs_nd --ldl-log "${TMPD}/ldl_b_q.log" > "${TMPD}/out_b_q.txt"
  "${PY_B}" "${ROOT_DIR}/b/verify_b.py" --quick --dir "${ROOT_DIR}" --exe "${BIN_DIR}/ldl_sb" \
    --order bfs_nd --ldl-log "${TMPD}/ldl_sb_q.log" > "${TMPD}/out_sb_q.txt"
  diff -u "${TMPD}/out_b_q.txt" "${TMPD}/out_sb_q.txt"
  diff -u "${TMPD}/ldl_b_q.log" "${TMPD}/ldl_sb_q.log"
  echo "VERIFIER_B_AND_SB PASS (full B + byte-identical sanitized SB quick check incl. LDL^T logs)"
fi

# ---------------------------------------------------------------------------
# Stage 4: Pure Lean 4.36.0 3-Kernel / 4-Invocation Audit
# ---------------------------------------------------------------------------
echo ""
echo "=== [4/6] Pure Lean 4.36.0 3-Kernel / 4-Invocation Audit ==="
LEAN_STAGE="${TMPD}/lean_stage"
mkdir -p "${LEAN_STAGE}/audit"
cp -R "${ROOT_DIR}/lean" "${LEAN_STAGE}/lean"
cp "${ROOT_DIR}/audit/kernels.sh" "${LEAN_STAGE}/audit/kernels.sh"
chmod -R u+w "${LEAN_STAGE}"
chmod +x "${LEAN_STAGE}/audit/kernels.sh"
"${LEAN_STAGE}/audit/kernels.sh"

# ---------------------------------------------------------------------------
# Stage 5: Expanded 15-Scenario Hostile Semantic Tamper Suite
# ---------------------------------------------------------------------------
echo ""
echo "=== [5/6] Hostile Semantic Tamper Suite (15 Scenarios) ==="
FICHERA_PYTHON="${PY_B}" \
FICHERA_BIN_DIR="${BIN_DIR}" \
FICHERA_LEAN_BUILD_DIR="${LEAN_STAGE}/lean" \
  bash "${ROOT_DIR}/audit/tamper_suite.sh"

# ---------------------------------------------------------------------------
# Stage 6: Deterministic Offline Scholarly Manuscript Check
# ---------------------------------------------------------------------------
echo ""
echo "=== [6/6] Deterministic Offline Scholarly Manuscript Build Check ==="
if ! command -v tectonic >/dev/null 2>&1; then
  echo "FATAL: Required tool 'tectonic' not found in PATH." >&2
  exit 1
fi
PAPER_TMP="${TMPD}/paper"
mkdir -p "${PAPER_TMP}"
cp "${ROOT_DIR}/paper/main.tex" "${PAPER_TMP}/main.tex"
chmod u+w "${PAPER_TMP}/main.tex"

SOURCE_DATE_EPOCH=1704067200 tectonic --only-cached -o "${PAPER_TMP}" "${PAPER_TMP}/main.tex"

SHA_REF="$(shasum -a 256 "${ROOT_DIR}/paper/main.pdf" | awk '{print $1}')"
SHA_NEW="$(shasum -a 256 "${PAPER_TMP}/main.pdf" | awk '{print $1}')"
echo "  Paper SHA-256: shipped=${SHA_REF}, rebuilt=${SHA_NEW}"
if [[ "${SHA_REF}" != "${SHA_NEW}" ]]; then
  echo "FATAL: Rebuilt PDF SHA-256 differs from shipped paper/main.pdf!" >&2
  exit 1
fi

if command -v pdfinfo >/dev/null 2>&1; then
  PAGES_REF="$(pdfinfo "${ROOT_DIR}/paper/main.pdf" | awk '/^Pages:/ {print $2}')"
  PAGES_NEW="$(pdfinfo "${PAPER_TMP}/main.pdf" | awk '/^Pages:/ {print $2}')"
  echo "  Paper pages: shipped=${PAGES_REF}, rebuilt=${PAGES_NEW}"
  if [[ -z "${PAGES_REF}" || "${PAGES_REF}" != "${PAGES_NEW}" ]]; then
    echo "FATAL: Rebuilt PDF page count (${PAGES_NEW}) != shipped (${PAGES_REF})!" >&2
    exit 1
  fi
else
  echo "  NOTE: 'pdfinfo' not installed; byte-identical SHA-256 parity already verified."
fi

if command -v pdftotext >/dev/null 2>&1; then
  pdftotext "${ROOT_DIR}/paper/main.pdf" "${TMPD}/ref_paper.txt"
  pdftotext "${PAPER_TMP}/main.pdf" "${TMPD}/new_paper.txt"
  diff -u "${TMPD}/ref_paper.txt" "${TMPD}/new_paper.txt"
  echo "PAPER_OFFLINE_BUILD PASS (byte-identical SHA-256, matching pages, exact pdftotext parity)"
else
  echo "PAPER_OFFLINE_BUILD PASS (byte-identical SHA-256; pdftotext not installed)"
fi

echo ""
echo "=================================================================="
echo "VERIFY_ALL_PASS"
echo "=================================================================="
