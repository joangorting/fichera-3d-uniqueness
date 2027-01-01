#!/usr/bin/env bash
set -euo pipefail

# Independent 3-Kernel / 4-Invocation Verification Audit for Fichera Lean 4.36.0 Proof Bridge
# 1. lake build --wfail          (Lean 4.36.0 C++ kernel, -DwarningAsError=true -DautoImplicit=false)
# 2. leanchecker --fresh         (Fresh environment replay on all 8 Fichera modules)
# 3. nanoda_bin                  (Independent Rust kernel, permitted_axioms = [propext], ALL public theorems)
# 4. con-ron --verified --jobs=2 (Independent formally-verified kernel, capped to 2 jobs, ALL public theorems)

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-2}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "${SCRIPT_DIR}/../lean" && pwd)"

TMPD="$(mktemp -d "${TMPDIR:-/tmp}/fichera_kernels.XXXXXX")"
export TMPDIR="${TMPD}"
trap 'chmod -R u+w "${TMPD}" 2>/dev/null || true; rm -rf "${TMPD}"' EXIT
cd "${TMPD}"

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

for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
  if ! command -v "${bin}" >/dev/null 2>&1; then
    echo "FATAL: Required tool '${bin}' not found in PATH (${TC_BIN})." >&2
    exit 3
  fi
done

echo "=== Toolchain ==="
lean --version

echo ""
echo "=== [1/4] lake build --wfail ==="
(cd "${LEAN_DIR}" && lake build --wfail)

LEAN_LIB_DIR="$(lean --print-libdir)"
export LEAN_PATH="${LEAN_DIR}/.lake/build/lib/lean:${LEAN_LIB_DIR}"

echo ""
echo "=== [2/4] leanchecker --fresh (all 8 Fichera modules) ==="
for mod in \
  Fichera.Rat \
  Fichera.TraceKernel \
  Fichera.OneTrace \
  Fichera.TwoDBridge \
  Fichera.TailRiccati \
  Fichera.SymmetryS3 \
  Fichera.MainTheorems \
  Fichera
do
  echo "  checking ${mod}..."
  leanchecker --fresh "${mod}"
done
echo "leanchecker --fresh: PASS"

echo ""
echo "=== Axiom Transparency Audit (Strict Allowlist + Full-Library Public & Private Scan) ==="

lean "${LEAN_DIR}/Fichera/AxiomAudit.lean" > "${TMPD}/axioms.txt" 2>&1
cat "${TMPD}/axioms.txt"

# Strict allowlist check on AxiomAudit.lean: EVERY non-empty line MUST report either
# zero axioms or strictly [propext].
while IFS= read -r line; do
  [[ -z "${line}" ]] && continue
  if [[ "${line}" =~ ^\'[^\']+\'\ does\ not\ depend\ on\ any\ axioms$ ]]; then
    continue
  elif [[ "${line}" =~ ^\'[^\']+\'\ depends\ on\ axioms:\ \[propext\]$ ]]; then
    continue
  else
    echo "FATAL: Unpermitted axiom or unexpected line in #print axioms output: ${line}" >&2
    exit 4
  fi
done < "${TMPD}/axioms.txt"

# Full-library scan over EVERY public and private Fichera.* declaration
PUB_LIST="${TMPD}/pub_theorems.txt"
cat > "${TMPD}/FullLibraryAudit.lean" <<LEAN
import Lean
import Fichera
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mut total := 0
  let mut zeroAx := 0
  let mut propextOnly := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut pubThms : Array Name := #[]
  for (name, ci) in env.constants.map₁.toList do
    let s := name.toString
    let isFichera := s.startsWith "Fichera." || (s.startsWith "_private." && (s.splitOn "Fichera.").length > 1)
    if isFichera then
      let axs ← collectAxioms name
      total := total + 1
      let unperm := axs.filter (fun a => a != \`propext)
      if !unperm.isEmpty then
        bad := bad.push (name, axs)
      else if axs.isEmpty then
        zeroAx := zeroAx + 1
      else
        propextOnly := propextOnly + 1
      if s.startsWith "Fichera." then
        match ci with
        | .thmInfo _ => pubThms := pubThms.push name
        | _ => pure ()
  IO.println s!"Full-library axiom audit: {total} declarations checked (zero-axiom={zeroAx}, propext-only={propextOnly}, unpermitted={bad.size})"
  for (n, axs) in bad do
    IO.println s!"  UNPERMITTED: {n} -> {axs}"
  if !bad.isEmpty then
    throwError "Unpermitted axiom detected in Fichera library!"
  let sorted := pubThms.toList.map Name.toString |>.mergeSort (· < ·)
  IO.FS.writeFile "${PUB_LIST}" (String.intercalate "\n" sorted ++ "\n")
LEAN

lean "${TMPD}/FullLibraryAudit.lean"
if [[ ! -s "${PUB_LIST}" ]]; then
  echo "FATAL: Public theorem list empty!" >&2
  exit 5
fi
echo "Axiom audit: PASS (strict allowlist across ALL public & private declarations: strictly {propext} or empty)"

echo ""
echo "=== Exporting NDJSON closure of ALL $(wc -l < "${PUB_LIST}" | tr -d ' ') public Fichera theorems ==="
EXPORT_FILE="${TMPD}/fichera_export.ndjson"
xargs leanexport Fichera -- < "${PUB_LIST}" > "${EXPORT_FILE}"

echo "Exported NDJSON size: $(wc -c < "${EXPORT_FILE}" | tr -d ' ') bytes, $(wc -l < "${EXPORT_FILE}" | tr -d ' ') lines"

echo ""
echo "=== [3/4] nanoda_bin (permitted_axioms = [propext], unpermitted_axiom_hard_error = true) ==="
cat > "${TMPD}/nanoda.json" <<EOF
{
  "export_file_path": "${EXPORT_FILE}",
  "use_stdin": false,
  "permitted_axioms": ["propext"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF
nanoda_bin "${TMPD}/nanoda.json" > "${TMPD}/nanoda.out" 2>&1
cat "${TMPD}/nanoda.out"
if grep -qi "pretty printer error" "${TMPD}/nanoda.out" || ! grep -q "with no errors" "${TMPD}/nanoda.out"; then
  echo "FATAL: nanoda_bin reported a typechecker or pretty-printer error!" >&2
  exit 6
fi

echo ""
echo "=== [4/4] con-ron --verified --jobs=2 ==="
con-ron --verified --jobs=2 "${EXPORT_FILE}"

echo ""
echo "ALL_4_INVOCATIONS_3_KERNELS_PASS"
