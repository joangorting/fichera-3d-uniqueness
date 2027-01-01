# `fichera-3d-uniqueness` v1.0.0

**Bound-State Uniqueness, Critical Inverse-Square Stability, and Certified Spectral Enclosures for the Three-Dimensional Dirichlet Fichera Layer and Cross**

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))

---

## Main Results

This archive settles **both** three-dimensional cases of the bound-state uniqueness conjecture of Bakharev and Nazarov (2021, *J. Funct. Anal.* 281:109071, Remark 1) for the Dirichlet Laplacian on:

- the canonical unit-width **3D Fichera Layer** $\Lambda = \{x \in \mathbb{R}^3 : -1 < \min(x_1, x_2, x_3) < 0\}$ (width-2 counterpart $\Theta_1^3 = 2\Lambda + (1,1,1)$), and
- the canonical unit-width **3D Fichera Cross** $\Gamma_3 = \{x \in \mathbb{R}^3 : \min(|x_1|, |x_2|, |x_3|) < 1/2\}$ (width-2 counterpart $X = \Theta_2^3 = 2\Gamma_3$),

via **two completely independent methodologies** — a purely analytic one-scalar-trace proof (Part I) and a self-contained dual-verifier computer-assisted proof with certified two-sided enclosures and localized core stability (Part II) — backed by a pure `import Init` Lean 4.36.0 3-kernel formalization bridge.

### Summary of Certified Spectral Enclosures (Unit-Width & Exact $\frac{1}{4}\times$ Width-2 Scaling)

| Spectral Quantity | Canonical Unit-Width (`data/claims.tsv`) | Width-2 ($\frac{1}{4}\times$, Bakharev–Nazarov) |
| --- | :---: | :---: |
| 2D L-bend threshold $\lambda_*^{\mathrm{layer}}$ | $[9.17003220,\, 9.17005250]$ | $[2.292508050,\, 2.292513125]$ |
| 3D Layer ground state $\lambda_1(\Lambda)$ | $[8.91129100,\, 8.91393762]$ | $[2.227822750,\, 2.228484405]$ |
| 3D Layer binding gap $\Delta_{\mathrm{layer}}$ | $[0.25609458,\, 0.25876150]$ ($> 0.256$) | $[0.064023645,\, 0.064690375]$ |
| 2D Cross threshold $\lambda_*^{\mathrm{cross}}$ | $[6.51005150,\, 6.51005500]$ | $[1.627512875,\, 1.627513750]$ |
| 3D Cross ground state $\lambda_1(\Gamma_3)$ | $[5.09542660,\, 5.09585860]$ | $[1.273856650,\, 1.273964650]$ |
| 3D Cross binding gap $\Delta_{\mathrm{cross}}$ | $[1.41419290,\, 1.41462840]$ ($> 1.414$) | $[0.353548225,\, 0.353657100]$ |
| Equal-width binding-gap ratio $\Delta_{\mathrm{cross}} / \Delta_{\mathrm{layer}}$ | $(5.4652,\, 5.5239)$ | $(5.4652,\, 5.5239)$ |

### Additional Main Theorems Established in `paper/main.pdf`
1. **Purely Analytic Critical Inverse-Square Stability & Threshold Exclusion (Theorem 1.1):** For $B=8$ and any measurable (possibly nonsymmetric) potential $0 \le V \le W_8 = \frac{1}{4(8+r)^2}$, $\#\sigma_{\mathrm{d}}(H - V) = 1$, there is no nonzero bounded or $L^2$ weak threshold solution at $\mu$ (even under $\int_{|x|<R}|u|^2 = O(R^2)$), and $1/4$ is sharp.
2. **Weighted Reduced-Resolvent Bound & Strict Cross Monotonicity (Theorem 1.2):** On $g_1^\perp$, $Q_H(u) - \mu\|u\|^2 \ge \int (4(8+r)^2 + d_*^{-1})^{-1}|u|^2$, and on $X$ the ground state satisfies $\partial_j g_1(x) < 0$ for $x_j > 0$.
3. **Supercritical Leading-Order Accumulation Law (Theorem 1.3):** For $c > 1/4$, $N(\varepsilon) = \frac{m_*}{2\pi}\sqrt{c - 1/4}\,|\log\varepsilon| + O(\log|\log\varepsilon|)$ ($m_* = 3$ Layer, $m_* = 6$ Cross).
4. **Bounded-Truncation Second Level & Cluster Asymptotics (Theorem 1.4):** $\lambda_2^{\mathrm{E}}(T) \ge \mu + \frac{1}{8(8+T)^2}$ for $T \ge 6$ ($\frac{1}{4(8+T)^2}$ for $T \ge 3$ in the Layer) and $\lambda_{1+(j-1)m_*+i}^{\mathrm{E}}(T) = \mu + \omega_{j,\mathrm{E}}^2/T^2 + O_j((\log^2 T)/T^3)$.
5. **Localized Core Stability on the Layer (Theorem 1.7):** On $\Lambda_2$, $\lambda_2^{\mathrm{N}}(\Lambda_2) > 9.36457$, and any measurable $0 \le V \le 0.19$ supported on $\Lambda_2$ preserves $\#\sigma_{\mathrm{d}}(-\Delta_\Lambda^D - V) = 1$.

**Scope Boundary:** This archive settles both three-dimensional cases (Layer and Cross) and makes no claim regarding embedded eigenvalues above threshold, complex resonance-free strips, or dimensions $n \ge 4$.

---

## Archive Structure

| Path | Description |
| --- | --- |
| `a/` | **Verifier A / SA:** Pure C++20 standalone interval verifier (zero Python, permanent `FE_UPWARD`, exact `BigRat`, up-looking Davis `LDL^T`, 3-axis 40th-percentile GND, dual Layer + Cross + 1-trace + core-stability certification). |
| `b/` | **Verifier B / SB:** Independent 169-bit `flint.arb` + `fmpq_mat` + left-looking $U = LD$ C++20 interval verifier (`bfs_nd` ordering with deterministic pure-topological `voronoi_nd` fallback, full 37/37 dual-geometry cross-verification, zero `ast.Assert`). |
| `data/claims.tsv` | All `37` canonical outward-rounded interval and exact inertia claims (`14` Layer + `22` Cross + `binding_gap_ratio`), verified fail-closed by both `A/SA` and `B/SB`. |
| `witness/` | Four compact self-verified binary witnesses (`lbend_2d.bin` 2.79 MiB, `thmb_3d.bin` 7.88 MiB, `cross_2d.bin` 2.35 MiB, `cross_3d.bin` 5.22 MiB; total `18.24 MiB`). |
| `gen/` | Optional witness generation scripts (`gen_lbend_2d.py`, `gen_thmb_3d_p3.py`, `gen_cross_2d.py`, `gen_cross_3d_p3.py`, verified `0` `ast.Assert`). Produce valid verifiable witnesses inside the canonical enclosures (not byte-identical to shipped binaries due to iterative eigensolver starting vectors); certification relies solely on the shipped `witness/*.bin` files and independent verifiers `a/` and `b/`. |
| `lean/` | Pure `import Init` Lean 4.36.0 library (`6,957` lines across 7 submodules + root + `AxiomAudit.lean`, zero Mathlib, zero external deps, axioms $\subseteq \{\texttt{propext}\}$ across every public and private declaration), formally verifying the exact rational arithmetic, constructive 2-plane obstruction, all four one-trace rows and odd margin, dual-geometry Riccati/CR bounds, localized core stability, $S_3$ and $C_2^3 \rtimes S_3$ group-algebra and conditional index reductions, Goerisch–Temple algebra, and binding-gap ratio plus all six width-2 conversions with elementary brackets, form-domain identifications, and PDE/min–max/witness inputs declared explicitly as hypotheses. |
| `audit/kernels.sh` | 3-kernel / 4-invocation Lean audit (`lake build --wfail`, `leanchecker --fresh`, `#print axioms`, `nanoda_bin` with `permitted_axioms = ["propext"]`, `con-ron --verified --jobs=2`). |
| `audit/tamper_suite.sh` | Expanded 15-scenario hostile semantic tamper suite (`T1`–`T15`) verifying fail-closed rejection across Verifier A, Verifier B, Lean 4, FMA disassembly, Python AST, sanitizer determinism, and negative controls. |
| `paper/` | Publication-grade 28-page unified manuscript (`main.tex` and deterministically compiled `main.pdf`). |
| `verify_all.sh` | One-command clean-room offline verification harness (safe on read-only trees). |
| `MANIFEST.sha256` | Deterministic SHA-256 manifest of every file in the release archive. |
| `CITATION.cff`, `LICENSE` | Machine-readable citation metadata and MIT / CC-BY-4.0 license terms. |

---

## One-Command Offline Verification

From any read-only extracted copy of this archive (all temporary build artifacts are written to a private `mktemp -d` work directory):

```bash
./verify_all.sh
```

Options:
- `./verify_all.sh --full-sb` — additionally runs the full ASan/UBSan Verifier SB sweep and verifies byte-identical full stdout and `LDL^T` logs against Verifier B.
- `./verify_all.sh --skip-manifest` — skips the initial `shasum -a 256 -c MANIFEST.sha256` check.

### Requirements for Full Offline Replay
- C++20 compiler (`/usr/bin/clang++` or `CXX=...`), `objdump`, `shasum`
- Offline Python 3.12 with `python-flint==0.9.0` and `numpy==2.6.0` (auto-provisioned offline via `uv` if cached, or supplied via `FICHERA_PYTHON=/path/to/python`)
- Lean `4.36.0` toolchain with `lake`, `leanchecker`, `leanexport`, `nanoda_bin`, and `con-ron` (override via `LEAN_TOOLCHAIN_BIN=/path/to/bin`)
- `tectonic` (cached bundle), `pdfinfo`, `pdftotext`
- Optional witness regeneration (`gen/*.py` only; not required by `./verify_all.sh`): additionally requires `scipy`

---

## License

Code, verification scripts, and Lean 4 formalizations are licensed under the **MIT License** (see `LICENSE`). The scholarly manuscript (`paper/main.tex`, `paper/main.pdf`) is additionally available under **CC-BY-4.0**.
