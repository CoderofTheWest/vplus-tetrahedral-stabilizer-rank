# Tetrahedral Interpolation for Parity-Even Qutrit Stabilizer Rank Below 0.3993, Pure-Product Closure of the Norrell Bound, and a Pair-Code Obstruction

- **Author:** Chris Hunt (Independent researcher)
- **Date:** 25 December 2026 (*Preprint, not peer reviewed*)
- **DOI:** `10.5281/zenodo.25641975` (https://doi.org/10.5281/zenodo.25641975)
- **Lean Toolchain:** `leanprover/lean4:v4.29.1` (50 `.lean` files, 20,801 lines, 3,365 build jobs, zero warnings, zero `sorry`, zero `native_decide`)
- **Licensing:** Dual-licensed — CC-BY-4.0 (PDF, LaTeX source, figures, documentation, receipts) and MIT (Lean 4 proofs, Python scripts, JSON certificates); see `LICENSE`.

---

## Headline Results & Exact Verification Boundary

| Result | Scope & Target | Base-3 Exponent | Base-2 Exponent | Verification Status |
|---|---|---:|---:|---|
| **Theorem 1A** (RS-Pairs) | $\operatorname{Sym}^n(V_+)$ & $\lvert H_3\rangle$ ($D_n$ pure-product) | **$< 0.3993$** | $< 0.632876$ | **Unconditional Lean 4.29.1** (316 boxes; $p_N$ from Thm. 3) |
| **Theorem 2A** (Pure 1-Pool) | $\operatorname{Sym}^n(V_+)$ & $\lvert H_3\rangle$ (zero Lemma 12) | **$< 0.3998$** | $< 0.633669$ | **Unconditional Lean 4.29.1** (267 boxes; $p_N$ from Thm. 3) |
| **Theorem 1B** (RS-Pairs) | $\operatorname{Sym}^n(V_+)$ & $\lvert H_3\rangle$ (standalone) | **$< 0.4061$** | $< 0.643654$ | **Lean 4.29.1 conditional on `HuntR2Rung1Hyp`** (276 boxes; $p_N = 0.401531$ from `doi:10.5281/zenodo.25018720`) |
| **Theorem 2B** (Pure 1-Pool) | $\operatorname{Sym}^n(V_+)$ & $\lvert H_3\rangle$ (standalone, zero Lemma 12) | **$< 0.4062$** | $< 0.643812$ | **Lean 4.29.1 conditional on `HuntR2Rung1Hyp`** (245 boxes) |
| **Theorem 3** (Tang Prop. 6 $D_n$) | Qutrit Norrell $\lvert N_{\mathrm{std}}\rangle^{\otimes n}$ (all $n$) | **$< 0.389887$** | $< 0.617956$ | **Unconditional Lean 4.29.1** ($\chi_{D_n} \le 8\, y_0^{n/2}$, $y_0^3 = 3 y_0 + 6$) |
| **Theorem 4** (Pair-Code Obstruction) | Ternary linear seeds $C^\perp \le \mathbb{F}_3^d$ | $Z_{C^\perp}^{\mathrm{pair}}(y_0) \ge y_0^{2d}$ | --- | **Unconditional Lean 4.29.1** for 4A & 4B (all $d$) and 4C ($d \le 22$); exact-rational Python extends 4C to $d \in \{24, 28\}$ ($d \in \{23,25,26,27\}$ and $d \ge 29$ open) |

All 34 audited Lean 4.29.1 declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (see `receipts/lean_axioms_receipt.txt`).

---

## Archive Contents

1. **`vplus_tetrahedral_stabilizer_rank.pdf`** — 18-page camera-ready preprint PDF (compiled with zero warnings, zero undefined references, zero overfull boxes).
2. **`vplus-tetrahedral-stabilizer-rank-v1.0.0-latex-src.tar.gz`** — arXiv/Zenodo-ready LaTeX source bundle (`vplus_tetrahedral_stabilizer_rank.tex`, `references.bib`, prebuilt `vplus_tetrahedral_stabilizer_rank.bbl`, vector figures `figures/fig1..fig3.pdf`, and `make_figures.py`). Compiles cleanly under both `pdflatex+bibtex` and `tectonic`.
3. **`vplus-tetrahedral-stabilizer-rank-v1.0.0-code.tar.gz`** — Complete reproducible verification archive:
   - `vplus_tetrahedral_phase2_lean/` (all 50 `.lean` modules + `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`; excludes `.lake/` build cache)
   - `vplus_tetrahedral_phase1/` (self-contained proof spec, compact 1,104-box certificate JSON, 22-length exact-rational Farkas dual JSON, standalone Python verifiers, and end-to-end mask tests)
   - `receipts/` (live Lean 4 `#print axioms` audit, 50-digit `mpmath.iv` receipt, zero-float Farkas receipt, end-to-end $\mathbb{C}^{6561}$ / $N=16$ mask test receipt, and `tectonic` build log)
   - `verify_bundle.py` (one-command local verification runner)
4. **`zenodo_metadata.json`**, **`CITATION.cff`**, **`LICENSE`**, **`SHA256SUMS`**, and **`FINAL-HUMAN-REVIEW-CHECKLIST.md`**.

---

## Quick Reproduction

After unpacking `vplus-tetrahedral-stabilizer-rank-v1.0.0-code.tar.gz`:

```bash
# 1. Verify standalone zero-float Farkas duals (stdlib only, ~2.1s)
python3 vplus_tetrahedral_phase1/verify_pair_code_duals_standalone.py

# 2. Verify all 4 compact 50-digit interval certificates (1,104 boxes, requires mpmath, ~8.4s)
python3 vplus_tetrahedral_phase1/verify_vplus_compact_standalone.py

# 3. Run end-to-end N=8 (C^6561) & N=16 Boolean-mask + Lagrange tests (requires numpy)
python3 vplus_tetrahedral_phase1/test_mask_end_to_end.py

# 4. Rebuild & axiom-audit the Lean 4.29.1 pure-kernel library (requires elan / lake)
cd vplus_tetrahedral_phase2_lean
lake build
```

Or run `python3 verify_bundle.py` (add `--lean` to also run `lake build` and `#print axioms`).

---

## Explicit Credit & AI Disclosure

- Builds directly on **Tang, Zhu, Bai, and Wang** (`arXiv:2612.26983v1`, 16 December 2026) for projective-line interpolation, Boolean-layer derivative recovery, and the qutrit Norrell pair-code Fourier recursion (Prop. 6), and on **Labib & Russo** (`arXiv:2605.28586v1`, `unitaryfoundation/stabrank`), **Pullagurla** (`doi:10.5281/zenodo.24829791`), and **Hunt** (`doi:10.5281/zenodo.24994447`, `doi:10.5281/zenodo.25018720`).
- Produced with AI assistance under a human-directed verification workflow on local CPU hardware. Every formal claim reported as Lean-verified was independently checked by the Lean 4.29.1 kernel.
