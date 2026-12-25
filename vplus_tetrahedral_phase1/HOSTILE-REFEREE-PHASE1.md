# Cold Hostile-Referee Audit Report — Phase 1 (Gates 1 & 2)

- **Audit Date:** 2026-12-25
- **Workspace:** `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/vplus_tetrahedral_phase1/`
- **Auditor Posture:** Adversarial *Physical Review A* / *QIP* / *ITP* referee attempting to falsify every quantifier, boundary, integrality claim, code check, and novelty attribution in Phase 1.

---

## 1. Executive Verdict Table (Per Claim)

| # | Claim | Verdict | Exact Rigorous Statement & Audit Notes |
|---|---|---|---|
| **0** | **Gate 1 Priority Kill Gate** (Dec 16–25, 2026) | **GO (CLEAR)** | Live queries across arXiv (`2612.26983` remains `v1`), `unitaryfoundation/stabrank` (latest commit `67074d60`, PRs #247–#250 checked), Zenodo, GitHub, and web found zero competing results on qutrit $|H_3\rangle < 0.418896$, $V_+$ projective-line interpolation, Tang Prop. 6 pure-product closure, or pair-code obstructions (`GATE1-PRIORITY-CHECK.md`). |
| **1** | **Overnight `< 0.3980` (combined) / `< 0.4045` (standalone)** in `probe_tang_prop6/certify_vplus_fast.py` | **FIXED -> RETRACTED** | **Genuine mathematical bug caught by Gate 2 audit:** fractional $k=1$ singletons ($\rho_1 \approx 0.2506$) were charged $\rho_1 x \ln q_S$ (violating Jensen's inequality on convex $z \mapsto q_S^z$), and continuous $c_k = k \rho_k$ were used in 1-pool shuffles without integer bit copies. **Do NOT claim `< 0.3980` or `< 0.4045`.** Replaced by rigorous Theorems 1A–2B below. |
| **2** | **Theorem 1A (Primary Combined):** $\gamma(H_3) \le \gamma_{\mathrm{prod}}(H_3) \le \gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+)) < \mathbf{0.3993}$ | **GO** | Exact-integer-copy pools (`k=1` w/o repl + `RS-pairs(1/2,7,6)` + 4-line AM-GM Lemma 12 + `c6=2, c14=2` + random-arity tail $K_{\max}=5000$), `p_N = 0.389886729` (Tang Prop. 6 + Thm. 3). **316** boxes in 50-digit `mpmath.iv`, zero gap on $(0, 1]$, verified standalone in `2.23 s`. Beats Tang Prop. 7 (`0.418896`) by **`-0.0196`**. |
| **3** | **Theorem 1B (Primary Standalone):** $\gamma(H_3) \le \gamma_{\mathrm{prod}}(H_3) \le \gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+)) < \mathbf{0.4061}$ | **GO** | Identical exact-integer-copy engine taking **only** Hunt's already Lean 4–verified Round 2 Rung 1 (`p_N = 0.401531`, Zenodo `10.5281/zenodo.25018720`), **zero dependence on Tang Prop. 6**. **276** boxes in 50-digit `mpmath.iv`, zero gap on $(0, 1]$, verified standalone in `2.17 s`. Beats Tang Prop. 7 by **`-0.0128`**. |
| **4** | **Theorems 2A & 2B (Zero-Lemma-12 Pure 1-Pool):** `< 0.3998` (Combined) & `< 0.4062` (Standalone) | **GO** | Pure 1-pool exact-integer shuffles (`c2=6, c6=2, c14=2`), **zero $(A, B)$ split and zero Lemma 12**. Still breaks `0.4000` on Combined! **267** & **245** boxes in 50-digit `mpmath.iv`, verified standalone in `1.66 s` & `1.74 s`. Ideal Phase 2 Lean 4 stepping stone. |
| **5** | **Theorem 3 (Tang Prop. 6 Pure-Product Closure):** $\gamma_N^{\mathrm{prod}} \le \frac{1}{2}\log_3 y_0 < 0.389886729$ strictly over 4-atom $D_n$ | **GO** | Verified verbatim against Tang Appendix H.1 and exact $\mathbb{Z}[\omega]$ `audit_and_sweep.py`: Fourier characters act only on $q_i = s_i^2 + t_i^2 \pmod 3$ (zero linear phase $b_i s_i$), $q(R^d(s,t)) \equiv 2^d(s^2+t^2) \pmod 3$ (zero $st$ cross-term), $R^d(0,0)=(0,0)$, and odd $|N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{2}}(\sqrt{3}u_1 - u_0)$ uses only $u_0, u_1 \in D_1$. 50-digit check confirms $\gamma_0 = 0.389886728063618\ldots < 0.389886729$ (gap `9.36e-10`). |
| **6** | **Theorem 4 (Ternary Pair-Code Obstruction):** Convex Reduction + Balance Rigidity/Parseval + Exact Rational Farkas Duals for $d \in [3, 22] \cup \{24, 28\}$ | **GO (with scope caveat)** | Exact algebra verified line-by-line; all 22 lengths $d \in \{3,\dots,22,24,28\}$ certified strictly in **zero-float Python `fractions.Fraction`** (`D_obj / y_hi^{2d} >= 1.061687 > 1`), verified from scratch in `1.97 s` by stdlib-only script. **Hard caveat:** $d \in \{23, 25, 26, 27\}$ and $d \ge 29$ are NOT certified; because the LP drifts downward (`1.1432` at $d=13 \to 1.1094$ at $d=28$), asymptotic impossibility as $d \to \infty$ remains open. |

**Overall Phase 1 Gate Decision:** **GO to Phase 2 (Lean 4 Formalization)** under the **retracted/repaired rigorous bounds (`< 0.3993` combined, `< 0.4061` standalone; plus `< 0.3998` / `< 0.4062` pure 1-pool)**.

---

## 2. Adversarial Stress-Test Log (8 Hostile Referee Attacks)

### Attack 1: "Did you actually fix the overnight fractional-singleton and non-integer bit-copy bugs, or just hide them?"
- **Audit:** Inspected `certify_vplus_compact.py` and `verify_vplus_compact_standalone.py` line-by-line.
  - Pool 1 (`k=1` without replacement) draws $\rho_1 m$ singletons from **1** shuffled copy of $[m]$ and discards $(1-\rho_1)m$ slots, paying the exact tilted-Bernoulli upper bound $\rho_1 \ln(1-x+qV_1x) + (1-\rho_1)\ln(1-x+V_1x) - x\ln V_1$ (never $\rho_1 x \ln q$).
  - Pool 2 (`RS-pairs(1/2, 7, 6)`) draws an independent uniform half-split $(A, B)$ ($|A|=|B|=m/2$), places $7 \in \mathbb{Z}$ copies on $A$ ($3.5m$ slots) and $6 \in \mathbb{Z}$ copies on $B$ ($3m$ slots), deals $3m$ $AB$-pairs + $0.25m$ $AA$-pairs = $3.25m$ sites with zero wasted slots, and pays the full hypergeometric KL penalty $-\frac{1}{2}D(u\|x) - \frac{1}{2}D(v\|x)$ maximized over $t \in [-t_{\lim}, t_{\lim}]$ via the elementary 4-line AM-GM strong concavity Lemma 5.1.
  - Higher shuffled pools use exact integer bit copies $c_k \in \{2, 6\}$.
  - Exact integrality period $D \in \{70{,}000, 210{,}000\}$ verified by `verify_vplus_compact_standalone.py` so every block, group, pair, and site count is an exact integer for every $m = D \cdot \ell$.
- **Result:** **PASS.** Bugs are completely eliminated, not papered over.

### Attack 2: "What happens if an $AA$-pair or $k$-tuple draws the *same* mask bit index $i$ twice?"
- **Audit:** In a uniformly shuffled pool of $c$ copies of each bit, two slots in the same site can carry the same mask index $i$. On $y \in \{0, 1\}^m$, the multiplier is $s(y) = 1 - \sum_{\ell=1}^k y_{b_\ell}$ (a multiset sum). If $b_1 = b_2 = i$:
  - $y_i = 0 \implies y_{b_1} + y_{b_2} = 0$ (matches two `0` slots, $s \neq 0$ unless another slot is `1`).
  - $y_i = 1 \implies y_{b_1} + y_{b_2} = 2 \neq 1$ (matches two `1` slots, $s \le -1 \neq 0$).
  Hence $s(y) = 0 \iff \sum_{\ell=1}^k y_{b_\ell} = 1$ holds **identically** with or without duplicate bit indices! Furthermore, $s(y)$ remains linear of degree $\le 1$ in $y$, $s(\mathbf{0}) = 1$, $s(y) \in \mathcal{A}$, and reducing $y_i^2 = y_i$ on $\{0, 1\}^m$ never raises polynomial degree in Lemma 3.1.
- **Result:** **PASS.** Repeated bit indices cause zero discrepancy between the algebra and the shuffled-binary-vector law.

### Attack 3: "Check the $-4$ boundary term in $M = 4(1 - x_0) m - 4$ and the finite-alphabet tail cap $K_{\max} = 5{,}000$!"
- **Audit:**
  - Because $m - a = U + 1$ and $a = x_0 m$ ($x_0 = 1/5000$), each register has $M = 4 U = 4(1 - x_0) m - 4 = 3.9992 m - 4$ sites.
  - Verified directly on `vplus_compact_certificate.json`: all 4 certificates satisfy $\rho_{\mathrm{tot}}^{(S)}, \rho_{\mathrm{tot}}^{(N)} \le 3.9991 < 3.9992$, leaving strictly positive leftover site counts even at $\ell = 1$ ($m = D$):
    - `combined_rs_primary` ($D = 210{,}000$): `S = 40`, `N = 17` leftover sites (assigned arity 0, $s \equiv 1 \in \mathcal{A}$, cost factor $1$).
    - `standalone_rs_primary` ($D = 70{,}000$): `S = 9`, `N = 3` leftover sites.
    - `combined_pure1pool` ($D = 210{,}000$): `S = 61`, `N = 38` leftover sites.
    - `standalone_pure1pool` ($D = 210{,}000$): `S = 19`, `N = 38` leftover sites.
  - Note: `verify_vplus_compact_standalone.py` currently asserts `tot_S <= 4*(1-x_0)` rather than `(4*(1-x_0) - tot_S)*D >= 4`; our direct check above confirms the stronger inequality holds with margin $\ge 3$ sites on all 4 certificates (hardening assertion recommended for Phase 2).
  - Tail cap $K_{\max} = 5{,}000 = 1/x_0 \ge \lceil 1/x_0 \rceil - 1$: since $(k+1)(1-x)/k \le 1 \iff k \ge 1/x - 1$, $K_{\max} x(1-x)^{K_{\max}-1} \ge k x(1-x)^{k-1}$ holds for every $k \ge K_{\max}$ and every retained mask $x \in [x_0, 1]$. Combined with random-arity sampling ($p_{K_{\max}} = (M_N-1)/(K_{\max}-1)$) and $\ln(1-w) \le -w$, there is neither infinite-arity rounding nor any Jensen reversal.
- **Result:** **PASS.**

### Attack 4: "Check the quantifier order in Lemma 10 / Theorem 5.2 — does $C_0^{K_0}$ blow up against $e^{-\delta_0 m}$?"
- **Audit:** Naive finite-threshold induction ($R(n) \le C_0 3^{bn}$ with $C_0$ depending on $N_1$) risks circularity when $K_0 = 10{,}000$ is fixed and $N_1 \to \infty$. Section 5.4 resolves this cleanly via **$\limsup$ contradiction** (Theorem 5.2): assuming $\gamma^* > b$, fix $\eta = \frac{\delta_0}{16(1-x_0)\ln 3} > 0$, obtain a single fixed finite constant $C_\eta$ valid for ALL $n \ge 1$ ($R(n) \le C_\eta 3^{(\gamma^* + \eta)n}$), invoke pointwise monotonicity $q_S(\gamma^* + \eta) < q_S(b)$ and $q_N(\gamma^* + \eta) < q_N(b)$, let $\ell \to \infty$ so $e^{-\delta_0 m}$ crushes the fixed constant $C_\eta^{K_0} C_N$ and $\mathrm{poly}(m)$, and finally cover all intermediate $N = N_\ell + r$ ($0 \le r < 8(1-x_0)D$) by submultiplicativity $R(N_\ell + r) \le R(N_\ell) R(r)$.
- **Result:** **PASS.** Zero quantifier circularity, zero gap for non-multiples of $D$.

### Attack 5: "Check the interval-arithmetic code for silent sound-ness bugs (Region 1, Region 3, `d_tail_xS`, `max_V`, `d_entropy`)."
- **Audit:** Checked every single mathematical primitive in `verify_vplus_compact_standalone.py`:
  1. **Region 1 (`(0, x_ana]`):** Uses $V = W = 1$ on Pool 1, Pool 2 $P_{AB}$ (where $u v = x^2 - t^2/4 \le x^2 \implies P_{AB}(u,v;1,1) \le 1 - 2 c_S x(1-x)$ for *all* $t$), and Pool 3, dropping $P_{AA} \le 1$ and all discrete pools ($\le 0$). Exact monotone inequality in $x$ verified in 50-digit `iv` (`r1.b <= -3.49e-2 < 0`).
  2. **Region 3 (`[99/100, 1]`):** Drops all pools except Pool 1 at $V_1 = 1$, leaving $H_e(x) + \rho_1 \ln(1 - (1-q_S)x)$, strictly decreasing on $[1/2, 1]$, verified at $99/100$ (`r3.b <= -4.09e-2 < 0`).
  3. **`d_tail_xS`:** $S(x) = \sum_{j \ge M_N - 1} (1-x)^j/j$ is strictly decreasing ($S'(x) = -(1-x)^{M_N-2}/x < 0$), so $S([x_L, x_R]) = [S(x_R), S(x_L)]$ is exact and cancellation-free; $\frac{d}{dx}[x S(x)] = S(x) - (1-x)^{M_N - 2}$ is exact.
  4. **`H_e(x)` + `-KL` cancellation:** $H_e(x) - \frac{1}{2}D(u_0\|x) - \frac{1}{2}D(v_0\|x) = \frac{1}{2}H_e(u_0) + \frac{1}{2}H_e(v_0)$ holds identically because $\frac{u_0 + v_0}{2} = x$.
  5. **`max_V = V2 if V2.a >= 1 else (one / V2)`:** Direct micro-check confirmed **zero** boxes across all 4 certificates have `V2` straddling `1` (since every `V2` is an exact rational with denominator $\le 2000$ and `1/1` is exact in binary `mpf`). In Lean 4 (Phase 2), compute `max(V2, 1/V2)` directly on `ℚ` before coercion to `ℝ` so the edge case cannot even arise syntactically.
  6. **Gapless tiling:** `verify_vplus_compact_standalone.py` strictly asserts exact `Fraction` equality `xL_0 == x_ana`, `xL_{i+1} == xR_i` for every adjacent pair, and `xR_{last} == 99/100`.
- **Result:** **PASS.**

### Attack 6: "Check what `test_mask_end_to_end.py` actually proved vs. what it did NOT prove."
- **Audit:**
  - **What it DID prove end-to-end:** Full $\mathbb{C}^{6561}$ ($3^8$) Boolean-mask derivative extraction (11 retained masks, exact rational Hermite weights, formal power-series IFT branches, every term explicitly in $D_8$, `rel_err <= 3.51e-14` vs. exact Taylor), reconstruction of regular ray $r(1/4)^{\otimes 8}$ (`7.85e-14`), 9-ray homogenized Lagrange reconstruction from the common $D_8$ union list of $|H_3\rangle^{\otimes 8}$ (`1.15e-12`), chart infinity $(1,2,2)^{\otimes 8}$ (`6.32e-13`), $|0\rangle^{\otimes 8}$ (`7.46e-12`), and $|N_{\mathrm{std}}\rangle^{\otimes 8}$ (`2.41e-13`), plus $N = 16$ (`m = 5, a = 2`, 26 masks, mixed arities `1..4`) reconstructing $|H_3\rangle^{\otimes 16}$ (`7.58e-12`).
  - **What it did NOT test:** It runs in floating-point `complex128` (not symbolic/exact $\mathbb{Q}(\omega)$) and uses small deterministic slot layouts ($m = 4, 5$), NOT the asymptotic $D = 210{,}000$ random-shuffle ensemble (which is intractable to instantiate explicitly in $\mathbb{C}^{3^N}$ and is verified analytically + via 50-digit `mpmath.iv`).
- **Result:** **PASS** (within honest stated scope).

### Attack 7: "Check Theorem 4C (`certify_pair_code_duals.py`): could `y_lo` / `y_hi` flip signs or miss any free variable?"
- **Audit:** Inspected `verify_pair_code_duals_standalone.py` (stdlib-only, zero floats):
  - Checks `Fraction(2) < y_lo < y_hi < Fraction(3)` and `y_lo^3 - 3*y_lo - 6 < 0 < y_hi^3 - 3*y_hi - 6` in exact `Fraction` arithmetic. Since $f'(y) = 3y^2 - 3 > 0$ on $[2, 3]$, $y_0 \in (y_{\mathrm{lo}}, y_{\mathrm{hi}})$ is guaranteed uniquely.
  - Because $(2y+1)^{d-p-q}(y-1)^{p+q}$ is strictly increasing on $[2, 3]$, using $y_{\mathrm{lo}}$ on positive-$c_j$ terms and $y_{\mathrm{hi}}$ on negative-$c_j$ terms gives exact rational lower bounds $c_j^- \le c_j(y_0)$ for every $j \in I_d$.
  - Recomputes $M_{\mathrm{int}}$ from scratch in exact integer Eisenstein arithmetic $\mathbb{Z}[\omega]$, verifies the exact MacWilliams identity $\sum_i w_i(y_{\mathrm{lo}}) M_{\mathrm{int}}[i][j] = c_j(y_{\mathrm{lo}})$ identically in $\mathbb{Q}$ for $d \le 16$, verifies every $\lambda_i > 0$ with distinct valid indices, verifies every free reduced cost $c_j^- - \sum_i \lambda_i M_{\mathrm{int}}[i][j] \ge 0$ for all $j \notin \{(0,0),(0,1),(0,2)\}$, and verifies $D_{\mathrm{obj}} > y_{\mathrm{hi}}^{2d}$.
  - Minor note: `d = 23, 25, 26, 27` are not in the JSON (only `3..22` plus `24, 28`). Never overstate the range as `d <= 28`!
- **Result:** **PASS.**

### Attack 8: "Credit & attribution hygiene — what belongs to Tang et al. vs. prior work vs. us?"
- **Audit:**
  - **Credit to Tang, Zhu, Bai, Wang (`arXiv:2612.26983v1`, Dec 16, 2026):** The projective-line rational-map interpolation, Boolean-layer derivative recovery, and common-list induction methodology (Section 3, Lemmas 10–12, Prop. 5, Appendices B–E); the qutrit Norrell pair-code Fourier recursion $\gamma_N < 0.389887$ (Prop. 6, Appendix H.1); and the previous $V_+ / H_3$ benchmark $\gamma(V_+) < 0.418896$ (Prop. 7, Appendix H.2).
  - **Credit to prior `stabrank` / qutrit literature:** Bravyi–Smith–Smolin (2016), Bravyi et al. (2019), Kocia–Love / Qassim–Pashayan–Gosset (2021), Labib & Russo (`unitaryfoundation/stabrank`, 2026), Pullagurla (2026), and Hunt (`10.5281/zenodo.24994447`, `10.5281/zenodo.25018720`).
  - **Our distinct new contributions:** (i) The degree-4 tetrahedral $V_+$ map $J = [A:B]$ ($4S + 4N$, 2 nodes, 16 branches, zero Puiseux series, $\mathrm{SL}_2(\mathbb{Z})$ chart, exact Wronskian & $|H_3\rangle$ ramification locus, homogenized Lagrange bridge, $D_n$ pure-product closure) lowering $\gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+))$ and $\gamma(H_3)$ to **`< 0.3993`** (combined) and **`< 0.4061`** (standalone); (ii) the independent random-partition exact-integer-copy shuffle (`k=1` w/o repl + `RS-pairs(1/2,7,6)` with 4-line AM-GM Lemma 12 + random-arity capped harmonic tail $K_{\max}=5000$, plus zero-Lemma-12 pure-1-pool `< 0.3998` / `< 0.4062`); (iii) Theorem 3 (Tang Prop. 6 pure-product closure strictly over $D_n$); (iv) Theorem 4 (pair-code Convex Reduction, Exact Balance Rigidity + Parseval Floor, and zero-float exact rational Farkas duals through $d \le 22$ plus $d \in \{24, 28\}$).
- **Result:** **PASS.** Clear, fair, defensible attribution.

---

## 3. What Still Has NOT Been Checked & What Could Still Break

In accordance with standing work discipline:
1. **No Lean 4 formalization exists yet** for any Phase 1 theorem (Theorems 1A–2B, Theorem 3, or Theorem 4). Until Phase 2 formalizes the proofs in Lean 4, the algebra in `PHASE1-VPLUS-PROOF-SPEC.md` is human-audited + Python-tested, not kernel-checked.
2. **Python `mpmath.iv` trust base:** The 50-digit interval certificates rely on `mpmath 1.3.0`'s directed-rounding `iv` implementation. Phase 2 should replace or backstop this with rational/interval arithmetic inside Lean 4 (or formally checked rational bounds on $\ln$ and $3^{-b}$, matching the Tier 1A methodology of Hunt's Round 2 preprint).
3. **Asymptotic pair-code obstruction ($d \ge 29$ and $d \in \{23, 25, 26, 27\}$):** Still open; the LP value decreases slowly from `1.1432` ($d=13$) to `1.1094` ($d=28$).
4. **Priority risk remains live until submission:** Gate 1 cleared as of `2026-12-25 16:28 UTC`, but `arXiv:2612.26983` is only 9 days old. Re-run a quick Gate 1 check before any arXiv / Zenodo / GitHub submission.

---

## 4. Verified SHA-256 Manifest

### Phase 1 Output Files (`/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/vplus_tetrahedral_phase1/`)
```text
8b3acb89091ea82554b8d8552f042c3f80caa0552b3ea0dd4f132ad2d1abe738  GATE1-PRIORITY-CHECK.md
986fb086b49ba1b623b39f6e2ef4f4f988e1354b8f24e8a5f1914aa37bf66944  PHASE1-VPLUS-PROOF-SPEC.md
4853b444d5ef7f2f99603faea275ad27e51ced92179e8201802a25c8eee47ba3  certify_pair_code_duals.py
ec30ee6f95fb68ff2b76d4455fe1723c31772173b457a65dfe7cad8eb672250d  certify_vplus_compact.py
f122fa0e9bd841e3cf988a48a3710f321ffb1fb10c0614f975178bc369d1aa30  pair_code_farkas_duals.json
1a502b7709610394a66de41a508d1604e6dc738ef129804b20571af6ad721aa9  test_mask_end_to_end.py
b55abaab24500a2406f0111a133742ca2afc0a98b926bafe963b90b4d537a831  verify_pair_code_duals_standalone.py
034bbc42104ec627634649823ea7a400a6b433b58bfe036742a92adb1437f274  verify_vplus_compact_standalone.py
9142833f34427c58f16f03fa15c9ca451124f80397034a8e87fe25306510bd60  vplus_compact_certificate.json
```
*(All 11 read-only input anchor hashes under `probe_tang_prop6/`, `phase2_audit/`, and `audit_norrell_r2/` were re-verified after all Phase 1 runs and match 11/11 byte-for-byte.)*

---

## 5. Ready-to-Paste Phase 2 (Lean 4 Formalization) Handoff Prompt

> Copy and paste the block below into a **fresh conversation thread** to begin Phase 2 cleanly:

```markdown
[Math] Phase 2: Lean 4 Formalization of Qutrit V+ Tetrahedral Bound (< 0.3993 / < 0.4061), Tang Prop. 6 Pure-Product Closure (< 0.389887), and Pair-Code Obstruction

We are starting **Phase 2 ONLY (Lean 4 Formalization)** after completing and passing Phase 1 (Gates 1 & 2).

### Scope & Hard Guardrails
- **Phase 2 ONLY:** Build and verify the Lean 4 + Mathlib project in a new isolated folder:
  `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/vplus_tetrahedral_phase2_lean/`
- **Do NOT yet** draft the LaTeX paper, open GitHub PRs/issues, comment on `unitaryfoundation/stabrank`, email authors, or upload to Zenodo/arXiv.
- **Read-only anchors (do NOT edit):**
  - `vplus_tetrahedral_phase1/`, `probe_tang_prop6/`, `phase2_audit/`, `audit_norrell_r2/`, `holt-stable`, `cotw-v3-harness-qwen4`, `/Volumes/T9`.
- **Compute:** Pure local CPU ($0, zero GPU/Metal). Check existing Lean 4 toolchain / Mathlib cache inside `audit_norrell_r2/` first so we reuse the cached Mathlib build if compatible.
- **Zero `sorry`, zero custom axioms (`#print axioms` checked on every headline theorem).**

### Verified Phase 1 Anchor Files & SHA-256 Hashes (Read-Only)
Base path: `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/vplus_tetrahedral_phase1/`
- `PHASE1-VPLUS-PROOF-SPEC.md` (`sha256: 986fb086b49ba1b623b39f6e2ef4f4f988e1354b8f24e8a5f1914aa37bf66944`)
- `HOSTILE-REFEREE-PHASE1.md` (read for exact GO verdicts, retracted overnight `< 0.3980` note, and hardening checks)
- `GATE1-PRIORITY-CHECK.md` (`sha256: 8b3acb89091ea82554b8d8552f042c3f80caa0552b3ea0dd4f132ad2d1abe738`)
- `test_mask_end_to_end.py` (`sha256: 1a502b7709610394a66de41a508d1604e6dc738ef129804b20571af6ad721aa9`)
- `vplus_compact_certificate.json` (`sha256: 9142833f34427c58f16f03fa15c9ca451124f80397034a8e87fe25306510bd60`)
- `verify_vplus_compact_standalone.py` (`sha256: 034bbc42104ec627634649823ea7a400a6b433b58bfe036742a92adb1437f274`)
- `pair_code_farkas_duals.json` (`sha256: f122fa0e9bd841e3cf988a48a3710f321ffb1fb10c0614f975178bc369d1aa30`)
- `verify_pair_code_duals_standalone.py` (`sha256: b55abaab24500a2406f0111a133742ca2afc0a98b926bafe963b90b4d537a831`)

### Phase 2 Formalization Targets (Ordered by Value & Tractability)
1. **Track A — Tang Prop. 6 Pure-Product Closure (`gamma_N^prod < 0.389886729` over 4-atom `D_n`):**
   - Formalize `D_1`, `D_n`, the quadratic form `q(s,t) = s^2 + t^2 mod 3`, `R(s,t) = (s+t, s-t)`, `q(R^d(s,t)) = 2^d (s^2+t^2)`, the Fourier-code identity, the induction `6 y_0^m` for all `m`, odd `2m+1` leftover, and `y_0^3 = 3y_0 + 6 => (1/2) log_3(y_0) < 389886729/10^9`.
   - Also directly serves `unitaryfoundation/stabrank` PR #247!
2. **Track B — Pair-Code Obstruction (`Convex Reduction + Exact Balance Rigidity + Parseval Floor + Exact Rational Farkas Duals`):**
   - Formalize Theorems 4A & 4B algebraically for ALL `d`.
   - Formalize Theorem 4C (`pair_code_farkas_duals.json` checker in exact `ℚ` via `native_decide` or certified kernel proof) for `d in 3..22` (and `24, 28` if compile time permits).
3. **Track C — Qutrit `V_+` Tetrahedral Bound (`< 0.3993` combined, `< 0.4061` standalone; plus zero-Lemma-12 `< 0.3998` / `< 0.4062`):**
   - Formalize Section 1 geometry (`V_+`, `D_1`, Clifford group `G_4` permuting `D_1`, `A(D,E)`, `B(D,E)`, exact Wronskian `W(A,B)`, `|H_3>` at `J=1/4`, `SL_2(Z)` chart `r(x)`), Section 3 Boolean-layer identity (Lemma 3.1), Section 4 homogenized Lagrange bridge (Lemma 4.1), Section 5.3 elementary 4-line AM-GM strong concavity Lemma 5.1 (computing `max(V, 1/V)` directly on `ℚ`), tail-cap monotonicity (`K_max = 5000`), Region 1 & Region 3 analytic bounds, and Theorem 5.2 `limsup` closure!
   - Decide cleanly at architecture check whether the 316-box Region 2 interval check is kernel-verified in Lean 4 via rational `log` bounds (Tier 1A, zero external certificate trust!) or staged Pure-1-Pool (`267` boxes, zero Lemma 12) first then Primary (`316` boxes).
   - Also enforce the hardened site-slack check `(4*(1 - x_0) - tot) * D >= 4` directly in the Lean theorem hypotheses.

### Standing Work Discipline
- Plain-English progress reporting, zero hype; state explicitly what compiled cleanly with `#print axioms`, what still relies on external checks, and stop for a fresh thread before Phase 3 (LaTeX paper drafting).
```
