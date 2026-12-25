/-
VPlusTetra.VPlusAnalytic
========================
Track C — Section 5 Probabilistic & Analytic Backbone:
- Pure-data `LayoutSpec` (exact rational densities, integrality period `D`, cap `K_max`, hardened
  site-slack `(4*(1 - x_0) - tot) * D ≥ 4`) shared with `VPlusInterval` and certificate modules
- Zero-MeasureTheory finite probability spaces (`FinProb`: `unif`, `prod`, `pi`, `exists_le_expect`)
- Exact binomial mode bound `bin_mode_ge_inv`, entropy bound `choose_le_exp_binEntropy`, and
  1D / 2D uniform-permutation exponential tilting (`unif_perm_tilt_le`, `unif_perm_tilt2_le`)
- Pool 1 (`k = 1` without replacement), Pool 2 (`RS-pairs(1/2, 7, 6)` + 4-line AM-GM strong
  concavity **Lemma 5.1 / Lemma 12**), Pool 3 (uniform `(k, c_k)` shuffles), Pool 4 (independent
  discrete pools), and Pool 5 (capped random-arity harmonic tail with MVT tail-cap monotonicity)
- Region 1 `(0, x_ana]` analytic bound and Region 3 `[x_hi, 1]` antitone bound
- **Theorem 5.2 (Exact strict `< b` `limsup` closure — zero circularity)** producing both
  `limsup_n log₃(R(n))/n < b` and `∃ b' < b, ∃ C > 0, ∀ n, R(n) ≤ C · 3^{b' n}` (plus
  immediate corollaries for `|H_3⟩`, `d4Rank`, `prodStabRank`, and `stabRankP 3`).

Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.LiminfLimsup

namespace VPlusTetra

open scoped BigOperators

theorem maskWeight_le {m : ℕ} (y : Fin m → Bool) : maskWeight y ≤ m := by
  simpa [maskWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => y i = true)

private theorem slotHits_finRange_map {m k : ℕ} (f : Fin k → Fin m) (y : Fin m → Bool) :
    slotHits ((List.finRange k).map f) y = maskWeight (fun j : Fin k => y (f j)) := by
  unfold slotHits maskWeight
  rw [List.countP_map]
  have hgen : ∀ (L : List (Fin k)), L.Nodup →
      L.countP (fun j => y (f j)) = (L.toFinset.filter fun j => y (f j) = true).card := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
      have hnot : a ∉ t.toFinset.filter (fun j => y (f j) = true) := fun h =>
        hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      cases hy : y (f a)
      · simp [ih hnd.2]
      · simp [Finset.card_insert_of_notMem hnot, ih hnd.2]
  change List.countP (fun j => y (f j)) (List.finRange k) = _
  rw [hgen (List.finRange k) (List.nodup_finRange k)]
  congr 1; ext j; simp

/-- Explicit row-major product equivalence `Fin a × Fin b ≃ Fin (a * b)` with `(i, j) ↦ i * b + j`. -/
private def rowMajorEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : p.2.val < b := p.2.isLt
    have h3 : p.1.val * b + b = (p.1.val + 1) * b := by ring
    have h4 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    omega⟩
  invFun idx :=
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
      have hlt : idx.val < a * b := idx.isLt
      have h0 : a * b = 0 := by simp [hb0]
      omega
    (⟨idx.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm a b))⟩,
     ⟨idx.val % b, Nat.mod_lt idx.val hb⟩)
  left_inv p := by
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    ext
    · dsimp only
      rw [mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
      have hlt : idx.val < a * b := idx.isLt
      have h0 : a * b = 0 := by simp [hb0]
      omega
    ext; dsimp only
    rw [mul_comm (idx.val / b) b, Nat.div_add_mod]

private theorem rowMajorEquiv_val_mod {a b : ℕ} (p : Fin a × Fin b) :
    (rowMajorEquiv a b p).val % b = p.2.val := by
  change (p.1.val * b + p.2.val) % b = p.2.val
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-! ### 1. Pure-Data Layout Specification (outside any `Classical` section) -/

/-- Exact rational specification of a realizable exact-integer-copy shuffle layout. -/
structure LayoutSpec where
  p_N : ℚ
  b : ℚ
  x_0 : ℚ
  K_max : ℕ
  D : ℕ
  rho1 : ℚ
  use_rs : Bool
  unis : List (ℕ × ℕ)
  Si : List (ℕ × ℚ)
  N_pools : List (ℕ × ℚ)
  M_N : ℕ
  rho_tN : ℚ
  deriving Repr, DecidableEq

/-- Total Stabilizer site density `tot_S` (exact rational). -/
def LayoutSpec.totS (spec : LayoutSpec) : ℚ :=
  spec.rho1 +
  (if spec.use_rs then (13 : ℚ) / 4 else 0) +
  (spec.unis.map fun kc => (kc.2 : ℚ) / (kc.1 : ℚ)).sum +
  (spec.Si.map Prod.snd).sum

/-- Total Norrell site density `tot_N` (exact rational). -/
def LayoutSpec.totN (spec : LayoutSpec) : ℚ :=
  spec.rho_tN + (spec.N_pools.map Prod.snd).sum

/-- Validity conditions for a realizable exact-integer-copy layout with period `D`,
    hardened site-slack `(4*(1 - x_0) - tot) * D ≥ 4`, and tail-cap monotonicity `K_max * x_0 ≥ 1`. -/
structure LayoutValid (spec : LayoutSpec) : Prop where
  hpN_pos : 0 < spec.p_N
  hpN_lt_b : spec.p_N < spec.b
  hb_lt_one : spec.b < 1
  hx0_pos : 0 < spec.x_0
  hx0_lt_one : spec.x_0 < 1
  hD_pos : 1 ≤ spec.D
  hrho1_pos : 0 < spec.rho1
  hrho1_lt_one : spec.rho1 < 1
  hMN_ge : 3 ≤ spec.M_N
  hMN_lt_Kmax : spec.M_N < spec.K_max
  hrho_tN_pos : 0 < spec.rho_tN
  hKmax_mono : (1 : ℚ) ≤ (spec.K_max : ℚ) * spec.x_0
  hunis_valid : ∀ kc ∈ spec.unis, 2 ≤ kc.1 ∧ 1 ≤ kc.2 ∧ kc.1 ≤ spec.K_max
  hSi_valid : ∀ kd ∈ spec.Si, 1 ≤ kd.1 ∧ kd.1 ≤ spec.K_max ∧ 0 < kd.2
  hN_valid : ∀ kd ∈ spec.N_pools, 1 ≤ kd.1 ∧ kd.1 ≤ spec.K_max ∧ 0 < kd.2
  hint_x0 : (spec.x_0 * (spec.D : ℚ)).den = 1
  hint_rho1 : (spec.rho1 * (spec.D : ℚ)).den = 1
  hint_rs : spec.use_rs = true → 4 ∣ spec.D
  hint_unis : ∀ kc ∈ spec.unis, ((kc.2 : ℚ) / (kc.1 : ℚ) * (spec.D : ℚ)).den = 1
  hint_Si : ∀ kd ∈ spec.Si, (kd.2 * (spec.D : ℚ)).den = 1
  hint_N : ∀ kd ∈ spec.N_pools, (kd.2 * (spec.D : ℚ)).den = 1
  hint_tN : (spec.rho_tN * (spec.D : ℚ)).den = 1
  hslack_S : (4 : ℚ) ≤ (4 * (1 - spec.x_0) - spec.totS) * (spec.D : ℚ)
  hslack_N : (4 : ℚ) ≤ (4 * (1 - spec.x_0) - spec.totN) * (spec.D : ℚ)

/-- Trial exponential-tilting parameters for evaluating `psiTilted` on a Region 2 box. -/
structure TrialParams where
  V1 : ℝ
  V2 : ℝ
  W2 : ℝ
  lam0 : ℝ
  V_unis : List ℝ

/-! ### 2. Exact Analytic Definitions: `binEntropy`, `tailS`, `cAA`, `psiTilted`, `psiRegion3`, `r1Val` -/

/-- Natural-log binary entropy `H_e(x) = -x ln x - (1 - x) ln(1 - x)` (with `0 * log 0 = 0`). -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -(x * Real.log x) - (1 - x) * Real.log (1 - x)

theorem binEntropy_zero : binEntropy 0 = 0 := by simp [binEntropy]
theorem binEntropy_one : binEntropy 1 = 0 := by simp [binEntropy]

theorem continuousOn_binEntropy : ContinuousOn binEntropy (Set.Icc 0 1) := by
  unfold binEntropy
  have h1 : Continuous (fun x : ℝ => -(x * Real.log x)) := Real.continuous_mul_log.neg
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (h1.sub h2).continuousOn

theorem hasDerivAt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEntropy (Real.log (1 - x) - Real.log x) x := by
  unfold binEntropy
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
    have := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
    convert this using 1
    simp only [id_eq]; field_simp [hx0.ne']
  have h1mx : 0 < 1 - x := by linarith
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
    have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have := hs.log h1mx.ne'
      convert this using 1
    have hm := hs.mul hl
    convert hm using 1
    field_simp [h1mx.ne']; ring
  have hsub := h1.neg.sub h2
  convert hsub using 1; ring

/-- Exact harmonic tail sum `S(x) = -ln x - ∑_{j=1}^{M_N - 2} (1 - x)^j / j`. -/
noncomputable def tailS (M_N : ℕ) (x : ℝ) : ℝ :=
  -Real.log x - ∑ j ∈ Finset.Ico 1 (M_N - 1), (1 - x) ^ j / (j : ℝ)

theorem tailS_one (M_N : ℕ) : tailS M_N 1 = 0 := by
  unfold tailS
  rw [Real.log_one, neg_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [sub_self, zero_pow (by omega), zero_div]

theorem hasDerivAt_tailS {M_N : ℕ} (hMN : 2 ≤ M_N) {x : ℝ} (hx0 : 0 < x) :
    HasDerivAt (tailS M_N) (-((1 - x) ^ (M_N - 2) / x)) x := by
  unfold tailS
  have hlog : HasDerivAt (fun t : ℝ => -Real.log t) (-(1 / x)) x := by
    simpa [one_div] using (Real.hasDerivAt_log hx0.ne').neg
  have hterm : ∀ j ∈ Finset.Ico 1 (M_N - 1),
      HasDerivAt (fun t : ℝ => (1 - t) ^ j / (j : ℝ)) (-(1 - x) ^ (j - 1)) x := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hpow : HasDerivAt (fun t : ℝ => (1 - t) ^ j) ((j : ℝ) * (1 - x) ^ (j - 1) * (-1)) x :=
      hsub.pow j
    have hdiv := hpow.div_const (j : ℝ)
    convert hdiv using 1
    field_simp [hjne]
  have hsum : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.Ico 1 (M_N - 1), (1 - t) ^ j / (j : ℝ))
      (∑ j ∈ Finset.Ico 1 (M_N - 1), (-(1 - x) ^ (j - 1))) x := by
    convert HasDerivAt.fun_sum hterm using 1
  have hgeom : (∑ j ∈ Finset.Ico 1 (M_N - 1), (1 - x) ^ (j - 1)) * x = 1 - (1 - x) ^ (M_N - 2) := by
    have hshift : ∑ j ∈ Finset.Ico 1 (M_N - 1), (1 - x) ^ (j - 1) =
        ∑ k ∈ Finset.range (M_N - 2), (1 - x) ^ k := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; dsimp only at h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro k hk; refine ⟨k + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro _ _; rfl
    rw [hshift]
    have hx_eq : x = 1 - (1 - x) := by ring
    conv_lhs => arg 2; rw [hx_eq]
    induction (M_N - 2) with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have htot := hlog.sub hsum
  convert htot using 1
  rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  have hgeom_div : ∑ j ∈ Finset.Ico 1 (M_N - 1), (1 - x) ^ (j - 1) = (1 - (1 - x) ^ (M_N - 2)) / x :=
    eq_div_of_mul_eq hx0.ne' hgeom
  rw [hgeom_div]
  field_simp [hx0.ne']; ring

theorem hasDerivAt_mul_tailS {M_N : ℕ} (hMN : 2 ≤ M_N) {x : ℝ} (hx0 : 0 < x) :
    HasDerivAt (fun t => t * tailS M_N t) (tailS M_N x - (1 - x) ^ (M_N - 2)) x := by
  have hm := (hasDerivAt_id x).mul (hasDerivAt_tailS hMN hx0)
  convert hm using 1
  simp only [id_eq]; field_simp [hx0.ne']; ring

/-- `q_S = 3^(-b)` and `q_N = 3^(p_N - b)` for a `LayoutSpec`. -/
noncomputable def qS (spec : LayoutSpec) : ℝ := (3 : ℝ) ^ (-(spec.b : ℝ))
noncomputable def qN (spec : LayoutSpec) : ℝ := (3 : ℝ) ^ ((spec.p_N : ℝ) - (spec.b : ℝ))

theorem qS_pos (spec : LayoutSpec) : 0 < qS spec := Real.rpow_pos_of_pos (by norm_num) _
theorem qN_pos (spec : LayoutSpec) : 0 < qN spec := Real.rpow_pos_of_pos (by norm_num) _

theorem qS_lt_one {spec : LayoutSpec} (hv : LayoutValid spec) : qS spec < 1 := by
  unfold qS
  have hb : (0 : ℝ) < (spec.b : ℝ) := by exact_mod_cast lt_trans hv.hpN_pos hv.hpN_lt_b
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem qN_lt_one {spec : LayoutSpec} (hv : LayoutValid spec) : qN spec < 1 := by
  unfold qN
  have hlt : (spec.p_N : ℝ) < (spec.b : ℝ) := by exact_mod_cast hv.hpN_lt_b
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- Exact AM-GM curvature constant `c_AA(q, V) = 1/8 - ((1 - q) / (4 * (1 + q))) * max(V, V⁻¹)`. -/
noncomputable def cAA (q V : ℝ) : ℝ :=
  1 / 8 - (1 - q) / (4 * (1 + q)) * max V V⁻¹

/-- `RS-pairs(1/2, 7, 6)` cross-pair and same-group generating polynomials `P_AB, P_AA`. -/
noncomputable def pAB (q V W u v : ℝ) : ℝ :=
  (1 - u) * (1 - v) + q * V * u * (1 - v) + q * W * (1 - u) * v + V * W * u * v

noncomputable def dPABdt (q V W u v : ℝ) : ℝ :=
  ((1 - v) * (q * V - 1) + v * (V * W - q * W) -
    ((1 - u) * (q * W - 1) + u * (V * W - q * V))) / 2

noncomputable def pAA (q V u : ℝ) : ℝ :=
  (1 - u) ^ 2 + 2 * q * V * u * (1 - u) + V ^ 2 * u ^ 2

noncomputable def dPAAdt (q V u : ℝ) : ℝ :=
  (1 - u) * (q * V - 1) + u * (V ^ 2 - q * V)

/-- `G2_plus_He(q, V, W, x, t) = 3 ln P_AB + (1/4) ln P_AA - (7/2) u ln V - 3 v ln W + (H_e(u)+H_e(v))/2`
    where `u = x + t/2`, `v = x - t/2`. -/
noncomputable def G2PlusHe (q V W x t : ℝ) : ℝ :=
  let u := x + t / 2
  let v := x - t / 2
  3 * Real.log (pAB q V W u v) + (1 / 4) * Real.log (pAA q V u) -
  (7 / 2) * u * Real.log V - 3 * v * Real.log W +
  (binEntropy u + binEntropy v) / 2

/-- Exact `t`-derivative of `G2PlusHe`. -/
noncomputable def dG2PlusHe (q V W x t : ℝ) : ℝ :=
  let u := x + t / 2
  let v := x - t / 2
  3 * (dPABdt q V W u v / pAB q V W u v) +
  (1 / 4) * (dPAAdt q V u / pAA q V u) -
  (7 / 4) * Real.log V + (3 / 2) * Real.log W -
  (Real.log u + Real.log (1 - v) - Real.log (1 - u) - Real.log v) / 4

/-- Pool 1 (`k = 1` w/o repl) tilted log-expectation upper bound. -/
noncomputable def pool1Term (qS_val rho1 V1 x : ℝ) : ℝ :=
  rho1 * Real.log (1 - x + qS_val * V1 * x) +
  (1 - rho1) * Real.log (1 - x + V1 * x) - x * Real.log V1

/-- Pool 2 (`RS-pairs(1/2, 7, 6)` + Lemma 12 quadratic bound, including `H_e(x)`). -/
noncomputable def pool2Term (qS_val V2 W2 lam0 x : ℝ) : ℝ :=
  let t0 := x * lam0 * (1 - x)
  G2PlusHe qS_val V2 W2 x t0 +
  (dG2PlusHe qS_val V2 W2 x t0) ^ 2 * (x * (1 - x)) / (4 * cAA qS_val V2)

/-- Pool 3 (uniform exact-integer `(k, c)` shuffle) tilted log-expectation upper bound. -/
noncomputable def pool3Term (qS_val : ℝ) (k c : ℕ) (V x : ℝ) : ℝ :=
  ((c : ℝ) / (k : ℝ)) *
    (Real.log ((1 - x + V * x) ^ k - (k : ℝ) * (1 - qS_val) * V * x * (1 - x) ^ (k - 1)) -
      (k : ℝ) * x * Real.log V)

/-- Pool 4 (discrete independent site of arity `k`, density `d`) exact log-expectation. -/
noncomputable def pool4Term (q_val : ℝ) (k : ℕ) (d x : ℝ) : ℝ :=
  d * Real.log (1 - (1 - q_val) * (k : ℝ) * x * (1 - x) ^ (k - 1))

/-- Pool 5 (capped harmonic tail `M_N .. K_max`, density `rho_tN`) exact upper bound. -/
noncomputable def pool5Term (qN_val : ℝ) (M_N : ℕ) (rho_tN x : ℝ) : ℝ :=
  -((1 - qN_val) * rho_tN * ((M_N - 1 : ℕ) : ℝ) * (x * tailS M_N x))

/-- Combined tilted upper bound `Ψ(x)` matching `verify_vplus_compact_standalone.py` identically. -/
noncomputable def psiTilted (spec : LayoutSpec) (tr : TrialParams) (x : ℝ) : ℝ :=
  (if spec.use_rs then 0 else binEntropy x) +
  pool1Term (qS spec) (spec.rho1 : ℝ) tr.V1 x +
  (if spec.use_rs then pool2Term (qS spec) tr.V2 tr.W2 tr.lam0 x else 0) +
  ((spec.unis.zip tr.V_unis).map fun p => pool3Term (qS spec) p.1.1 p.1.2 p.2 x).sum +
  (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum +
  (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum +
  pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x

/-- Validity predicate for `TrialParams` at `x ∈ (0, 1)`. -/
def TrialValid (spec : LayoutSpec) (tr : TrialParams) (x : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < tr.V1 ∧
  tr.V_unis.length = spec.unis.length ∧ (∀ v ∈ tr.V_unis, 0 < v) ∧
  (spec.use_rs = true →
    qS spec ≤ tr.V2 ∧ qS spec ≤ tr.W2 ∧ 0 < cAA (qS spec) tr.V2 ∧
    let half_t0 := x * tr.lam0 * (1 - x) / 2
    0 < x + half_t0 ∧ x + half_t0 < 1 ∧ 0 < x - half_t0 ∧ x - half_t0 < 1)

/-- Region 3 upper bound (`H_e(x) + ρ_1 ln(1 - (1 - q_S) x)`). -/
noncomputable def psiRegion3 (spec : LayoutSpec) (x : ℝ) : ℝ :=
  binEntropy x + (spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x)

/-- Region 1 analytic coefficient bracket at `x_ana`. -/
noncomputable def alphaTail (spec : LayoutSpec) : ℝ :=
  (spec.rho_tN : ℝ) * ((spec.M_N - 1 : ℕ) : ℝ) * (1 - qN spec)

noncomputable def betaLin (spec : LayoutSpec) (x_ana : ℝ) : ℝ :=
  (1 - qS spec) *
    ((spec.rho1 : ℝ) +
     (if spec.use_rs then 6 * (1 - x_ana) else 0) +
     (spec.unis.map fun kc => (kc.2 : ℝ) * (1 - x_ana) ^ (kc.1 - 1)).sum)

noncomputable def harmNum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (j : ℝ)

noncomputable def r1Bracket (spec : LayoutSpec) (x_ana : ℝ) : ℝ :=
  -(alphaTail spec - 1) * (-Real.log x_ana) + 1 - betaLin spec x_ana +
    alphaTail spec * harmNum (spec.M_N - 2)

/-! ### 3. Zero-MeasureTheory Finite Probability Spaces (`FinProb`) -/

/-- A finite discrete probability distribution on a `Fintype Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω : Ω, w ω = 1

namespace FinProb

def expect {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P.w ω * f ω

theorem expect_const {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (c : ℝ) :
    P.expect (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, P.sum_w, one_mul]

theorem expect_const_mul {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (c : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem expect_sum {Ω ι : Type*} [Fintype Ω] (P : FinProb Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_mono {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.w_nonneg ω)

theorem expect_nonneg {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {f : Ω → ℝ}
    (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect f := by
  simpa [expect_const] using P.expect_mono h

/-- Probabilistic method / Markov existential: some outcome achieves at most the expectation. -/
theorem exists_le_expect {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (f : Ω → ℝ) :
    ∃ ω : Ω, f ω ≤ P.expect f := by
  by_contra hall
  push Not at hall
  have hpos : ∃ ω₀ : Ω, 0 < P.w ω₀ := by
    by_contra h0
    push Not at h0
    have hsum0 : ∑ ω : Ω, P.w ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (P.w_nonneg ω)
    linarith [P.sum_w]
  obtain ⟨ω₀, hω₀⟩ := hpos
  have hlt : ∑ ω : Ω, P.w ω * P.expect f < ∑ ω : Ω, P.w ω * f ω := by
    refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hall ω).le (P.w_nonneg ω)) ?_
    exact ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
  rw [← Finset.sum_mul, P.sum_w, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- Independent product of two finite probability spaces. -/
def prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P₁ : FinProb Ω₁) (P₂ : FinProb Ω₂) : FinProb (Ω₁ × Ω₂) where
  w p := P₁.w p.1 * P₂.w p.2
  w_nonneg p := mul_nonneg (P₁.w_nonneg p.1) (P₂.w_nonneg p.2)
  sum_w := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, P₂.sum_w, mul_one, P₁.sum_w]

theorem prod_expect_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P₁ : FinProb Ω₁) (P₂ : FinProb Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    (P₁.prod P₂).expect (fun p => f p.1 * g p.2) = P₁.expect f * P₂.expect g := by
  simp only [expect, prod, Fintype.sum_prod_type]
  calc ∑ a : Ω₁, ∑ b : Ω₂, P₁.w a * P₂.w b * (f a * g b)
      = ∑ a : Ω₁, (P₁.w a * f a) * ∑ b : Ω₂, P₂.w b * g b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a : Ω₁, P₁.w a * f a) * ∑ b : Ω₂, P₂.w b * g b := (Finset.sum_mul _ _ _).symm

theorem prod_expect_iter {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P₁ : FinProb Ω₁) (P₂ : FinProb Ω₂) (f : Ω₁ × Ω₂ → ℝ) :
    (P₁.prod P₂).expect f = P₁.expect (fun a => P₂.expect (fun b => f (a, b))) := by
  simp only [expect, prod, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Independent finite indexed product of finite probability spaces. -/
noncomputable def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, FinProb (Ω i)) : FinProb (∀ i, Ω i) where
  w f := ∏ i : ι, (P i).w (f i)
  w_nonneg f := Finset.prod_nonneg fun i _ => (P i).w_nonneg (f i)
  sum_w := by
    rw [← Fintype.prod_sum (fun i x => (P i).w x)]
    simp only [fun i => (P i).sum_w, Finset.prod_const_one]

theorem pi_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, FinProb (Ω i)) (g : ∀ i, Ω i → ℝ) :
    (FinProb.pi P).expect (fun f => ∏ i : ι, g i (f i)) =
      ∏ i : ι, (P i).expect (g i) := by
  simp only [expect, pi]
  have h1 : ∀ f : ∀ i, Ω i, (∏ i : ι, (P i).w (f i)) * (∏ i : ι, g i (f i)) =
      ∏ i : ι, ((P i).w (f i) * g i (f i)) := fun f => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i x => (P i).w x * g i x)).symm

/-- Uniform probability distribution on a nonempty `Fintype`. -/
noncomputable def unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinProb Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  w_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_w := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Deterministic point mass on `Unit`. -/
def unit : FinProb Unit where
  w _ := 1
  w_nonneg _ := zero_le_one
  sum_w := by simp

theorem unit_expect (f : Unit → ℝ) : FinProb.unit.expect f = f () := by
  simp [expect, unit]

end FinProb

/-! ### 4. Binomial Mode Bound, Entropy Bound, and Uniform-Permutation Exponential Tilting -/

/-- For `1 ≤ m` and `0 ≤ k ≤ m`, the binomial mode `choose m k * (k/m)^k * (1 - k/m)^(m - k)`
    is at least `1 / (m + 1)`. -/
theorem bin_mode_ge_inv {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤
      (Nat.choose m k : ℝ) * ((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (k : ℝ) / (m : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)
  let term (j : ℕ) : ℝ := (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)
  have hsum : ∑ j ∈ Finset.range (m + 1), term j = 1 := by
    have hb := add_pow p (1 - p) m
    rw [add_sub_cancel, one_pow] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun j _ => by simp only [term]; ring
  have hstep_le : ∀ j < k, term j ≤ term (j + 1) := by
    intro j hj
    have hjm : j < m := lt_of_lt_of_le hj hk
    have hsucc := Nat.choose_succ_right_eq m j
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose m (j + 1) : ℝ) =
        (Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsucc
      push_cast at this ⊢; linarith
    have h1mp : 1 - p = ((m - k : ℕ) : ℝ) / (m : ℝ) := by
      dsimp only [p]; rw [Nat.cast_sub hk]; field_simp [hm_pos.ne']
    have hmj_eq : m - j = (m - (j + 1)) + 1 := by omega
    have hcmp : ((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ≤ ((m - j : ℕ) : ℝ) * (k : ℝ) := by
      have hnat : (j + 1) * (m - k) ≤ (m - j) * k := by
        zify [hk, le_of_lt hjm]
        nlinarith
      exact_mod_cast hnat
    have hnum_le : ((j + 1 : ℕ) : ℝ) * term j ≤ ((j + 1 : ℕ) : ℝ) * term (j + 1) := by
      dsimp only [term]
      rw [hmj_eq, pow_succ (1 - p), pow_succ p]
      have hfactor : ((j + 1 : ℕ) : ℝ) * ((Nat.choose m (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - (j + 1))) =
          (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - (j + 1)) * (((m - j : ℕ) : ℝ) * p) := by
        calc _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose m (j + 1) : ℝ)) * p ^ j * p * (1 - p) ^ (m - (j + 1)) := by ring
          _ = ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) * p ^ j * p * (1 - p) ^ (m - (j + 1)) := by rw [hch]
          _ = _ := by ring
      have hfactorL : ((j + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p))) =
          (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - (j + 1)) * (((j + 1 : ℕ) : ℝ) * (1 - p)) := by ring
      rw [hfactor, hfactorL]
      have hpre : 0 ≤ (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - (j + 1)) := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      refine mul_le_mul_of_nonneg_left ?_ hpre
      rw [h1mp]
      dsimp only [p]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcmp hm_pos.le
    exact le_of_mul_le_mul_left hnum_le (by positivity)
  have hstep_ge : ∀ j, k ≤ j → j < m → term (j + 1) ≤ term j := by
    intro j hkj hjm
    have hsucc := Nat.choose_succ_right_eq m j
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose m (j + 1) : ℝ) =
        (Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsucc
      push_cast at this ⊢; linarith
    have h1mp : 1 - p = ((m - k : ℕ) : ℝ) / (m : ℝ) := by
      dsimp only [p]; rw [Nat.cast_sub hk]; field_simp [hm_pos.ne']
    have hmj_eq : m - j = (m - (j + 1)) + 1 := by omega
    have hcmp : ((m - j : ℕ) : ℝ) * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      have hnat : (m - j) * k ≤ (j + 1) * (m - k) := by
        zify [hk, le_of_lt hjm]
        nlinarith
      exact_mod_cast hnat
    have hnum_le : ((j + 1 : ℕ) : ℝ) * term (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * term j := by
      dsimp only [term]
      rw [hmj_eq, pow_succ (1 - p), pow_succ p]
      have hfactor : ((j + 1 : ℕ) : ℝ) * ((Nat.choose m (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - (j + 1))) =
          (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - (j + 1)) * (((m - j : ℕ) : ℝ) * p) := by
        calc _ = (((j + 1 : ℕ) : ℝ) * (Nat.choose m (j + 1) : ℝ)) * p ^ j * p * (1 - p) ^ (m - (j + 1)) := by ring
          _ = ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) * p ^ j * p * (1 - p) ^ (m - (j + 1)) := by rw [hch]
          _ = _ := by ring
      have hfactorL : ((j + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p))) =
          (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - (j + 1)) * (((j + 1 : ℕ) : ℝ) * (1 - p)) := by ring
      rw [hfactor, hfactorL]
      have hpre : 0 ≤ (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - (j + 1)) := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      refine mul_le_mul_of_nonneg_left ?_ hpre
      rw [h1mp]
      dsimp only [p]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcmp hm_pos.le
    exact le_of_mul_le_mul_left hnum_le (by positivity)
  have hmax : ∀ j ≤ m, term j ≤ term k := by
    intro j hjm
    by_cases hjk : j ≤ k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
      have hasc : ∀ t, j + t ≤ k → term j ≤ term (j + t) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hjt
          exact le_trans (ih (by omega)) (hstep_le (j + t) (by omega))
      rw [hd]; exact hasc d (by omega)
    · push Not at hjk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hjk)
      have hdesc : ∀ t, k + t ≤ m → term (k + t) ≤ term k := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hkt
          exact le_trans (hstep_ge (k + t) (Nat.le_add_right k t) (by omega)) (ih (by omega))
      rw [hd]; exact hdesc d (by omega)
  have hsum_le : (1 : ℝ) ≤ ((m : ℝ) + 1) * term k := by
    conv_lhs => rw [← hsum]
    calc ∑ j ∈ Finset.range (m + 1), term j
        ≤ ∑ _j ∈ Finset.range (m + 1), term k :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = ((m : ℝ) + 1) * term k := by simp [Finset.sum_const, Nat.cast_add]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Exact identity `p^k * (1 - p)^(m - k) = exp (-m * binEntropy p)` for `p = k / m`. -/
theorem pow_mul_one_sub_pow_eq_exp_binEntropy {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    ((k : ℝ) / (m : ℝ)) ^ k * (1 - (k : ℝ) / (m : ℝ)) ^ (m - k) =
      Real.exp (-(m : ℝ) * binEntropy ((k : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (k : ℝ) / (m : ℝ)
  have h1 : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
    by_cases hk0 : k = 0
    · subst hk0; simp [p]
    · have hp : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hm_pos
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp, mul_comm]
  have h2 : (1 - p) ^ (m - k) = Real.exp (((m - k : ℕ) : ℝ) * Real.log (1 - p)) := by
    by_cases hkm : k = m
    · subst hkm; simp [p, div_self hm_pos.ne']
    · have h1p : 0 < 1 - p := by
        dsimp only [p]; rw [sub_pos, div_lt_one hm_pos]
        exact Nat.cast_lt.mpr (lt_of_le_of_ne hk hkm)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p, mul_comm]
  rw [h1, h2, ← Real.exp_add]
  congr 1
  unfold binEntropy
  rw [Nat.cast_sub hk]
  have hk_eq : (k : ℝ) = (m : ℝ) * p := by dsimp only [p]; field_simp [hm_pos.ne']
  rw [hk_eq]; ring

/-- Standard Stirling-free binomial entropy upper bound: `choose m k ≤ exp (m * H_e(k / m))`. -/
theorem choose_le_exp_binEntropy {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    (Nat.choose m k : ℝ) ≤ Real.exp ((m : ℝ) * binEntropy ((k : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set p : ℝ := (k : ℝ) / (m : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)
  have h1 : (Nat.choose m k : ℝ) * (p ^ k * (1 - p) ^ (m - k)) ≤ 1 := by
    have hb := add_pow p (1 - p) m
    rw [add_sub_cancel, one_pow] at hb
    conv_rhs => rw [hb]
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc (Nat.choose m k : ℝ) * (p ^ k * (1 - p) ^ (m - k))
        = p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ) := by ring
      _ ≤ ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) :=
          Finset.single_le_sum (f := fun j => p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ))
            (fun j _ => by have h1p : 0 ≤ 1 - p := by linarith
                           positivity) hmem
  rw [pow_mul_one_sub_pow_eq_exp_binEntropy hm hk] at h1
  have hexp_pos : 0 < Real.exp ((m : ℝ) * binEntropy p) := Real.exp_pos _
  have hmul : (Nat.choose m k : ℝ) * (Real.exp (-(m : ℝ) * binEntropy p) * Real.exp ((m : ℝ) * binEntropy p)) ≤
      1 * Real.exp ((m : ℝ) * binEntropy p) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hexp_pos.le
  rw [← Real.exp_add, show -(m : ℝ) * binEntropy p + (m : ℝ) * binEntropy p = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Uniform permutation of a weight-`k` Boolean vector equals the uniform average over all
    weight-`k` Boolean vectors. -/
theorem unif_perm_eq_avg_weight {L : ℕ} (y : Fin L → Bool) (f : (Fin L → Bool) → ℝ) :
    (FinProb.unif (Equiv.Perm (Fin L))).expect (fun π => f (fun i => y (π i))) =
      (∑ z ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun z => maskWeight z = maskWeight y), f z) /
        (Nat.choose L (maskWeight y) : ℝ) := by
  classical
  let k := maskWeight y
  let Sk : Finset (Fin L → Bool) := Finset.univ.filter (fun z => maskWeight z = k)
  have hSk_card : Sk.card = Nat.choose L k := by
    have hbij : Sk.card = (Finset.powersetCard k (Finset.univ : Finset (Fin L))).card := by
      refine Finset.card_bij (fun z _ => Finset.univ.filter (fun i : Fin L => z i = true)) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z₁ _ z₂ _ heq
        dsimp only at heq
        funext i
        have hi : i ∈ Finset.univ.filter (fun j : Fin L => z₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin L => z₂ j = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : z₁ i <;> cases h2 : z₂ i <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
        · simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and, maskWeight]
          convert hs.2 using 2; ext i; simp
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hperm_wt : ∀ π : Equiv.Perm (Fin L), maskWeight (fun i => y (π i)) = k := by
    intro π
    unfold maskWeight
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact π.injective h
    · intro j hj; refine ⟨π.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj
  let fib (z : Fin L → Bool) : Finset (Equiv.Perm (Fin L)) :=
    Finset.univ.filter (fun π => (fun i => y (π i)) = z)
  have hfib_card : ∀ z ∈ Sk, (fib z).card = (fib y).card := by
    intro z hz
    have hzk : maskWeight z = k := (Finset.mem_filter.mp hz).2
    let Ty : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => y i = true)
    let Tz : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => z i = true)
    let TyC : Finset (Fin L) := Tyᶜ
    let TzC : Finset (Fin L) := Tzᶜ
    have hc1 : Tz.card = Ty.card := hzk
    have hc2 : TzC.card = TyC.card := by
      dsimp only [TzC, TyC]; rw [Finset.card_compl, Finset.card_compl, hc1]
    let e1 : Tz ≃ Ty := (Finset.equivFin Tz).trans ((finCongr hc1).trans (Finset.equivFin Ty).symm)
    let e2 : TzC ≃ TyC := (Finset.equivFin TzC).trans ((finCongr hc2).trans (Finset.equivFin TyC).symm)
    let σ : Equiv.Perm (Fin L) :=
      { toFun := fun i => if h : i ∈ Tz then (e1 ⟨i, h⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr h⟩).1
        invFun := fun j => if h : j ∈ Ty then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ Tz
          · simp only [dif_pos h, (e1 ⟨i, h⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          · have hnot : (e2 ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ Ty :=
              Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h⟩).2
            simp only [dif_neg h, dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun j => by
          by_cases h : j ∈ Ty
          · simp only [dif_pos h, (e1.symm ⟨j, h⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
          · have hnot : (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ Tz :=
              Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).2
            simp only [dif_neg h, dif_neg hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hσ : (fun i => y (σ i)) = z := by
      funext i
      by_cases h : i ∈ Tz
      · have hzi : z i = true := (Finset.mem_filter.mp h).2
        have hyσ : y (σ i) = true := by
          have : σ i ∈ Ty := by simp only [σ, Equiv.coe_fn_mk, dif_pos h]; exact (e1 ⟨i, h⟩).2
          exact (Finset.mem_filter.mp this).2
        rw [hzi, hyσ]
      · have hzi : z i = false := by
          cases hz' : z i
          · rfl
          · exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz'⟩)
        have hnot : σ i ∉ Ty := by
          simp only [σ, Equiv.coe_fn_mk, dif_neg h]
          exact Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h⟩).2
        have hyσ : y (σ i) = false := by
          cases hy' : y (σ i)
          · rfl
          · exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩)
        rw [hzi, hyσ]
    refine Finset.card_bij (fun π _ => σ.symm.trans π) ?_ ?_ ?_
    · intro π hπ
      have hπeq : (fun i => y (π i)) = z := (Finset.mem_filter.mp hπ).2
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      have h1 := congrFun hπeq (σ.symm i)
      have h2 := congrFun hσ (σ.symm i)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
      rw [h1, ← h2]
    · intro π₁ _ π₂ _ heq
      dsimp only at heq
      apply Equiv.ext; intro i
      have := Equiv.congr_fun heq (σ i)
      simpa using this
    · intro τ hτ
      have hτeq : (fun i => y (τ i)) = y := (Finset.mem_filter.mp hτ).2
      refine ⟨σ.trans τ, ?_, by ext i; simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      have h1 := congrFun hτeq (σ i)
      have h2 := congrFun hσ i
      simpa [h1] using h2
  have hcard_tot : Fintype.card (Equiv.Perm (Fin L)) = Nat.choose L k * (fib y).card := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin L))) = Sk.biUnion fib := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff, Sk, fib, Finset.mem_filter, true_and]
      exact ⟨fun i => y (π i), hperm_wt π, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑Sk : Set (Fin L → Bool)) fib := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc Fintype.card (Equiv.Perm (Fin L))
        = (Finset.univ : Finset (Equiv.Perm (Fin L))).card := rfl
      _ = (Sk.biUnion fib).card := by rw [hpart]
      _ = ∑ z ∈ Sk, (fib z).card := Finset.card_biUnion hdisj
      _ = ∑ _z ∈ Sk, (fib y).card := Finset.sum_congr rfl hfib_card
      _ = Sk.card * (fib y).card := by simp
      _ = Nat.choose L k * (fib y).card := by rw [hSk_card]
  have hfib_pos : 0 < (fib y).card := Finset.card_pos.mpr ⟨Equiv.refl _, by simp [fib]⟩
  have hsum_f : ∑ π : Equiv.Perm (Fin L), f (fun i => y (π i)) =
      ((fib y).card : ℝ) * ∑ z ∈ Sk, f z := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin L))) = Sk.biUnion fib := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff, Sk, fib, Finset.mem_filter, true_and]
      exact ⟨fun i => y (π i), hperm_wt π, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑Sk : Set (Fin L → Bool)) fib := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hconst : ∑ π ∈ fib z, f (fun i => y (π i)) = ∑ _π ∈ fib z, f z :=
      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_card z hz]
  unfold FinProb.expect FinProb.unif
  simp only [← Finset.mul_sum, hsum_f, hcard_tot, Nat.cast_mul]
  have hfy : ((fib y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfib_pos.ne'
  have hch : (Nat.choose L k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (maskWeight_le y)).ne'
  dsimp only [Sk, k]
  field_simp [hfy, hch]

/-- **1D Uniform-Permutation Exponential Tilting Bound:**
    For `1 ≤ L`, any mask `y : Fin L → Bool` (`k = maskWeight y`, `x = k / L`), any tilt `V > 0`,
    and any nonnegative function `f : (Fin L → Bool) → ℝ`:
      `E_{π ~ Unif(S_L)}[f(y ∘ π)] ≤ (L + 1) · V^{-k} · ∑_{z : Fin L → Bool} f(z) ∏_i (if z i then V x else 1 - x)`. -/
theorem unif_perm_tilt_le {L : ℕ} (hL : 1 ≤ L) (y : Fin L → Bool) {V : ℝ} (hV : 0 < V)
    {f : (Fin L → Bool) → ℝ} (hf : ∀ z, 0 ≤ f z) :
    (FinProb.unif (Equiv.Perm (Fin L))).expect (fun π => f (fun i => y (π i))) ≤
      ((L : ℝ) + 1) * V ^ (-(maskWeight y : ℤ)) *
        ∑ z : Fin L → Bool, f z *
          ∏ i : Fin L, (if z i then V * ((maskWeight y : ℝ) / (L : ℝ)) else 1 - (maskWeight y : ℝ) / (L : ℝ)) := by
  set k := maskWeight y
  set x := (k : ℝ) / (L : ℝ)
  rw [unif_perm_eq_avg_weight]
  have hk : k ≤ L := maskWeight_le y
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) hL_pos.le
  have hx1 : x ≤ 1 := (div_le_one hL_pos).mpr (Nat.cast_le.mpr hk)
  have hmode := bin_mode_ge_inv hL hk
  have hmode_pos : 0 < (Nat.choose L k : ℝ) * x ^ k * (1 - x) ^ (L - k) :=
    lt_of_lt_of_le (by positivity) hmode
  have hprod_wt : ∀ z : Fin L → Bool, maskWeight z = k →
      ∏ i : Fin L, (if z i then V * x else 1 - x) = V ^ k * x ^ k * (1 - x) ^ (L - k) := by
    intro z hzk
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow]
    have hcomp : (Finset.univ.filter (fun i : Fin L => z i = true)).card +
        (Finset.univ.filter (fun i : Fin L => ¬ z i = true)).card = L := by
      simpa [Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
          (p := fun i : Fin L => z i = true)
    have hc1 : (Finset.univ.filter (fun i : Fin L => z i = true)).card = k := hzk
    have hc2 : (Finset.univ.filter (fun i : Fin L => ¬ z i = true)).card = L - k := by omega
    rw [hc1, hc2, mul_assoc]
  let Sk : Finset (Fin L → Bool) := Finset.univ.filter (fun z => maskWeight z = k)
  have hsum_sub :
      (∑ z ∈ Sk, f z) * (V ^ k * x ^ k * (1 - x) ^ (L - k)) ≤
      ∑ z : Fin L → Bool, f z * ∏ i : Fin L, (if z i then V * x else 1 - x) := by
    rw [Finset.sum_mul]
    calc ∑ z ∈ Sk, f z * (V ^ k * x ^ k * (1 - x) ^ (L - k))
        = ∑ z ∈ Sk, f z * ∏ i : Fin L, (if z i then V * x else 1 - x) :=
          Finset.sum_congr rfl fun z hz => by rw [hprod_wt z (Finset.mem_filter.mp hz).2]
      _ ≤ ∑ z : Fin L → Bool, f z * ∏ i : Fin L, (if z i then V * x else 1 - x) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun z => ?_
          refine mul_nonneg (hf z) (Finset.prod_nonneg fun i _ => ?_)
          split_ifs <;> nlinarith
  have hch_pos : 0 < (Nat.choose L k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hwt_pos : 0 < x ^ k * (1 - x) ^ (L - k) := by
    by_contra hle; push Not at hle
    have : (Nat.choose L k : ℝ) * x ^ k * (1 - x) ^ (L - k) ≤ 0 := by nlinarith
    linarith
  have hVk_inv : V ^ (-(k : ℤ)) * V ^ k = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hV.ne')]
  have hdiv_le : ((Nat.choose L k : ℝ) * x ^ k * (1 - x) ^ (L - k))⁻¹ ≤ (L : ℝ) + 1 := by
    rw [inv_le_comm₀ hmode_pos (by positivity)]
    simpa [one_div] using hmode
  calc (∑ z ∈ Sk, f z) / (Nat.choose L k : ℝ)
      = ((Nat.choose L k : ℝ) * x ^ k * (1 - x) ^ (L - k))⁻¹ * V ^ (-(k : ℤ)) *
          ((∑ z ∈ Sk, f z) * (V ^ k * x ^ k * (1 - x) ^ (L - k))) := by
        have hne2 : x ^ k * (1 - x) ^ (L - k) ≠ 0 := hwt_pos.ne'
        calc (∑ z ∈ Sk, f z) / (Nat.choose L k : ℝ)
            = (∑ z ∈ Sk, f z) / (Nat.choose L k : ℝ) *
                ((V ^ (-(k : ℤ)) * V ^ k) * ((x ^ k * (1 - x) ^ (L - k))⁻¹ * (x ^ k * (1 - x) ^ (L - k)))) := by
              rw [hVk_inv, inv_mul_cancel₀ hne2, mul_one, mul_one]
          _ = _ := by
              rw [mul_assoc (Nat.choose L k : ℝ), mul_inv, div_eq_mul_inv]; ring
    _ ≤ ((L : ℝ) + 1) * V ^ (-(k : ℤ)) *
          ∑ z : Fin L → Bool, f z * ∏ i : Fin L, (if z i then V * x else 1 - x) := by
        have hnn_sum : 0 ≤ (∑ z ∈ Sk, f z) * (V ^ k * x ^ k * (1 - x) ^ (L - k)) :=
          mul_nonneg (Finset.sum_nonneg fun z _ => hf z) (mul_nonneg (mul_nonneg (pow_nonneg hV.le k) (pow_nonneg hx0 k)) (pow_nonneg (by linarith) (L - k)))
        have hnn_V : 0 ≤ V ^ (-(k : ℤ)) := zpow_nonneg hV.le _
        have h1 : ((Nat.choose L k : ℝ) * x ^ k * (1 - x) ^ (L - k))⁻¹ * V ^ (-(k : ℤ)) ≤
            ((L : ℝ) + 1) * V ^ (-(k : ℤ)) := mul_le_mul_of_nonneg_right hdiv_le hnn_V
        exact le_trans (mul_le_mul_of_nonneg_right h1 hnn_sum)
          (mul_le_mul_of_nonneg_left hsum_sub (by positivity))

/-- **2D Uniform-Permutation Exponential Tilting Bound** (instant Fubini corollary of 1D). -/
theorem unif_perm_tilt2_le {LA LB : ℕ} (hLA : 1 ≤ LA) (hLB : 1 ≤ LB)
    (yA : Fin LA → Bool) (yB : Fin LB → Bool) {V W : ℝ} (hV : 0 < V) (hW : 0 < W)
    {f : (Fin LA → Bool) → (Fin LB → Bool) → ℝ} (hf : ∀ zA zB, 0 ≤ f zA zB) :
    ((FinProb.unif (Equiv.Perm (Fin LA))).prod (FinProb.unif (Equiv.Perm (Fin LB)))).expect
        (fun p => f (fun i => yA (p.1 i)) (fun j => yB (p.2 j))) ≤
      ((LA : ℝ) + 1) * ((LB : ℝ) + 1) * V ^ (-(maskWeight yA : ℤ)) * W ^ (-(maskWeight yB : ℤ)) *
        ∑ zA : Fin LA → Bool, ∑ zB : Fin LB → Bool,
          f zA zB *
            (∏ i : Fin LA, if zA i then V * ((maskWeight yA : ℝ) / (LA : ℝ)) else 1 - (maskWeight yA : ℝ) / (LA : ℝ)) *
            (∏ j : Fin LB, if zB j then W * ((maskWeight yB : ℝ) / (LB : ℝ)) else 1 - (maskWeight yB : ℝ) / (LB : ℝ)) := by
  set kA := maskWeight yA
  set kB := maskWeight yB
  set u := (kA : ℝ) / (LA : ℝ)
  set v := (kB : ℝ) / (LB : ℝ)
  rw [FinProb.prod_expect_iter]
  have h1 : ∀ πA : Equiv.Perm (Fin LA),
      (FinProb.unif (Equiv.Perm (Fin LB))).expect (fun πB => f (fun i => yA (πA i)) (fun j => yB (πB j))) ≤
        ((LB : ℝ) + 1) * W ^ (-(kB : ℤ)) *
          ∑ zB : Fin LB → Bool, f (fun i => yA (πA i)) zB * ∏ j : Fin LB, (if zB j then W * v else 1 - v) :=
    fun πA => unif_perm_tilt_le hLB yB hW (fun zB => hf _ zB)
  have h2 := (FinProb.unif (Equiv.Perm (Fin LA))).expect_mono h1
  rw [FinProb.expect_const_mul, FinProb.expect_sum] at h2
  have hLA_pos : (0 : ℝ) < LA := Nat.cast_pos.mpr (by omega)
  have hLB_pos : (0 : ℝ) < LB := Nat.cast_pos.mpr (by omega)
  have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg kB) hLB_pos.le
  have hv1 : v ≤ 1 := (div_le_one hLB_pos).mpr (Nat.cast_le.mpr (maskWeight_le yB))
  have h3 : ∀ zB : Fin LB → Bool,
      (FinProb.unif (Equiv.Perm (Fin LA))).expect
          (fun πA => f (fun i => yA (πA i)) zB * ∏ j : Fin LB, (if zB j then W * v else 1 - v)) ≤
      ((LA : ℝ) + 1) * V ^ (-(kA : ℤ)) *
        ∑ zA : Fin LA → Bool,
          (f zA zB * ∏ j : Fin LB, (if zB j then W * v else 1 - v)) *
            ∏ i : Fin LA, (if zA i then V * u else 1 - u) := by
    intro zB
    dsimp only [kA, u]
    refine unif_perm_tilt_le hLA yA hV (f := fun zA => f zA zB * ∏ j : Fin LB, (if zB j then W * v else 1 - v))
      fun zA => ?_
    refine mul_nonneg (hf zA zB) (Finset.prod_nonneg fun j _ => ?_)
    split_ifs <;> nlinarith
  have h4 := le_trans h2 (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun zB _ => h3 zB) (by positivity))
  refine le_trans h4 (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hr : ∀ zA : Fin LA → Bool, ∀ zB : Fin LB → Bool,
      (f zA zB * ∏ j : Fin LB, (if zB j then W * v else 1 - v)) *
          (∏ i : Fin LA, if zA i then V * u else 1 - u) =
      f zA zB * (∏ i : Fin LA, if zA i then V * u else 1 - u) *
        (∏ j : Fin LB, if zB j then W * v else 1 - v) := fun _ _ => by ring
  simp_rw [hr]; ring

/-! ### 5. Lemma 5.1 (4-Line AM-GM Strong Concavity — Lemma 12 for `RS-pairs(1/2, 7, 6)`) -/

theorem pAB_pos {q V W u v : ℝ} (hq0 : 0 < q) (hV : 0 < V) (hW : 0 < W)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < pAB q V W u v := by
  unfold pAB
  have hmin : 0 < min (min 1 (q * V)) (min (q * W) (V * W)) := by
    exact lt_min (lt_min one_pos (mul_pos hq0 hV)) (lt_min (mul_pos hq0 hW) (mul_pos hV hW))
  set m := min (min 1 (q * V)) (min (q * W) (V * W))
  have hm1 : m ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : m ≤ q * V := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : m ≤ q * W := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm4 : m ≤ V * W := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1u : 0 ≤ 1 - u := by linarith
  have h1v : 0 ≤ 1 - v := by linarith
  have hge : m * ((1 - u) * (1 - v) + u * (1 - v) + (1 - u) * v + u * v) ≤
      (1 - u) * (1 - v) + q * V * u * (1 - v) + q * W * (1 - u) * v + V * W * u * v := by
    have t1 : m * ((1 - u) * (1 - v)) ≤ 1 * ((1 - u) * (1 - v)) :=
      mul_le_mul_of_nonneg_right hm1 (mul_nonneg h1u h1v)
    have t2 : m * (u * (1 - v)) ≤ (q * V) * (u * (1 - v)) :=
      mul_le_mul_of_nonneg_right hm2 (mul_nonneg hu0 h1v)
    have t3 : m * ((1 - u) * v) ≤ (q * W) * ((1 - u) * v) :=
      mul_le_mul_of_nonneg_right hm3 (mul_nonneg h1u hv0)
    have t4 : m * (u * v) ≤ (V * W) * (u * v) :=
      mul_le_mul_of_nonneg_right hm4 (mul_nonneg hu0 hv0)
    linarith
  have hsum1 : (1 - u) * (1 - v) + u * (1 - v) + (1 - u) * v + u * v = 1 := by ring
  rw [hsum1, mul_one] at hge
  linarith

theorem pAA_ge_amgm {q V u : ℝ} (hq1 : q < 1) :
    ((1 + q) / 2) * (1 - u + V * u) ^ 2 ≤ pAA q V u := by
  unfold pAA
  have hsq : 0 ≤ ((1 - u) - V * u) ^ 2 := sq_nonneg _
  have h1mq : 0 ≤ 1 - q := by linarith
  nlinarith

theorem pAA_pos {q V u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : 0 < V)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < pAA q V u := by
  have hge := pAA_ge_amgm (V := V) (u := u) hq1
  have hlin : 0 < 1 - u + V * u := by
    have : min 1 V ≤ 1 - u + V * u := by
      have h1 : min 1 V ≤ 1 := min_le_left _ _
      have h2 : min 1 V ≤ V := min_le_right _ _
      nlinarith
    linarith [lt_min one_pos hV]
  have : 0 < ((1 + q) / 2) * (1 - u + V * u) ^ 2 := by positivity
  linarith

/-- Elementary 1D strong concavity upper bound on a closed interval `[a, b]` using ONLY
    `ContinuousOn`, first/second derivatives on `(a, b)`, and `monotoneOn_of_deriv_nonneg`. -/
theorem strong_concave_le_quad {f f' : ℝ → ℝ} {a b t0 C : ℝ}
    (ha : a < t0) (hb : t0 < b) (hC : 0 < C)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.Ioo a b, ∃ d2, HasDerivAt f' d2 t ∧ d2 ≤ -C) :
    ∀ t ∈ Set.Icc a b, f t ≤ f t0 + (f' t0) ^ 2 / (2 * C) := by
  let h : ℝ → ℝ := fun t => f t - (f t0 + f' t0 * (t - t0) - (C / 2) * (t - t0) ^ 2)
  let h' : ℝ → ℝ := fun t => f' t - (f' t0 - C * (t - t0))
  have hh_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt h (h' t) t := by
    intro t ht
    have hq : HasDerivAt (fun s : ℝ => f t0 + f' t0 * (s - t0) - (C / 2) * (s - t0) ^ 2)
        (f' t0 - C * (t - t0)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
      have h2 : HasDerivAt (fun s : ℝ => f t0 + f' t0 * (s - t0)) (f' t0) t := by
        have := (hasDerivAt_const t (f t0)).add (h1.const_mul (f' t0))
        convert this using 1; ring
      have h3 : HasDerivAt (fun s : ℝ => (C / 2) * (s - t0) ^ 2) (C * (t - t0)) t := by
        have := (h1.pow 2).const_mul (C / 2)
        convert this using 1; ring
      exact h2.sub h3
    exact (hf' t ht).sub hq
  have hh'_anti : AntitoneOn h' (Set.Ioo a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
    · intro t ht
      obtain ⟨d2, hd2, _⟩ := hf'' t ht
      have hlin : HasDerivAt (fun s : ℝ => f' t0 - C * (s - t0)) (-C) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
        have := (hasDerivAt_const t (f' t0)).sub (h1.const_mul C)
        convert this using 1; ring
      exact (hd2.sub hlin).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d2, hd2, _⟩ := hf'' t (interior_subset ht)
      have hlin : HasDerivAt (fun s : ℝ => f' t0 - C * (s - t0)) (-C) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
        have := (hasDerivAt_const t (f' t0)).sub (h1.const_mul C)
        convert this using 1; ring
      exact (hd2.sub hlin).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d2, hd2, hle⟩ := hf'' t (interior_subset ht)
      have hlin : HasDerivAt (fun s : ℝ => f' t0 - C * (s - t0)) (-C) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
        have := (hasDerivAt_const t (f' t0)).sub (h1.const_mul C)
        convert this using 1; ring
      have hd : HasDerivAt h' (d2 - (-C)) t := hd2.sub hlin
      rw [hd.deriv]
      linarith
  have hh_cont : ContinuousOn h (Set.Icc a b) := by
    refine hcont.sub ?_
    fun_prop
  have hh0 : h t0 = 0 := by simp [h]
  have hh'0 : h' t0 = 0 := by simp [h']
  have hh_le_zero : ∀ t ∈ Set.Icc a b, h t ≤ 0 := by
    intro t ht
    by_cases hle : t ≤ t0
    · have hmono : MonotoneOn h (Set.Icc a t0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a t0)
        · exact hh_cont.mono (Set.Icc_subset_Icc_right hb.le)
        · intro s hs
          rw [interior_Icc] at hs
          exact (hh_deriv s ⟨hs.1, lt_trans hs.2 hb⟩).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hh_deriv s ⟨hs.1, lt_trans hs.2 hb⟩).deriv]
          have := hh'_anti ⟨hs.1, lt_trans hs.2 hb⟩ ⟨ha, hb⟩ hs.2.le
          linarith [hh'0]
      have := hmono ⟨ht.1, hle⟩ ⟨ha.le, le_rfl⟩ hle
      linarith [hh0]
    · push Not at hle
      have hanti : AntitoneOn h (Set.Icc t0 b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t0 b)
        · exact hh_cont.mono (Set.Icc_subset_Icc_left ha.le)
        · intro s hs
          rw [interior_Icc] at hs
          exact (hh_deriv s ⟨lt_trans ha hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hh_deriv s ⟨lt_trans ha hs.1, hs.2⟩).deriv]
          have := hh'_anti ⟨ha, hb⟩ ⟨lt_trans ha hs.1, hs.2⟩ hs.1.le
          linarith [hh'0]
      have := hanti ⟨le_rfl, hb.le⟩ ⟨hle.le, ht.2⟩ hle.le
      linarith [hh0]
  intro t ht
  have hht := hh_le_zero t ht
  dsimp only [h] at hht
  have hsq : 0 ≤ (C / 2) * ((t - t0) - f' t0 / C) ^ 2 := by positivity
  have hid : f' t0 * (t - t0) - (C / 2) * (t - t0) ^ 2 =
      (f' t0) ^ 2 / (2 * C) - (C / 2) * ((t - t0) - f' t0 / C) ^ 2 := by
    field_simp [hC.ne']; ring
  linarith

/-- Standalone AM-GM AA-curvature bound for Lemma 5.1 / Lemma 12. -/
private theorem lemma12_AA_curv_le {q V u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hVpos : 0 < V)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (1 / 4) * (((1 - 2 * q * V + V ^ 2) / 2 * pAA q V u -
        dPAAdt q V u * dPAAdt q V u) / pAA q V u ^ 2) ≤
      ((1 - q) / (4 * (1 + q)) * max V V⁻¹) / (u * (1 - u)) := by
  have h1mu : 0 < 1 - u := by linarith
  have hAA_pos := pAA_pos hq0 hq1 hVpos hu0.le hu1.le
  have hnum_id : (1 - 2 * q * V + V ^ 2) / 2 * pAA q V u - dPAAdt q V u * dPAAdt q V u =
      V ^ 2 * (1 - q ^ 2) - ((1 - 2 * q * V + V ^ 2) / 2) * pAA q V u := by
    unfold pAA dPAAdt; ring
  have h1mq2 : 0 ≤ 1 - q ^ 2 := by
    have : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [this]; exact mul_nonneg (by linarith) (by linarith)
  have hA_pos : 0 ≤ 1 - 2 * q * V + V ^ 2 := by
    have : 1 - 2 * q * V + V ^ 2 = (V - q) ^ 2 + (1 - q ^ 2) := by ring
    rw [this]; exact add_nonneg (sq_nonneg _) h1mq2
  have hnum_le : (1 - 2 * q * V + V ^ 2) / 2 * pAA q V u - dPAAdt q V u * dPAAdt q V u ≤
      V ^ 2 * (1 - q ^ 2) := by
    rw [hnum_id]
    have : 0 ≤ ((1 - 2 * q * V + V ^ 2) / 2) * pAA q V u := mul_nonneg (by linarith) hAA_pos.le
    linarith
  have hmin_pos : 0 < min 1 V := lt_min one_pos hVpos
  have hden_ge : ((1 + q) ^ 2 / 4) * (4 * V * u * (1 - u) * min 1 V ^ 2) ≤ pAA q V u ^ 2 := by
    have h1 := pAA_ge_amgm (V := V) (u := u) hq1
    have hsq1 : (((1 + q) / 2) * (1 - u + V * u) ^ 2) ^ 2 ≤ pAA q V u ^ 2 := by
      have hnn : 0 ≤ ((1 + q) / 2) * (1 - u + V * u) ^ 2 := by positivity
      exact pow_le_pow_left₀ hnn h1 2
    have ham1 : 4 * V * u * (1 - u) ≤ (1 - u + V * u) ^ 2 := by
      have hdiff : (1 - u + V * u) ^ 2 - 4 * V * u * (1 - u) = ((1 - u) - V * u) ^ 2 := by ring
      have hsq := sq_nonneg ((1 - u) - V * u)
      linarith
    have ham2 : min 1 V ≤ 1 - u + V * u := by
      calc min 1 V = (1 - u) * min 1 V + u * min 1 V := by ring
        _ ≤ (1 - u) * 1 + u * V :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left 1 V) h1mu.le)
            (mul_le_mul_of_nonneg_left (min_le_right 1 V) hu0.le)
        _ = 1 - u + V * u := by ring
    have ham2_sq : min 1 V ^ 2 ≤ (1 - u + V * u) ^ 2 := pow_le_pow_left₀ hmin_pos.le ham2 2
    have hpow4 : 4 * V * u * (1 - u) * min 1 V ^ 2 ≤ (1 - u + V * u) ^ 4 := by
      have hnn2 : 0 ≤ min 1 V ^ 2 := sq_nonneg _
      calc 4 * V * u * (1 - u) * min 1 V ^ 2
          ≤ (1 - u + V * u) ^ 2 * (1 - u + V * u) ^ 2 := mul_le_mul ham1 ham2_sq hnn2 (sq_nonneg _)
        _ = (1 - u + V * u) ^ 4 := by ring
    calc ((1 + q) ^ 2 / 4) * (4 * V * u * (1 - u) * min 1 V ^ 2)
        ≤ ((1 + q) ^ 2 / 4) * (1 - u + V * u) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (div_nonneg (sq_nonneg _) (by norm_num))
      _ = (((1 + q) / 2) * (1 - u + V * u) ^ 2) ^ 2 := by ring
      _ ≤ pAA q V u ^ 2 := hsq1
  have h1pq : 0 < 1 + q := by linarith
  have hden_lb_pos : 0 < ((1 + q) ^ 2 / 4) * (4 * V * u * (1 - u) * min 1 V ^ 2) :=
    mul_pos (div_pos (sq_pos_of_pos h1pq) (by norm_num))
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hVpos) hu0) h1mu) (sq_pos_of_pos hmin_pos))
  have hV_min : V / min 1 V ^ 2 = max V V⁻¹ := by
    rcases le_total 1 V with h1V | hV1
    · rw [min_eq_left h1V, max_eq_left (le_trans (inv_le_one_of_one_le₀ h1V) h1V)]
      norm_num
    · rw [min_eq_right hV1, max_eq_right (le_trans hV1 ((one_le_inv₀ hVpos).mpr hV1))]
      field_simp [hVpos.ne']
  have hquot_le : (1 / 4) * (((1 - 2 * q * V + V ^ 2) / 2 * pAA q V u -
      dPAAdt q V u * dPAAdt q V u) / pAA q V u ^ 2) ≤
      (1 / 4) * ((V ^ 2 * (1 - q ^ 2)) / (((1 + q) ^ 2 / 4) * (4 * V * u * (1 - u) * min 1 V ^ 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ((1 - 2 * q * V + V ^ 2) / 2 * pAA q V u - dPAAdt q V u * dPAAdt q V u) / pAA q V u ^ 2
        ≤ (V ^ 2 * (1 - q ^ 2)) / pAA q V u ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ ≤ (V ^ 2 * (1 - q ^ 2)) / (((1 + q) ^ 2 / 4) * (4 * V * u * (1 - u) * min 1 V ^ 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg V) h1mq2) hden_lb_pos hden_ge
  refine le_trans hquot_le (le_of_eq ?_)
  rw [← hV_min]
  field_simp [hVpos.ne', hmin_pos.ne', h1pq.ne', hu0.ne', h1mu.ne']; ring

/-- **Lemma 5.1 (4-Line AM-GM Strong Concavity — Lemma 12 for `RS-pairs(1/2, 7, 6)`):**
    For `0 < q < 1`, `0 < x < 1`, `V, W ≥ q` with `c_AA(q, V) > 0`, and ANY interior reference
    point `t0` with `u0, v0 ∈ (0, 1)`, for EVERY `t` with `u = x + t/2, v = x - t/2 ∈ [0, 1]`:
      `G2PlusHe q V W x t ≤ G2PlusHe q V W x t0 + (dG2PlusHe q V W x t0)^2 * x*(1-x) / (4 * cAA q V)`. -/
theorem lemma12_amgm_strong_concave {q V W x t0 : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hV : q ≤ V) (hW : q ≤ W) (hcAA : 0 < cAA q V)
    (hu0_pos : 0 < x + t0 / 2) (hu0_lt : x + t0 / 2 < 1)
    (hv0_pos : 0 < x - t0 / 2) (hv0_lt : x - t0 / 2 < 1) :
    ∀ t : ℝ, 0 ≤ x + t / 2 → x + t / 2 ≤ 1 → 0 ≤ x - t / 2 → x - t / 2 ≤ 1 →
      G2PlusHe q V W x t ≤
        G2PlusHe q V W x t0 +
          (dG2PlusHe q V W x t0) ^ 2 * (x * (1 - x)) / (4 * cAA q V) := by
  have hVpos : 0 < V := lt_of_lt_of_le hq0 hV
  have hWpos : 0 < W := lt_of_lt_of_le hq0 hW
  let tlim : ℝ := 2 * min x (1 - x)
  have htlim_pos : 0 < tlim := by dsimp [tlim]; linarith [lt_min hx0 (show 0 < 1 - x by linarith)]
  have ht0_mem : t0 ∈ Set.Ioo (-tlim) tlim := by
    constructor <;> dsimp [tlim]
    · have : min x (1 - x) ≤ x := min_le_left _ _
      have : min x (1 - x) ≤ 1 - x := min_le_right _ _
      rcases le_total x (1 - x) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · rcases le_total x (1 - x) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  have hbounds : ∀ t ∈ Set.Icc (-tlim) tlim,
      0 ≤ x + t / 2 ∧ x + t / 2 ≤ 1 ∧ 0 ≤ x - t / 2 ∧ x - t / 2 ≤ 1 := by
    intro t ht
    have h1 : min x (1 - x) ≤ x := min_le_left _ _
    have h2 : min x (1 - x) ≤ 1 - x := min_le_right _ _
    have htl : -(2 * min x (1 - x)) ≤ t := ht.1
    have htr : t ≤ 2 * min x (1 - x) := ht.2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbounds_open : ∀ t ∈ Set.Ioo (-tlim) tlim,
      0 < x + t / 2 ∧ x + t / 2 < 1 ∧ 0 < x - t / 2 ∧ x - t / 2 < 1 := by
    intro t ht
    have h1 : min x (1 - x) ≤ x := min_le_left _ _
    have h2 : min x (1 - x) ≤ 1 - x := min_le_right _ _
    have htl : -(2 * min x (1 - x)) < t := ht.1
    have htr : t < 2 * min x (1 - x) := ht.2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcont : ContinuousOn (fun t => G2PlusHe q V W x t) (Set.Icc (-tlim) tlim) := by
    unfold G2PlusHe
    have hcu : Continuous (fun t : ℝ => x + t / 2) := by fun_prop
    have hcv : Continuous (fun t : ℝ => x - t / 2) := by fun_prop
    have hAB_c : ContinuousOn (fun t => Real.log (pAB q V W (x + t / 2) (x - t / 2))) (Set.Icc (-tlim) tlim) := by
      intro t ht
      have hb := hbounds t ht
      have hp : pAB q V W (x + t / 2) (x - t / 2) ≠ 0 :=
        (pAB_pos hq0 hVpos hWpos hb.1 hb.2.1 hb.2.2.1 hb.2.2.2).ne'
      have hc : Continuous (fun s => pAB q V W (x + s / 2) (x - s / 2)) := by unfold pAB; fun_prop
      have hca : ContinuousAt (fun s => Real.log (pAB q V W (x + s / 2) (x - s / 2))) t :=
        ContinuousAt.comp (g := Real.log) (f := fun s => pAB q V W (x + s / 2) (x - s / 2))
          (Real.continuousAt_log hp) hc.continuousAt
      exact hca.continuousWithinAt
    have hAA_c : ContinuousOn (fun t => Real.log (pAA q V (x + t / 2))) (Set.Icc (-tlim) tlim) := by
      intro t ht
      have hb := hbounds t ht
      have hp : pAA q V (x + t / 2) ≠ 0 := (pAA_pos hq0 hq1 hVpos hb.1 hb.2.1).ne'
      have hc : Continuous (fun s => pAA q V (x + s / 2)) := by unfold pAA; fun_prop
      have hca : ContinuousAt (fun s => Real.log (pAA q V (x + s / 2))) t :=
        ContinuousAt.comp (g := Real.log) (f := fun s => pAA q V (x + s / 2))
          (Real.continuousAt_log hp) hc.continuousAt
      exact hca.continuousWithinAt
    have hHu : ContinuousOn (fun t => binEntropy (x + t / 2)) (Set.Icc (-tlim) tlim) :=
      continuousOn_binEntropy.comp hcu.continuousOn fun t ht => ⟨(hbounds t ht).1, (hbounds t ht).2.1⟩
    have hHv : ContinuousOn (fun t => binEntropy (x - t / 2)) (Set.Icc (-tlim) tlim) :=
      continuousOn_binEntropy.comp hcv.continuousOn fun t ht => ⟨(hbounds t ht).2.2.1, (hbounds t ht).2.2.2⟩
    refine (((((continuousOn_const.mul hAB_c).add (continuousOn_const.mul hAA_c)).sub ?_).sub ?_).add
      ((hHu.add hHv).div_const 2))
    · fun_prop
    · fun_prop
  have hderiv1 : ∀ t ∈ Set.Ioo (-tlim) tlim,
      HasDerivAt (fun s => G2PlusHe q V W x s) (dG2PlusHe q V W x t) t := by
    intro t ht
    have hb := hbounds_open t ht
    set u := x + t / 2
    set v := x - t / 2
    have hu_d : HasDerivAt (fun s : ℝ => x + s / 2) (1 / 2) t := by
      have := (hasDerivAt_const t x).add ((hasDerivAt_id t).div_const 2)
      convert this using 1; ring
    have hv_d : HasDerivAt (fun s : ℝ => x - s / 2) (-1 / 2) t := by
      have := (hasDerivAt_const t x).sub ((hasDerivAt_id t).div_const 2)
      convert this using 1; ring
    have h1u : HasDerivAt (fun s : ℝ => 1 - (x + s / 2)) (-1 / 2) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub hu_d
      convert this using 1; ring
    have h1v : HasDerivAt (fun s : ℝ => 1 - (x - s / 2)) (1 / 2) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub hv_d
      convert this using 1; ring
    have hPAB_d : HasDerivAt (fun s => pAB q V W (x + s / 2) (x - s / 2)) (dPABdt q V W u v) t := by
      unfold pAB dPABdt
      have hd := (((h1u.mul h1v).add (((hu_d.const_mul (q * V)).mul h1v))).add
        (((h1u.const_mul (q * W)).mul hv_d))).add ((hu_d.const_mul (V * W)).mul hv_d)
      convert hd using 1; dsimp only [u, v]; ring
    have hPAA_d : HasDerivAt (fun s => pAA q V (x + s / 2)) (dPAAdt q V u) t := by
      unfold pAA dPAAdt
      have hd := (((h1u.pow 2).add (((hu_d.const_mul (2 * q * V)).mul h1u))).add
        ((hu_d.pow 2).const_mul (V ^ 2)))
      convert hd using 1; dsimp only [u]; ring
    have hAB_pos := pAB_pos hq0 hVpos hWpos hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.le
    have hAA_pos := pAA_pos hq0 hq1 hVpos hb.1.le hb.2.1.le
    have hlogAB : HasDerivAt (fun s => Real.log (pAB q V W (x + s / 2) (x - s / 2)))
        (dPABdt q V W u v / pAB q V W u v) t := hPAB_d.log hAB_pos.ne'
    have hlogAA : HasDerivAt (fun s => Real.log (pAA q V (x + s / 2)))
        (dPAAdt q V u / pAA q V u) t := hPAA_d.log hAA_pos.ne'
    have hHu : HasDerivAt (fun s => binEntropy (x + s / 2)) ((Real.log (1 - u) - Real.log u) * (1 / 2)) t :=
      HasDerivAt.comp t (hasDerivAt_binEntropy hb.1 hb.2.1) hu_d
    have hHv : HasDerivAt (fun s => binEntropy (x - s / 2)) ((Real.log (1 - v) - Real.log v) * (-1 / 2)) t :=
      HasDerivAt.comp t (hasDerivAt_binEntropy hb.2.2.1 hb.2.2.2) hv_d
    have hlinV : HasDerivAt (fun s => (7 / 2) * (x + s / 2) * Real.log V) ((7 / 4) * Real.log V) t := by
      have := (hu_d.const_mul (7 / 2)).mul_const (Real.log V)
      convert this using 1; ring
    have hlinW : HasDerivAt (fun s => 3 * (x - s / 2) * Real.log W) (-(3 / 2) * Real.log W) t := by
      have := (hv_d.const_mul 3).mul_const (Real.log W)
      convert this using 1; ring
    have htot := (((((hlogAB.const_mul 3).add (hlogAA.const_mul (1 / 4))).sub hlinV).sub hlinW).add
      ((hHu.add hHv).div_const 2))
    convert htot using 1
    unfold dG2PlusHe; ring
  have hC_pos : 0 < 2 * cAA q V / (x * (1 - x)) := by
    have : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    positivity
  have hderiv2 : ∀ t ∈ Set.Ioo (-tlim) tlim,
      ∃ d2, HasDerivAt (fun s => dG2PlusHe q V W x s) d2 t ∧
        d2 ≤ -(2 * cAA q V / (x * (1 - x))) := by
    intro t ht
    have hb := hbounds_open t ht
    set u := x + t / 2
    set v := x - t / 2
    have hu_d : HasDerivAt (fun s : ℝ => x + s / 2) (1 / 2) t := by
      have := (hasDerivAt_const t x).add ((hasDerivAt_id t).div_const 2)
      convert this using 1; ring
    have hv_d : HasDerivAt (fun s : ℝ => x - s / 2) (-1 / 2) t := by
      have := (hasDerivAt_const t x).sub ((hasDerivAt_id t).div_const 2)
      convert this using 1; ring
    have h1u : HasDerivAt (fun s : ℝ => 1 - (x + s / 2)) (-1 / 2) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub hu_d
      convert this using 1; ring
    have h1v : HasDerivAt (fun s : ℝ => 1 - (x - s / 2)) (1 / 2) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub hv_d
      convert this using 1; ring
    have hPAB_d : HasDerivAt (fun s => pAB q V W (x + s / 2) (x - s / 2)) (dPABdt q V W u v) t := by
      unfold pAB dPABdt
      have hd := (((h1u.mul h1v).add (((hu_d.const_mul (q * V)).mul h1v))).add
        (((h1u.const_mul (q * W)).mul hv_d))).add ((hu_d.const_mul (V * W)).mul hv_d)
      convert hd using 1; dsimp only [u, v]; ring
    have hPAB'' : HasDerivAt (fun s => dPABdt q V W (x + s / 2) (x - s / 2))
        (-(1 - q * V - q * W + V * W) / 2) t := by
      unfold dPABdt
      have hd := (((h1v.mul_const (q * V - 1)).add (hv_d.mul_const (V * W - q * W))).sub
        ((h1u.mul_const (q * W - 1)).add (hu_d.mul_const (V * W - q * V)))).div_const 2
      convert hd using 1; ring
    have hPAA_d : HasDerivAt (fun s => pAA q V (x + s / 2)) (dPAAdt q V u) t := by
      unfold pAA dPAAdt
      have hd := (((h1u.pow 2).add (((hu_d.const_mul (2 * q * V)).mul h1u))).add
        ((hu_d.pow 2).const_mul (V ^ 2)))
      convert hd using 1; dsimp only [u]; ring
    have hPAA'' : HasDerivAt (fun s => dPAAdt q V (x + s / 2)) ((1 - 2 * q * V + V ^ 2) / 2) t := by
      unfold dPAAdt
      have hd := (h1u.mul_const (q * V - 1)).add (hu_d.mul_const (V ^ 2 - q * V))
      convert hd using 1; ring
    have hAB_pos := pAB_pos hq0 hVpos hWpos hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.le
    have hAA_pos := pAA_pos hq0 hq1 hVpos hb.1.le hb.2.1.le
    have hqAB := hPAB''.div hPAB_d hAB_pos.ne'
    have hqAA := hPAA''.div hPAA_d hAA_pos.ne'
    have h1mu : 0 < 1 - u := by linarith
    have h1mv : 0 < 1 - v := by linarith
    have hlu : HasDerivAt (fun s => Real.log (x + s / 2)) (1 / (2 * u)) t := by
      have := hu_d.log hb.1.ne'; convert this using 1; exact (div_div 1 2 u).symm
    have hlov : HasDerivAt (fun s => Real.log (1 - (x - s / 2))) (1 / (2 * (1 - v))) t := by
      have := h1v.log h1mv.ne'; convert this using 1; exact (div_div 1 2 (1 - v)).symm
    have hlou : HasDerivAt (fun s => Real.log (1 - (x + s / 2))) (-1 / (2 * (1 - u))) t := by
      have := h1u.log h1mu.ne'; convert this using 1; exact (div_div (-1) 2 (1 - u)).symm
    have hlv : HasDerivAt (fun s => Real.log (x - s / 2)) (-1 / (2 * v)) t := by
      have := hv_d.log hb.2.2.1.ne'; convert this using 1; exact (div_div (-1) 2 v).symm
    have hkl : HasDerivAt (fun s => (Real.log (x + s / 2) + Real.log (1 - (x - s / 2)) -
        Real.log (1 - (x + s / 2)) - Real.log (x - s / 2)) / 4)
        (1 / (8 * u * (1 - u)) + 1 / (8 * v * (1 - v))) t := by
      have := (((hlu.add hlov).sub hlou).sub hlv).div_const 4
      convert this using 1
      field_simp [hb.1.ne', h1mu.ne', hb.2.2.1.ne', h1mv.ne']; ring
    have htot := (((((hqAB.const_mul 3).add (hqAA.const_mul (1 / 4))).sub
      (hasDerivAt_const t ((7 / 4) * Real.log V))).add (hasDerivAt_const t ((3 / 2) * Real.log W))).sub hkl)
    let g'' : ℝ :=
      3 * ((-(1 - q * V - q * W + V * W) / 2 * pAB q V W u v -
          dPABdt q V W u v * dPABdt q V W u v) / pAB q V W u v ^ 2) +
      (1 / 4) * (((1 - 2 * q * V + V ^ 2) / 2 * pAA q V u -
          dPAAdt q V u * dPAAdt q V u) / pAA q V u ^ 2) -
      (1 / (8 * u * (1 - u)) + 1 / (8 * v * (1 - v)))
    refine ⟨g'', ?_, ?_⟩
    · convert htot using 1; dsimp only [g'', u, v]; ring
    · -- Step 1: AB curvature ≤ 0
      have hAB_curv : 3 * ((-(1 - q * V - q * W + V * W) / 2 * pAB q V W u v -
          dPABdt q V W u v * dPABdt q V W u v) / pAB q V W u v ^ 2) ≤ 0 := by
        have hfac : 0 < 1 - q * V - q * W + V * W := by
          have : 1 - q * V - q * W + V * W = (V - q) * (W - q) + (1 - q ^ 2) := by ring
          rw [this]
          have : 0 ≤ (V - q) * (W - q) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hnum : -(1 - q * V - q * W + V * W) / 2 * pAB q V W u v -
            dPABdt q V W u v * dPABdt q V W u v ≤ 0 := by
          have : 0 ≤ dPABdt q V W u v * dPABdt q V W u v := mul_self_nonneg _
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _))
      -- Step 2: AA curvature bounded by AM-GM
      have hAA_curv := lemma12_AA_curv_le hq0 hq1 hVpos hb.1 hb.2.1
      -- Step 3 + 4: Combine with KL curvature and Jensen on 1/(z*(1-z))
      have hKL_comb : ((1 - q) / (4 * (1 + q)) * max V V⁻¹) / (u * (1 - u)) -
          (1 / (8 * u * (1 - u)) + 1 / (8 * v * (1 - v))) ≤
          -cAA q V * (1 / (u * (1 - u)) + 1 / (v * (1 - v))) := by
        have hdiff_cAA : cAA q V < 1 / 8 := by
          unfold cAA
          have hmax_pos : 0 < max V V⁻¹ := lt_of_lt_of_le hVpos (le_max_left _ _)
          have : 0 < (1 - q) / (4 * (1 + q)) * max V V⁻¹ := by
            have : 0 < 1 - q := by linarith
            have : 0 < 1 + q := by linarith
            positivity
          linarith
        have h1 : ((1 - q) / (4 * (1 + q)) * max V V⁻¹) / (u * (1 - u)) - 1 / (8 * u * (1 - u)) =
            -cAA q V / (u * (1 - u)) := by
          unfold cAA; field_simp [hb.1.ne', h1mu.ne']; ring
        have h2 : -(1 / (8 * v * (1 - v))) ≤ -cAA q V / (v * (1 - v)) := by
          have hv1v : 0 < v * (1 - v) := mul_pos hb.2.2.1 h1mv
          rw [show 1 / (8 * v * (1 - v)) = (1 / 8) / (v * (1 - v)) by rw [div_div, mul_assoc]]
          rw [neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_right hdiff_cAA.le hv1v.le)
        have h3 : -cAA q V / (u * (1 - u)) + (-cAA q V / (v * (1 - v))) =
            -cAA q V * (1 / (u * (1 - u)) + 1 / (v * (1 - v))) := by ring
        linarith
      -- Jensen: 1/(u*(1-u)) + 1/(v*(1-v)) ≥ 2/(x*(1-x)) (exact positive-sum identity!)
      have hjensen : 2 / (x * (1 - x)) ≤ 1 / (u * (1 - u)) + 1 / (v * (1 - v)) := by
        have huv_pos : 0 < u * (1 - u) := mul_pos hb.1 h1mu
        have hvv_pos : 0 < v * (1 - v) := mul_pos hb.2.2.1 h1mv
        have hxx_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
        rw [div_add_div _ _ huv_pos.ne' hvv_pos.ne', one_mul, mul_one,
          div_le_div_iff₀ hxx_pos (mul_pos huv_pos hvv_pos)]
        have hid : (v * (1 - v) + u * (1 - u)) * (x * (1 - x)) - 2 * (u * (1 - u) * (v * (1 - v))) =
            (t ^ 2 / 4) * ((u * (1 - u) + v * (1 - v)) + 2 * (1 - 2 * x) ^ 2) := by
          dsimp only [u, v]; ring
        have hrhs : 0 ≤ (t ^ 2 / 4) * ((u * (1 - u) + v * (1 - v)) + 2 * (1 - 2 * x) ^ 2) :=
          mul_nonneg (div_nonneg (sq_nonneg t) (by norm_num))
            (add_nonneg (add_nonneg huv_pos.le hvv_pos.le) (mul_nonneg (by norm_num) (sq_nonneg _)))
        linarith
      have hfinal : -cAA q V * (1 / (u * (1 - u)) + 1 / (v * (1 - v))) ≤ -(2 * cAA q V / (x * (1 - x))) := by
        have h1 := mul_le_mul_of_nonneg_left hjensen hcAA.le
        rw [← mul_div_assoc, mul_comm (cAA q V) 2] at h1
        linarith
      dsimp only [g'']
      linarith
  intro t hu0 hu1 hv0 hv1
  have ht_mem : t ∈ Set.Icc (-tlim) tlim := by
    dsimp [tlim]
    constructor <;> rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hsc := strong_concave_le_quad ht0_mem.1 ht0_mem.2 hC_pos hcont hderiv1 hderiv2 t ht_mem
  convert hsc using 1
  field_simp [hcAA.ne', hx0.ne', (show 1 - x ≠ 0 by linarith)]; ring

/-! ### 6. Tail-Cap Monotonicity (`K_max * x_0 ≥ 1`), Region 1 & Region 3 Analytic Bounds -/

/-- Exact telescoping probability weights for the capped harmonic tail `M_N ≤ k ≤ K_max`. -/
noncomputable def tailProb (M_N K_max : ℕ) (k : Fin (K_max - M_N + 1)) : ℝ :=
  if M_N + k.val < K_max then
    ((M_N - 1 : ℕ) : ℝ) / (((M_N + k.val : ℕ) : ℝ) * ((M_N + k.val - 1 : ℕ) : ℝ))
  else
    ((M_N - 1 : ℕ) : ℝ) / ((K_max - 1 : ℕ) : ℝ)

theorem tailProb_nonneg {M_N K_max : ℕ} (k : Fin (K_max - M_N + 1)) :
    0 ≤ tailProb M_N K_max k := by
  unfold tailProb
  split_ifs <;> positivity

theorem tailProb_sum_one {M_N K_max : ℕ} (hMN : 3 ≤ M_N) (hlt : M_N < K_max) :
    ∑ k : Fin (K_max - M_N + 1), tailProb M_N K_max k = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : tailProb M_N K_max (Fin.last (K_max - M_N)) =
      ((M_N - 1 : ℕ) : ℝ) / ((K_max - 1 : ℕ) : ℝ) := by
    unfold tailProb; rw [if_neg (by simp; omega)]
  rw [hlast]
  have hbody : ∑ i : Fin (K_max - M_N), tailProb M_N K_max i.castSucc =
      ((M_N - 1 : ℕ) : ℝ) * (1 / ((M_N - 1 : ℕ) : ℝ) - 1 / ((K_max - 1 : ℕ) : ℝ)) := by
    have hterm : ∀ i : Fin (K_max - M_N),
        tailProb M_N K_max i.castSucc =
          ((M_N - 1 : ℕ) : ℝ) * (1 / ((M_N - 1 + i.val : ℕ) : ℝ) - 1 / ((M_N - 1 + (i.val + 1) : ℕ) : ℝ)) := by
      intro i
      unfold tailProb
      simp only [Fin.val_castSucc]
      have hi : M_N + i.val < K_max := by have := i.isLt; omega
      rw [if_pos hi]
      have h1 : M_N + i.val - 1 = M_N - 1 + i.val := by omega
      have h2 : M_N + i.val = M_N - 1 + (i.val + 1) := by omega
      rw [h1, h2]
      have hn1 : ((M_N - 1 + i.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn2 : ((M_N - 1 + (i.val + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiff : ((M_N - 1 + (i.val + 1) : ℕ) : ℝ) - ((M_N - 1 + i.val : ℕ) : ℝ) = 1 := by
        push_cast; ring
      field_simp [hn1, hn2]; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => 1 / ((M_N - 1 + j : ℕ) : ℝ) - 1 / ((M_N - 1 + (j + 1) : ℕ) : ℝ))]
    have htele : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, (1 / ((M_N - 1 + j : ℕ) : ℝ) - 1 / ((M_N - 1 + (j + 1) : ℕ) : ℝ)) =
          1 / ((M_N - 1 : ℕ) : ℝ) - 1 / ((M_N - 1 + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele, show M_N - 1 + (K_max - M_N) = K_max - 1 by omega]
  rw [hbody]
  have hMne : ((M_N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKne : ((K_max - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hMne, hKne]; ring

/-- **Tail-Cap Monotonicity via 10-line MVT (zero infinite series):**
    Whenever `3 ≤ M_N < K_max` and `1 ≤ K_max * x` (`x ∈ (0, 1]`), the capped harmonic sum
    is at least `(M_N - 1) * x * tailS M_N x`. -/
theorem tailCapped_ge_tailS {M_N K_max : ℕ} (hMN : 3 ≤ M_N) (hlt : M_N < K_max)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hKx : 1 ≤ (K_max : ℝ) * x) :
    ((M_N - 1 : ℕ) : ℝ) * (x * tailS M_N x) ≤
      ∑ k : Fin (K_max - M_N + 1),
        tailProb M_N K_max k * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1) := by
  let Tcap : ℝ → ℝ := fun t =>
    (∑ j ∈ Finset.Ico (M_N - 1) (K_max - 1), (1 - t) ^ j / (j : ℝ)) +
    ((K_max : ℝ) / ((K_max - 1 : ℕ) : ℝ)) * (1 - t) ^ (K_max - 1)
  have hsum_eq : ∑ k : Fin (K_max - M_N + 1),
      tailProb M_N K_max k * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1) =
      ((M_N - 1 : ℕ) : ℝ) * x * Tcap x := by
    rw [Fin.sum_univ_castSucc]
    have hlast : tailProb M_N K_max (Fin.last (K_max - M_N)) *
        ((M_N + (Fin.last (K_max - M_N)).val : ℕ) : ℝ) * x *
        (1 - x) ^ (M_N + (Fin.last (K_max - M_N)).val - 1) =
        ((M_N - 1 : ℕ) : ℝ) * x * (((K_max : ℝ) / ((K_max - 1 : ℕ) : ℝ)) * (1 - x) ^ (K_max - 1)) := by
      unfold tailProb
      rw [if_neg (by simp; omega)]
      simp only [Fin.val_last, show M_N + (K_max - M_N) = K_max by omega]
      ring
    rw [hlast]
    have hbody : ∑ i : Fin (K_max - M_N),
        tailProb M_N K_max i.castSucc * ((M_N + i.castSucc.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + i.castSucc.val - 1) =
        ((M_N - 1 : ℕ) : ℝ) * x * ∑ j ∈ Finset.Ico (M_N - 1) (K_max - 1), (1 - x) ^ j / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => M_N + i.val - 1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Ico]; have := i.isLt; omega
      · intro i₁ _ i₂ _ h; dsimp only at h; exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨⟨j - (M_N - 1), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _
        dsimp only
        unfold tailProb
        simp only [Fin.val_castSucc]
        have hi : M_N + i.val < K_max := by have := i.isLt; omega
        rw [if_pos hi]
        have hne1 : ((M_N + i.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne2 : ((M_N + i.val - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne1, hne2]
    rw [hbody]
    dsimp only [Tcap]; ring
  rw [hsum_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hx0.le
  -- Prove `tailS M_N x ≤ Tcap x` via MVT on `[x, 1]`: `D = Tcap - tailS`, `D(1) = 0`, `D'(t) ≤ 0`!
  let D : ℝ → ℝ := fun t => Tcap t - tailS M_N t
  have hD1 : D 1 = 0 := by
    dsimp only [D, Tcap]
    rw [tailS_one, sub_zero, sub_self, zero_pow (by omega), mul_zero, add_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
    rw [zero_pow (by omega), zero_div]
  have hD_deriv : ∀ t ∈ Set.Icc x 1,
      HasDerivAt D ((1 - t) ^ (K_max - 2) * (1 / t - (K_max : ℝ))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hterm : ∀ j ∈ Finset.Ico (M_N - 1) (K_max - 1),
        HasDerivAt (fun s : ℝ => (1 - s) ^ j / (j : ℝ)) (-(1 - t) ^ (j - 1)) t := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hdiv := (hsub.pow j).div_const (j : ℝ)
      convert hdiv using 1; field_simp [hjne]
    have hsum_d : HasDerivAt (fun s => ∑ j ∈ Finset.Ico (M_N - 1) (K_max - 1), (1 - s) ^ j / (j : ℝ))
        (∑ j ∈ Finset.Ico (M_N - 1) (K_max - 1), (-(1 - t) ^ (j - 1))) t := by
      convert HasDerivAt.fun_sum hterm using 1
    have hlast_d : HasDerivAt (fun s => ((K_max : ℝ) / ((K_max - 1 : ℕ) : ℝ)) * (1 - s) ^ (K_max - 1))
        (-(K_max : ℝ) * (1 - t) ^ (K_max - 2)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hm := (hsub.pow (K_max - 1)).const_mul ((K_max : ℝ) / ((K_max - 1 : ℕ) : ℝ))
      convert hm using 1
      have hKne : ((K_max - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hK2 : K_max - 1 - 1 = K_max - 2 := by omega
      rw [hK2]; field_simp [hKne]
    have hgeom : (∑ j ∈ Finset.Ico (M_N - 1) (K_max - 1), (1 - t) ^ (j - 1)) * t =
        (1 - t) ^ (M_N - 2) - (1 - t) ^ (K_max - 2) := by
      have hshift : ∑ j ∈ Finset.Ico (M_N - 1) (K_max - 1), (1 - t) ^ (j - 1) =
          ∑ r ∈ Finset.range (K_max - M_N), (1 - t) ^ (M_N - 2 + r) := by
        refine Finset.sum_bij (fun j _ => j - (M_N - 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; dsimp only at h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro r hr; refine ⟨M_N - 1 + r, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
        · intro j hj; dsimp only; simp only [Finset.mem_Ico] at hj; congr 1; omega
      rw [hshift]
      have ht_eq : t = 1 - (1 - t) := by ring
      conv_lhs => arg 2; rw [ht_eq]
      have hrec : ∀ n : ℕ, (∑ r ∈ Finset.range n, (1 - t) ^ (M_N - 2 + r)) * (1 - (1 - t)) =
          (1 - t) ^ (M_N - 2) - (1 - t) ^ (M_N - 2 + n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, show M_N - 2 + (n + 1) = (M_N - 2 + n) + 1 by omega, pow_succ]; ring
      have hK2 : M_N - 2 + (K_max - M_N) = K_max - 2 := by omega
      rw [hrec (K_max - M_N), hK2]
    have htot := (hsum_d.add hlast_d).sub (hasDerivAt_tailS (M_N := M_N) (by omega) ht0)
    convert htot using 1
    rw [Finset.sum_neg_distrib]
    have hgd := eq_div_of_mul_eq ht0.ne' hgeom
    rw [hgd]
    field_simp [ht0.ne']; ring
  have hanti : AntitoneOn D (Set.Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
    · exact fun t ht => (hD_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hD_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hD_deriv t ht').deriv]
      have ht0 : 0 < t := lt_of_lt_of_le hx0 ht'.1
      have h1mt : 0 ≤ 1 - t := by linarith [ht'.2]
      have hKt : 1 ≤ (K_max : ℝ) * t := le_trans hKx (mul_le_mul_of_nonneg_left ht'.1 (Nat.cast_nonneg _))
      have hle0 : 1 / t - (K_max : ℝ) ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ ht0]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h1mt _) hle0
  have hle := hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
  dsimp only [D] at hle hD1
  linarith

/-- Region 3 monotonicity: `psiRegion3 spec` is antitone on `[1/2, 1]`. -/
theorem psiRegion3_antitone {spec : LayoutSpec} (hv : LayoutValid spec) :
    AntitoneOn (psiRegion3 spec) (Set.Icc (1 / 2 : ℝ) 1) := by
  have hcS_pos : 0 < 1 - qS spec := by linarith [qS_lt_one hv]
  have hqS_pos : 0 < qS spec := qS_pos spec
  have hrho1_pos : 0 < (spec.rho1 : ℝ) := by exact_mod_cast hv.hrho1_pos
  have harg_pos : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < 1 - (1 - qS spec) * x := fun x hx => by
    have : (1 - qS spec) * x ≤ 1 - qS spec := by nlinarith [hx.2]
    linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
  · unfold psiRegion3
    refine continuousOn_binEntropy.mono (Set.Icc_subset_Icc_left (by norm_num)) |>.add ?_
    refine continuousOn_const.mul ?_
    intro x hx
    have hc : Continuous (fun t : ℝ => 1 - (1 - qS spec) * t) := by fun_prop
    have hca : ContinuousAt (fun t => Real.log (1 - (1 - qS spec) * t)) x :=
      ContinuousAt.comp (g := Real.log) (f := fun t => 1 - (1 - qS spec) * t)
        (Real.continuousAt_log (harg_pos x hx).ne') hc.continuousAt
    exact hca.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd1 := hasDerivAt_binEntropy (by linarith [hx.1]) hx.2
    have hlin : HasDerivAt (fun t => 1 - (1 - qS spec) * t) (-(1 - qS spec)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (1 - qS spec))
    have hd2 := (hlin.log (harg_pos x ⟨hx.1.le, hx.2.le⟩).ne').const_mul (spec.rho1 : ℝ)
    exact (hd1.add hd2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd1 := hasDerivAt_binEntropy (by linarith [hx.1]) hx.2
    have hlin : HasDerivAt (fun t => 1 - (1 - qS spec) * t) (-(1 - qS spec)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (1 - qS spec))
    have hd2 := (hlin.log (harg_pos x ⟨hx.1.le, hx.2.le⟩).ne').const_mul (spec.rho1 : ℝ)
    have hdtot : HasDerivAt (psiRegion3 spec) ((Real.log (1 - x) - Real.log x) +
        (spec.rho1 : ℝ) * (-(1 - qS spec) / (1 - (1 - qS spec) * x))) x := hd1.add hd2
    rw [hdtot.deriv]
    have hlog_le : Real.log (1 - x) - Real.log x ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log (by linarith [hx.2]) (by linarith [hx.1]))
    have hterm2 : (spec.rho1 : ℝ) * (-(1 - qS spec) / (1 - (1 - qS spec) * x)) ≤ 0 := by
      have ha := harg_pos x ⟨hx.1.le, hx.2.le⟩
      exact mul_nonpos_of_nonneg_of_nonpos hrho1_pos.le (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
    linarith

/-- Elementary binary-entropy upper bound on `(0, 1)`: `H_e(x) ≤ x * (-ln x + 1)`. -/
theorem binEntropy_le_linear {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) :
    binEntropy x ≤ x * (-Real.log x + 1) := by
  unfold binEntropy
  have h1mx : 0 < 1 - x := by linarith
  have hlog : Real.log (1 - x) ≥ -x / (1 - x) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
    rw [Real.log_inv] at this
    have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
    rw [hsub] at this
    rw [neg_div]; linarith
  have hmul : (1 - x) * Real.log (1 - x) ≥ -x := by
    have := mul_le_mul_of_nonneg_left hlog h1mx.le
    rw [mul_div_cancel₀ _ h1mx.ne'] at this
    linarith
  linarith

/-- Region 1 analytic upper bound on `(0, x_ana]`: if `1 < alphaTail spec` and
    `r1Bracket spec x_ana < 0`, then the `V = W = 1` upper bound is strictly negative on `(0, x_ana]`. -/
theorem region1_strict_neg {spec : LayoutSpec} (hv : LayoutValid spec) {x_ana : ℝ}
    (hxa0 : 0 < x_ana) (hxa1 : x_ana < 1)
    (halpha : 1 < alphaTail spec) (hr1 : r1Bracket spec x_ana < 0) :
    ∀ x ∈ Set.Ioc (0 : ℝ) x_ana,
      binEntropy x +
        (spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x) +
        (if spec.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec) * x * (1 - x)) else 0) +
        (spec.unis.map fun kc =>
          ((kc.2 : ℝ) / (kc.1 : ℝ)) *
            Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x < 0 := by
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx_le : x ≤ x_ana := hx.2
  have hx1 : x < 1 := lt_of_le_of_lt hx_le hxa1
  have hcS_pos : 0 < 1 - qS spec := by linarith [qS_lt_one hv]
  have hcN_pos : 0 < 1 - qN spec := by linarith [qN_lt_one hv]
  have hlog_le : ∀ w : ℝ, w < 1 → Real.log (1 - w) ≤ -w := fun w hw => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - w by linarith)
    linarith
  have hHe := binEntropy_le_linear hx0 hx1
  have hp1 : (spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x) ≤
      -(spec.rho1 : ℝ) * (1 - qS spec) * x := by
    have hrho1 : 0 ≤ (spec.rho1 : ℝ) := by exact_mod_cast hv.hrho1_pos.le
    have hw : (1 - qS spec) * x < 1 := by nlinarith [qS_pos spec]
    have := mul_le_mul_of_nonneg_left (hlog_le _ hw) hrho1
    linarith
  have hp2 : (if spec.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec) * x * (1 - x)) else 0) ≤
      -(if spec.use_rs then 6 * (1 - x_ana) else 0) * (1 - qS spec) * x := by
    by_cases hrs : spec.use_rs = true
    · rw [if_pos hrs, if_pos hrs]
      have h2x1x : 2 * x * (1 - x) ≤ 1 / 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hw : 2 * (1 - qS spec) * x * (1 - x) < 1 := by
        have hq := qS_pos spec; nlinarith
      have h1 := hlog_le _ hw
      have h2 : 1 - x_ana ≤ 1 - x := by linarith
      have hcx : 0 ≤ (1 - qS spec) * x := mul_nonneg hcS_pos.le hx0.le
      nlinarith
    · rw [if_neg hrs, if_neg hrs]; simp
  have hp3 : (spec.unis.map fun kc =>
        ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1))).sum ≤
      -((spec.unis.map fun kc => (kc.2 : ℝ) * (1 - x_ana) ^ (kc.1 - 1)).sum) * (1 - qS spec) * x := by
    have hgen : ∀ L : List (ℕ × ℕ), (∀ kc ∈ L, 2 ≤ kc.1 ∧ 1 ≤ kc.2) →
        (L.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1))).sum ≤
        -(L.map fun kc => (kc.2 : ℝ) * (1 - x_ana) ^ (kc.1 - 1)).sum * (1 - qS spec) * x := by
      intro L hL
      induction L with
      | nil => simp
      | cons kc tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hkc := hL kc (by simp)
        have hk_pos : (0 : ℝ) < kc.1 := Nat.cast_pos.mpr (by omega)
        have hc_nn : (0 : ℝ) ≤ kc.2 := Nat.cast_nonneg _
        -- `k * x * (1 - x)^(k - 1) ≤ (x + (1 - x))^k = 1`
        have hbin : (kc.1 : ℝ) * x * (1 - x) ^ (kc.1 - 1) ≤ 1 := by
          have hb := add_pow x (1 - x) kc.1
          rw [add_sub_cancel, one_pow] at hb
          conv_rhs => rw [hb]
          have hmem : 1 ∈ Finset.range (kc.1 + 1) := Finset.mem_range.mpr (by omega)
          calc (kc.1 : ℝ) * x * (1 - x) ^ (kc.1 - 1)
              = x ^ 1 * (1 - x) ^ (kc.1 - 1) * (Nat.choose kc.1 1 : ℝ) := by
                rw [Nat.choose_one_right, pow_one]; ring
            _ ≤ ∑ j ∈ Finset.range (kc.1 + 1), x ^ j * (1 - x) ^ (kc.1 - j) * (Nat.choose kc.1 j : ℝ) :=
                Finset.single_le_sum (f := fun j => x ^ j * (1 - x) ^ (kc.1 - j) * (Nat.choose kc.1 j : ℝ))
                  (fun j _ => by have h1x : 0 ≤ 1 - x := by linarith
                                 positivity) hmem
        have hw : (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1) < 1 := by
          have hq := qS_pos spec
          have h1mx : 0 < 1 - x := by linarith
          have hpos_t : 0 < (kc.1 : ℝ) * x * (1 - x) ^ (kc.1 - 1) :=
            mul_pos (mul_pos hk_pos hx0) (pow_pos h1mx _)
          nlinarith
        have hhead : ((kc.2 : ℝ) / (kc.1 : ℝ)) *
            Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1)) ≤
            -((kc.2 : ℝ) * (1 - x_ana) ^ (kc.1 - 1)) * (1 - qS spec) * x := by
          have h1 := mul_le_mul_of_nonneg_left (hlog_le _ hw) (div_nonneg hc_nn hk_pos.le)
          have h2 : ((kc.2 : ℝ) / (kc.1 : ℝ)) * -((kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1)) =
              -((kc.2 : ℝ) * (1 - x) ^ (kc.1 - 1)) * (1 - qS spec) * x := by
            field_simp [hk_pos.ne']
          have hpow : (1 - x_ana) ^ (kc.1 - 1) ≤ (1 - x) ^ (kc.1 - 1) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          have h3 : -((kc.2 : ℝ) * (1 - x) ^ (kc.1 - 1)) * (1 - qS spec) * x ≤
              -((kc.2 : ℝ) * (1 - x_ana) ^ (kc.1 - 1)) * (1 - qS spec) * x := by
            have : 0 ≤ (kc.2 : ℝ) * ((1 - qS spec) * x) := by positivity
            nlinarith
          linarith
        have htl := ih fun kc' hkc' => hL kc' (List.mem_cons_of_mem _ hkc')
        linarith
    exact hgen spec.unis fun kc hkc => ⟨(hv.hunis_valid kc hkc).1, (hv.hunis_valid kc hkc).2.1⟩
  have hp5 : pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x ≤
      x * (-alphaTail spec * (-Real.log x) + alphaTail spec * harmNum (spec.M_N - 2)) := by
    unfold pool5Term alphaTail tailS harmNum
    have hsum_le : ∑ j ∈ Finset.Ico 1 (spec.M_N - 1), (1 - x) ^ j / (j : ℝ) ≤
        ∑ j ∈ Finset.Ico 1 (spec.M_N - 2 + 1), (1 : ℝ) / (j : ℝ) := by
      rw [show spec.M_N - 2 + 1 = spec.M_N - 1 by have := hv.hMN_ge; omega]
      refine Finset.sum_le_sum fun j _ => ?_
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg j)
      exact pow_le_one₀ (by linarith) (by linarith)
    have halpha_nn : 0 ≤ (spec.rho_tN : ℝ) * ((spec.M_N - 1 : ℕ) : ℝ) * (1 - qN spec) := by
      have : 0 < (spec.rho_tN : ℝ) := by exact_mod_cast hv.hrho_tN_pos
      positivity
    have hx_alpha : 0 ≤ x * ((spec.rho_tN : ℝ) * ((spec.M_N - 1 : ℕ) : ℝ) * (1 - qN spec)) :=
      mul_nonneg hx0.le halpha_nn
    have hmul_s := mul_le_mul_of_nonneg_left hsum_le hx_alpha
    linarith
  have hlog_mono : -Real.log x_ana ≤ -Real.log x :=
    neg_le_neg (Real.log_le_log hx0 hx_le)
  have hbrack : x * (-(alphaTail spec - 1) * (-Real.log x) + 1 - betaLin spec x_ana +
      alphaTail spec * harmNum (spec.M_N - 2)) ≤ x * r1Bracket spec x_ana := by
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    unfold r1Bracket
    nlinarith
  have hxr1 : x * r1Bracket spec x_ana < 0 := mul_neg_of_pos_of_neg hx0 hr1
  have hcomb :
      binEntropy x + (spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x) +
      (if spec.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec) * x * (1 - x)) else 0) +
      (spec.unis.map fun kc =>
        ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1))).sum +
      pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x ≤
      x * (-(alphaTail spec - 1) * (-Real.log x) + 1 - betaLin spec x_ana +
        alphaTail spec * harmNum (spec.M_N - 2)) := by
    unfold betaLin
    linarith
  linarith

/-! ### 7. Exact Realizable Random Pool Expectations on `M = 4 * U` Sites -/

/-- Exact integer count helper: if `(r * D).den = 1` and `0 ≤ r`, then `r * (D * ℓ)` is a `ℕ`. -/
private theorem rat_mul_nat_exact {r : ℚ} {D : ℕ} (hr : 0 ≤ r) (hden : (r * (D : ℚ)).den = 1) (ℓ : ℕ) :
    ∃ n : ℕ, (n : ℚ) = r * ((D * ℓ : ℕ) : ℚ) := by
  have hnum_nn : 0 ≤ (r * (D : ℚ)).num := Rat.num_nonneg.mpr (mul_nonneg hr (Nat.cast_nonneg D))
  let n0 : ℕ := (r * (D : ℚ)).num.toNat
  have hn0 : (n0 : ℚ) = r * (D : ℚ) := by
    have h1 : ((r * (D : ℚ)).num : ℚ) = r * (D : ℚ) := by
      have := Rat.num_div_den (r * (D : ℚ))
      rw [hden] at this; simpa using this
    rw [← h1]; simp only [n0]
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  refine ⟨n0 * ℓ, ?_⟩
  push_cast
  rw [hn0]; ring

/-- For a list of independent pool distributions on `d_i` sites (each returning a list of slots of
    length `≤ K_max`), counting unique hits (`slotHits = 1`) is additive across concatenated site
    blocks, so `q^(total unique hits)` multiplies across independent blocks. -/
private def countUniqueHits {m n : ℕ} (s : Fin n → List (Fin m)) (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => slotHits (s i) y = 1).card

/-- Pool 1 (`k = 1` without replacement, `r ≤ m` sites): exact tilted upper bound. -/
private theorem pool1_expect_le {m r : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m)
    {q V1 : ℝ} (hq0 : 0 < q) (_hq1 : q ≤ 1) (hV1 : 0 < V1)
    (y : Fin m → Bool) :
    let k := maskWeight y
    let x := (k : ℝ) / (m : ℝ)
    (FinProb.unif (Equiv.Perm (Fin m))).expect
        (fun π => q ^ countUniqueHits (fun i : Fin r => [π (Fin.castLE hrm i)]) y) ≤
      ((m : ℝ) + 1) *
        Real.exp ((r : ℝ) * Real.log (1 - x + q * V1 * x) +
                  ((m - r : ℕ) : ℝ) * Real.log (1 - x + V1 * x) -
                  (k : ℝ) * Real.log V1) := by
  intro k x
  let f : (Fin m → Bool) → ℝ := fun z =>
    ∏ i : Fin m, if i.val < r then (if z i then q else 1) else 1
  have hf_eq : ∀ π : Equiv.Perm (Fin m),
      q ^ countUniqueHits (fun i : Fin r => [π (Fin.castLE hrm i)]) y =
      f (fun i => y (π i)) := by
    intro π
    unfold countUniqueHits f
    have hprod_split :
        ∏ i : Fin m, (if i.val < r then (if y (π i) then q else 1) else 1) =
        ∏ i : Fin r, (if y (π (Fin.castLE hrm i)) then q else 1) := by
      rw [← Finset.prod_filter (p := fun i : Fin m => i.val < r)]
      symm
      refine Finset.prod_bij (fun i _ => Fin.castLE hrm i) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro i₁ _ i₂ _ h; dsimp only at h; exact Fin.castLE_injective hrm h
      · intro j hj; exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hprod_split, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotHits, List.countP_cons,
        List.countP_nil] at hi ⊢
      cases h : y (π (Fin.castLE hrm i)) <;> simp [h] at hi ⊢
    · intro _ _ _ _ h; exact h
    · intro i hi
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotHits, List.countP_cons,
        List.countP_nil] at hi ⊢
      simp [hi]
  simp_rw [hf_eq]
  have hf_nn : ∀ z, 0 ≤ f z := fun z => Finset.prod_nonneg fun i _ => by
    split_ifs <;> linarith
  have htilt := unif_perm_tilt_le hm y hV1 hf_nn
  refine le_trans htilt ?_
  have hsum_prod :
      ∑ z : Fin m → Bool, f z * ∏ i : Fin m, (if z i then V1 * x else 1 - x) =
      (1 - x + q * V1 * x) ^ r * (1 - x + V1 * x) ^ (m - r) := by
    have hcomb : ∀ z : Fin m → Bool,
        f z * ∏ i : Fin m, (if z i then V1 * x else 1 - x) =
        ∏ i : Fin m, ((if i.val < r then (if z i then q else 1) else 1) *
          (if z i then V1 * x else 1 - x)) := fun z => (Finset.prod_mul_distrib).symm
    simp_rw [hcomb]
    rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) =>
      (if i.val < r then (if b then q else 1) else 1) * (if b then V1 * x else 1 - x))]
    have hfac : ∀ i : Fin m,
        ∑ b : Bool, (if i.val < r then (if b then q else 1) else 1) * (if b then V1 * x else 1 - x) =
        if i.val < r then (1 - x + q * V1 * x) else (1 - x + V1 * x) := by
      intro i
      rw [Fintype.sum_bool]
      by_cases hi : i.val < r <;> simp [hi] <;> ring
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hc1 : (Finset.univ.filter (fun i : Fin m => i.val < r)).card = r := by
      conv_rhs => rw [← Fintype.card_fin r]
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
      · intro j _; exact ⟨Fin.castLE hrm j, by simp [j.isLt], rfl⟩
    have hc2 : (Finset.univ.filter (fun i : Fin m => ¬ i.val < r)).card = m - r := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m => i.val < r)
      rw [Finset.card_univ, Fintype.card_fin, hc1] at htot; omega
    rw [hc1, hc2]
  rw [hsum_prod]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have hx1 : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (maskWeight_le y))
  have ha1 : 0 < 1 - x + q * V1 * x := by
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_lt
    · rw [← hx_eq]; norm_num
    · have : 0 < q * V1 * x := by positivity
      linarith
  have ha2 : 0 < 1 - x + V1 * x := by
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_lt
    · rw [← hx_eq]; norm_num
    · have : 0 < V1 * x := by positivity
      linarith
  have heq : V1 ^ (-(k : ℤ)) * ((1 - x + q * V1 * x) ^ r * (1 - x + V1 * x) ^ (m - r)) =
      Real.exp ((r : ℝ) * Real.log (1 - x + q * V1 * x) +
        ((m - r : ℕ) : ℝ) * Real.log (1 - x + V1 * x) - (k : ℝ) * Real.log V1) := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos ha1, Real.rpow_def_of_pos ha2, Real.rpow_def_of_pos hV1,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [mul_assoc, heq]

/-- Pool 3 (uniform `(k_u, c_u)` exact-integer shuffle, `d * k_u = c_u * m`): exact tilted bound. -/
private theorem pool3_expect_le {m k_u c_u d : ℕ} (hm : 1 ≤ m) (hku : 2 ≤ k_u) (hcu : 1 ≤ c_u)
    (hdk : d * k_u = c_u * m) {q V : ℝ} (hq0 : 0 < q) (_hq1 : q ≤ 1) (hV : 0 < V)
    (y : Fin m → Bool) :
    let w := maskWeight y
    let x := (w : ℝ) / (m : ℝ)
    let eSlot : Fin d × Fin k_u ≃ Fin (c_u * m) :=
      (rowMajorEquiv d k_u).trans (finCongr hdk)
    let bitOf (idx : Fin (c_u * m)) : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by omega)⟩
    (FinProb.unif (Equiv.Perm (Fin (c_u * m)))).expect
        (fun π => q ^ countUniqueHits
          (fun i : Fin d => (List.finRange k_u).map fun j => bitOf (π (eSlot (i, j)))) y) ≤
      ((c_u * m : ℕ) + 1 : ℝ) *
        Real.exp ((d : ℝ) * Real.log ((1 - x + V * x) ^ k_u -
            (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1)) -
          ((c_u * w : ℕ) : ℝ) * Real.log V) := by
  intro w x eSlot bitOf
  let L := c_u * m
  have hL : 1 ≤ L := Nat.mul_pos (by omega) (by omega)
  let y_rep : Fin L → Bool := fun idx => y (bitOf idx)
  have hy_rep_wt : maskWeight y_rep = c_u * w := by
    let eRep : Fin c_u × Fin m ≃ Fin L := rowMajorEquiv c_u m
    unfold maskWeight
    have hbij : (Finset.univ.filter fun idx : Fin L => y_rep idx = true).card =
        (Finset.univ.filter fun p : Fin c_u × Fin m => y p.2 = true).card := by
      refine Finset.card_bij (fun idx _ => eRep.symm idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_rep, bitOf] at hidx ⊢
        have hmod : bitOf idx = (eRep.symm idx).2 := Fin.ext (by
          dsimp only [bitOf, eRep, rowMajorEquiv]
          rfl)
        rwa [← hmod]
      · intro i₁ _ i₂ _ h; dsimp only at h; exact eRep.symm.injective h
      · intro p hp
        refine ⟨eRep p, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y_rep] at hp ⊢
        have hmod : bitOf (eRep p) = p.2 := Fin.ext (rowMajorEquiv_val_mod p)
        rwa [hmod]
    rw [hbij]
    have hprod : (Finset.univ.filter fun p : Fin c_u × Fin m => y p.2 = true) =
        (Finset.univ : Finset (Fin c_u)) ×ˢ (Finset.univ.filter fun j : Fin m => y j = true) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]; rfl
  have hx_eq : (maskWeight y_rep : ℝ) / (L : ℝ) = x := by
    rw [hy_rep_wt]; dsimp only [L, x]
    have hc_ne : (c_u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hc_ne]
  let f : (Fin L → Bool) → ℝ := fun z =>
    ∏ i : Fin d, if maskWeight (fun j : Fin k_u => z (eSlot (i, j))) = 1 then q else 1
  have hf_eq : ∀ π : Equiv.Perm (Fin L),
      q ^ countUniqueHits (fun i : Fin d => (List.finRange k_u).map fun j => bitOf (π (eSlot (i, j)))) y =
      f (fun idx => y_rep (π idx)) := by
    intro π
    unfold countUniqueHits f
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hcnt := slotHits_finRange_map (fun j : Fin k_u => bitOf (π (eSlot (i, j)))) y
      rwa [← hcnt]
    · intro _ _ _ _ h; exact h
    · intro i hi
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hcnt := slotHits_finRange_map (fun j : Fin k_u => bitOf (π (eSlot (i, j)))) y
      rwa [hcnt]
  simp_rw [hf_eq]
  have hf_nn : ∀ z, 0 ≤ f z := fun z => Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have htilt := unif_perm_tilt_le hL y_rep hV hf_nn
  rw [hx_eq, hy_rep_wt] at htilt
  refine le_trans htilt ?_
  have hblock_sum :
      ∑ b : Fin k_u → Bool, (if maskWeight b = 1 then q else 1) *
        ∏ j : Fin k_u, (if b j then V * x else 1 - x) =
      (1 - x + V * x) ^ k_u - (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1) := by
    have hsplit : ∀ b : Fin k_u → Bool,
        (if maskWeight b = 1 then q else 1) * ∏ j : Fin k_u, (if b j then V * x else 1 - x) =
        (∏ j : Fin k_u, if b j then V * x else 1 - x) -
        (if maskWeight b = 1 then (1 - q) * ∏ j : Fin k_u, (if b j then V * x else 1 - x) else 0) := by
      intro b; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ b : Fin k_u → Bool, ∏ j : Fin k_u, (if b j then V * x else 1 - x) =
        (1 - x + V * x) ^ k_u := by
      rw [← Fintype.prod_sum (fun (_ : Fin k_u) (b : Bool) => if b then V * x else 1 - x)]
      simp [add_comm]
    have h2 : ∑ b : Fin k_u → Bool,
        (if maskWeight b = 1 then (1 - q) * ∏ j : Fin k_u, (if b j then V * x else 1 - x) else 0) =
        (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1) := by
      rw [← Finset.sum_filter]
      have hbij : ∑ b ∈ Finset.univ.filter (fun b : Fin k_u → Bool => maskWeight b = 1),
            (1 - q) * ∏ j : Fin k_u, (if b j then V * x else 1 - x) =
          ∑ j₀ : Fin k_u, (1 - q) * (V * x * (1 - x) ^ (k_u - 1)) := by
        symm
        refine Finset.sum_bij (fun j₀ _ => fun j => decide (j = j₀)) ?_ ?_ ?_ ?_
        · intro j₀ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskWeight]
          have : (Finset.univ.filter fun j : Fin k_u => decide (j = j₀) = true) = {j₀} := by
            ext j; simp
          rw [this, Finset.card_singleton]
        · intro j₁ _ j₂ _ heq
          have := congrFun heq j₁; simpa using this
        · intro b hb
          have hw1 : (Finset.univ.filter fun j : Fin k_u => b j = true).card = 1 :=
            (Finset.mem_filter.mp hb).2
          obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hw1
          refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
          funext j
          have hiff : b j = true ↔ j = j₀ := by
            have := Finset.ext_iff.mp hj₀ j
            simpa using this
          cases hbj : b j <;> simp [hbj] at hiff <;> simp [hiff]
        · intro j₀ _
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          simp only [decide_true, ↓reduceIte]
          congr 1
          have herase : ∏ j ∈ Finset.univ.erase j₀, (if decide (j = j₀) = true then V * x else 1 - x) =
              ∏ _j ∈ Finset.univ.erase j₀, (1 - x) :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
            Finset.card_univ, Fintype.card_fin]
      rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1, h2]
  have hsum_all :
      ∑ z : Fin L → Bool, f z * ∏ idx : Fin L, (if z idx then V * x else 1 - x) =
      ((1 - x + V * x) ^ k_u - (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1)) ^ d := by
    let eFn : (Fin L → Bool) ≃ (Fin d → Fin k_u → Bool) :=
      { toFun := fun z i j => z (eSlot (i, j))
        invFun := fun g idx => g (eSlot.symm idx).1 (eSlot.symm idx).2
        left_inv := fun z => funext fun idx => by simp
        right_inv := fun g => funext fun i => funext fun j => by simp }
    rw [← Equiv.sum_comp eFn.symm]
    have hterm : ∀ g : Fin d → Fin k_u → Bool,
        f (eFn.symm g) * ∏ idx : Fin L, (if eFn.symm g idx then V * x else 1 - x) =
        ∏ i : Fin d, ((if maskWeight (g i) = 1 then q else 1) *
          ∏ j : Fin k_u, (if g i j then V * x else 1 - x)) := by
      intro g
      dsimp only [f, eFn, Equiv.coe_fn_symm_mk]
      have hprod_idx : ∏ idx : Fin L, (if g (eSlot.symm idx).1 (eSlot.symm idx).2 = true then V * x else 1 - x) =
          ∏ i : Fin d, ∏ j : Fin k_u, (if g i j = true then V * x else 1 - x) := by
        rw [← Equiv.prod_comp eSlot, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by simp
      calc (∏ i : Fin d, if maskWeight (fun j : Fin k_u => g (eSlot.symm (eSlot (i, j))).1 (eSlot.symm (eSlot (i, j))).2) = 1 then q else 1) *
            (∏ idx : Fin L, if g (eSlot.symm idx).1 (eSlot.symm idx).2 = true then V * x else 1 - x)
          = (∏ i : Fin d, if maskWeight (g i) = 1 then q else 1) *
            (∏ i : Fin d, ∏ j : Fin k_u, if g i j = true then V * x else 1 - x) :=
              congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => by simp) hprod_idx
        _ = ∏ i : Fin d, ((if maskWeight (g i) = 1 then q else 1) *
            ∏ j : Fin k_u, (if g i j then V * x else 1 - x)) := by
              rw [← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Fin k_u → Bool) =>
      (if maskWeight b = 1 then q else 1) * ∏ j : Fin k_u, (if b j then V * x else 1 - x))]
    simp_rw [hblock_sum]
    simp [Finset.prod_const]
  rw [hsum_all]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg w) hm_pos.le
  have hx1 : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (maskWeight_le y))
  have harg_pos : 0 < (1 - x + V * x) ^ k_u - (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1) := by
    rw [← hblock_sum]
    have hsum_nn : ∀ b : Fin k_u → Bool,
        0 ≤ (if maskWeight b = 1 then q else 1) * ∏ j : Fin k_u, (if b j then V * x else 1 - x) := by
      intro b
      refine mul_nonneg (by split_ifs <;> linarith) (Finset.prod_nonneg fun j _ => ?_)
      split_ifs <;> nlinarith
    rcases eq_or_lt_of_le hx0 with hx_eq | hx_lt
    · have h0 := Finset.single_le_sum (fun b _ => hsum_nn b) (Finset.mem_univ (fun _ : Fin k_u => false))
      have hval : (if maskWeight (fun _ : Fin k_u => false) = 1 then q else 1) *
          ∏ _j : Fin k_u, (if false then V * x else 1 - x) = 1 := by
        simp [maskWeight, ← hx_eq]
      linarith
    · have h1 := Finset.single_le_sum (fun b _ => hsum_nn b) (Finset.mem_univ (fun _ : Fin k_u => true))
      have hwt : maskWeight (fun _ : Fin k_u => true) = k_u := by simp [maskWeight]
      have hval : (if maskWeight (fun _ : Fin k_u => true) = 1 then q else 1) *
          ∏ _j : Fin k_u, (if true then V * x else 1 - x) = (V * x) ^ k_u := by
        rw [hwt, if_neg (by omega), one_mul]; simp
      have hpos : 0 < (V * x) ^ k_u := pow_pos (mul_pos hV hx_lt) k_u
      linarith
  have heq : V ^ (-(↑(c_u * w) : ℤ)) *
      ((1 - x + V * x) ^ k_u - (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1)) ^ d =
      Real.exp ((d : ℝ) * Real.log ((1 - x + V * x) ^ k_u -
          (k_u : ℝ) * (1 - q) * V * x * (1 - x) ^ (k_u - 1)) -
        ((c_u * w : ℕ) : ℝ) * Real.log V) := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos harg_pos, Real.rpow_def_of_pos hV,
      ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [mul_assoc, heq]

/-- Pool 4 (single discrete independent site of arity `k`): exact expectation `1 - (1 - q) k x (1 - x)^{k-1}`. -/
private theorem pool4_single_expect {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (q : ℝ) (y : Fin m → Bool) :
    let x := (maskWeight y : ℝ) / (m : ℝ)
    (@FinProb.unif (Fin k → Fin m) _ ⟨fun _ => ⟨0, hm⟩⟩).expect
        (fun f => if slotHits ((List.finRange k).map f) y = 1 then q else 1) =
      1 - (1 - q) * (k : ℝ) * x * (1 - x) ^ (k - 1) := by
  intro x
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard_fn : (Fintype.card (Fin k → Fin m) : ℝ) = (m : ℝ) ^ k := by
    simp [Fintype.card_pi]
  have hhit_eq : ∀ f : Fin k → Fin m,
      slotHits ((List.finRange k).map f) y = maskWeight (fun j : Fin k => y (f j)) := fun f =>
    slotHits_finRange_map f y
  simp_rw [hhit_eq]
  unfold FinProb.expect FinProb.unif
  rw [← Finset.mul_sum, hcard_fn]
  have hsplit : ∀ f : Fin k → Fin m,
      (if maskWeight (fun j => y (f j)) = 1 then q else 1) =
      1 - if maskWeight (fun j => y (f j)) = 1 then (1 - q) else 0 := by
    intro f; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_f : Fintype.card (Fin k → Fin m) = m ^ k := by simp [Fintype.card_pi]
  -- Count `f : Fin k → Fin m` with `maskWeight (y ∘ f) = 1`: `k * w * (m - w)^(k - 1)`
  let Ty := Finset.univ.filter fun b : Fin m => y b = true
  let Fy := Finset.univ.filter fun b : Fin m => ¬ y b = true
  have hFy_card : Fy.card = m - maskWeight y := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun b : Fin m => y b = true)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change Ty.card + Fy.card = m at htot
    have : Ty.card = maskWeight y := rfl
    omega
  have hcnt1 : (Finset.univ.filter fun f : Fin k → Fin m => maskWeight (fun j => y (f j)) = 1).card =
      k * maskWeight y * (m - maskWeight y) ^ (k - 1) := by
    let S := Finset.univ.filter fun f : Fin k → Fin m => maskWeight (fun j => y (f j)) = 1
    let T (j₀ : Fin k) : Finset (Fin k → Fin m) :=
      Finset.univ.filter fun f => y (f j₀) = true ∧ ∀ j ≠ j₀, ¬ y (f j) = true
    have hpart : S = Finset.univ.biUnion T := by
      ext f
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, maskWeight]
      constructor
      · intro h1
        obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        refine ⟨j₀, ?_, ?_⟩
        · have := Finset.ext_iff.mp hj₀ j₀; simpa using this.mpr (Finset.mem_singleton_self j₀)
        · intro j hj htrue
          have := (Finset.ext_iff.mp hj₀ j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩)
          exact hj (Finset.mem_singleton.mp this)
      · rintro ⟨j₀, h1, h2⟩
        have heq : (Finset.univ.filter fun j : Fin k => y (f j) = true) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ht; by_contra hne; exact h2 j hne ht
          · rintro rfl; exact h1
        rw [heq, Finset.card_singleton]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) T := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      exact (Finset.mem_filter.mp hf1).2.2 j₂ hne.symm (Finset.mem_filter.mp hf2).2.1
    have hTcard : ∀ j₀ : Fin k, (T j₀).card = maskWeight y * (m - maskWeight y) ^ (k - 1) := by
      intro j₀
      let G (j : Fin k) : Finset (Fin m) := if j = j₀ then Ty else Fy
      have hTeq : T j₀ = Fintype.piFinset G := by
        ext f
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G, Ty, Fy]
        constructor
        · intro ⟨h1, h2⟩ j; split_ifs with hj
          · subst hj; simpa
          · simp [h2 j hj]
        · intro h
          refine ⟨by simpa using h j₀, fun j hj => by simpa [hj] using h j⟩
      rw [hTeq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp only [G, ↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase j₀, (if j = j₀ then Ty else Fy).card =
          ∏ _j ∈ Finset.univ.erase j₀, Fy.card :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, hFy_card]
      rfl
    change S.card = _
    rw [hpart, Finset.card_biUnion hdisj]
    simp_rw [hTcard]
    simp [Finset.sum_const, mul_assoc]
  rw [hcard_f, hcnt1]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h1mx : 1 - x = ((m - maskWeight y : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (maskWeight_le y)]; dsimp only [x]; field_simp [hm_ne]
  have hmk : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [h1mx, div_pow]
  dsimp only [x]
  push_cast
  simp_rw [hmk]
  field_simp [hm_ne]

/-- Pool 5 (single capped harmonic tail site `M_N .. K_max`): exact `FinProb` and log bound. -/
private noncomputable def tailSiteProb (m M_N K_max : ℕ) (hm : 1 ≤ m) (hMN : 3 ≤ M_N)
    (hlt : M_N < K_max) : FinProb (Σ k : Fin (K_max - M_N + 1), Fin (M_N + k.val) → Fin m) where
  w p := tailProb M_N K_max p.1 * ((m : ℝ) ^ (M_N + p.1.val))⁻¹
  w_nonneg p := mul_nonneg (tailProb_nonneg p.1) (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg m) _))
  sum_w := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ k : Fin (K_max - M_N + 1),
        ∑ _f : Fin (M_N + k.val) → Fin m,
          tailProb M_N K_max k * ((m : ℝ) ^ (M_N + k.val))⁻¹ = tailProb M_N K_max k := by
      intro k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      have hne : (m : ℝ) ^ (M_N + k.val) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      push_cast; field_simp [hne]
    simp_rw [hinner]
    exact tailProb_sum_one hMN hlt

private theorem pool5_single_expect_le {m M_N K_max : ℕ} (hm : 1 ≤ m) (hMN : 3 ≤ M_N)
    (hlt : M_N < K_max) {q : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (y : Fin m → Bool) (hy_pos : 1 ≤ maskWeight y)
    (hKx : 1 ≤ (K_max : ℝ) * ((maskWeight y : ℝ) / (m : ℝ))) :
    let x := (maskWeight y : ℝ) / (m : ℝ)
    (tailSiteProb m M_N K_max hm hMN hlt).expect
        (fun p => if slotHits ((List.finRange (M_N + p.1.val)).map p.2) y = 1 then q else 1) ≤
      Real.exp (-((1 - q) * ((M_N - 1 : ℕ) : ℝ) * (x * tailS M_N x))) := by
  intro x
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
  have hx1 : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (maskWeight_le y))
  have hexp :
      (tailSiteProb m M_N K_max hm hMN hlt).expect
        (fun p => if slotHits ((List.finRange (M_N + p.1.val)).map p.2) y = 1 then q else 1) =
      1 - (1 - q) * ∑ k : Fin (K_max - M_N + 1),
        tailProb M_N K_max k * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1) := by
    unfold FinProb.expect tailSiteProb
    rw [Fintype.sum_sigma]
    have hinner : ∀ k : Fin (K_max - M_N + 1),
        ∑ f : Fin (M_N + k.val) → Fin m,
          tailProb M_N K_max k * ((m : ℝ) ^ (M_N + k.val))⁻¹ *
            (if slotHits ((List.finRange (M_N + k.val)).map f) y = 1 then q else 1) =
        tailProb M_N K_max k *
          (1 - (1 - q) * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1)) := by
      intro k
      have hp4 := pool4_single_expect hm (by omega : 1 ≤ M_N + k.val) q y
      have hp4' : ((m : ℝ) ^ (M_N + k.val))⁻¹ *
          ∑ f : Fin (M_N + k.val) → Fin m,
            (if slotHits ((List.finRange (M_N + k.val)).map f) y = 1 then q else 1) =
          1 - (1 - q) * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1) := by
        simpa [FinProb.expect, FinProb.unif, Fintype.card_pi, Finset.mul_sum] using hp4
      rw [← hp4', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    simp_rw [hinner]
    have hsplit : ∀ k : Fin (K_max - M_N + 1),
        tailProb M_N K_max k *
          (1 - (1 - q) * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1)) =
        tailProb M_N K_max k -
          (1 - q) * (tailProb M_N K_max k * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1)) := by
      intro k; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, tailProb_sum_one hMN hlt]
  rw [hexp]
  have hcap := tailCapped_ge_tailS hMN hlt hx0 hx1 hKx
  have h1mq : 0 ≤ 1 - q := by linarith
  have hle1 : 1 - (1 - q) * ∑ k : Fin (K_max - M_N + 1),
      tailProb M_N K_max k * ((M_N + k.val : ℕ) : ℝ) * x * (1 - x) ^ (M_N + k.val - 1) ≤
      1 - (1 - q) * (((M_N - 1 : ℕ) : ℝ) * (x * tailS M_N x)) := by
    nlinarith
  refine le_trans hle1 ?_
  have hadd := Real.add_one_le_exp (-((1 - q) * ((M_N - 1 : ℕ) : ℝ) * (x * tailS M_N x)))
  linarith

/-- Standalone factored-sum identity for Pool 2 (`RS-pairs(1/2, 7, 6)`), split out to keep
    `pool2_rs_expect_le` well within default Lean heartbeats. -/
private theorem pool2_sum_factor {dAB dAA sA sB : ℕ}
    (eA : Fin dAB ⊕ Fin dAA × Fin 2 ≃ Fin sA) (eB : Fin dAB ≃ Fin sB)
    (q V W u v : ℝ) :
    ∑ zA : Fin sA → Bool, ∑ zB : Fin sB → Bool,
      ((∏ i : Fin dAB, if xor (zA (eA (Sum.inl i))) (zB (eB i)) then q else 1) *
       (∏ j : Fin dAA, if xor (zA (eA (Sum.inr (j, 0)))) (zA (eA (Sum.inr (j, 1)))) then q else 1)) *
      (∏ i : Fin sA, if zA i then V * u else 1 - u) *
      (∏ j : Fin sB, if zB j then W * v else 1 - v) =
    pAB q V W u v ^ dAB * pAA q V u ^ dAA := by
  let f2 (zA : Fin sA → Bool) (zB : Fin sB → Bool) : ℝ :=
    (∏ i : Fin dAB, if xor (zA (eA (Sum.inl i))) (zB (eB i)) then q else 1) *
    (∏ j : Fin dAA, if xor (zA (eA (Sum.inr (j, 0)))) (zA (eA (Sum.inr (j, 1)))) then q else 1)
  change ∑ zA : Fin sA → Bool, ∑ zB : Fin sB → Bool,
      f2 zA zB * (∏ i : Fin sA, if zA i then V * u else 1 - u) *
        (∏ j : Fin sB, if zB j then W * v else 1 - v) = _
  let eSplitA : (Fin sA → Bool) ≃ (Fin dAB → Bool) × (Fin dAA → Bool × Bool) :=
    { toFun := fun zA => (fun i => zA (eA (Sum.inl i)),
                          fun j => (zA (eA (Sum.inr (j, 0))), zA (eA (Sum.inr (j, 1)))))
      invFun := fun p idx =>
        match eA.symm idx with
        | Sum.inl i => p.1 i
        | Sum.inr (j, b) => if b = 0 then (p.2 j).1 else (p.2 j).2
      left_inv := fun zA => funext fun idx => by
        dsimp only
        generalize hidx : eA.symm idx = s
        have hidx' : idx = eA s := (Equiv.symm_apply_eq eA).mp hidx
        subst hidx'
        rcases s with i | ⟨j, b⟩
        · rfl
        · match b with | 0 => rfl | 1 => rfl
      right_inv := fun ⟨g1, g2⟩ => Prod.ext (funext fun i => by simp)
        (funext fun j => Prod.ext (by simp) (by simp)) }
  let eSplitB : (Fin sB → Bool) ≃ (Fin dAB → Bool) :=
    Equiv.arrowCongr eB.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp eSplitA.symm]
  simp_rw [← Equiv.sum_comp eSplitB.symm]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (gAB_A : Fin dAB → Bool) (gAA : Fin dAA → Bool × Bool) (gAB_B : Fin dAB → Bool),
      f2 (eSplitA.symm (gAB_A, gAA)) (eSplitB.symm gAB_B) *
        (∏ i : Fin sA, if eSplitA.symm (gAB_A, gAA) i then V * u else 1 - u) *
        (∏ j : Fin sB, if eSplitB.symm gAB_B j then W * v else 1 - v) =
      (∏ i : Fin dAB, (if xor (gAB_A i) (gAB_B i) then q else 1) *
          (if gAB_A i then V * u else 1 - u) * (if gAB_B i then W * v else 1 - v)) *
      (∏ j : Fin dAA, (if xor (gAA j).1 (gAA j).2 then q else 1) *
          (if (gAA j).1 then V * u else 1 - u) * (if (gAA j).2 then V * u else 1 - u)) := by
    intro gAB_A gAA gAB_B
    have hf2_s : f2 (eSplitA.symm (gAB_A, gAA)) (eSplitB.symm gAB_B) =
        (∏ i : Fin dAB, if xor (gAB_A i) (gAB_B i) then q else 1) *
        (∏ j : Fin dAA, if xor (gAA j).1 (gAA j).2 then q else 1) := by
      dsimp only [f2, eSplitA, eSplitB]; simp
    have hpA_s : ∏ i : Fin sA, (if eSplitA.symm (gAB_A, gAA) i then V * u else 1 - u) =
        (∏ i : Fin dAB, if gAB_A i then V * u else 1 - u) *
        (∏ j : Fin dAA, (if (gAA j).1 then V * u else 1 - u) * (if (gAA j).2 then V * u else 1 - u)) := by
      rw [← Equiv.prod_comp eA, Fintype.prod_sum_type, Fintype.prod_prod_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => by simp [eSplitA]
      · refine Finset.prod_congr rfl fun j _ => by
          rw [Fin.prod_univ_two]; simp [eSplitA]
    have hpB_s : ∏ j : Fin sB, (if eSplitB.symm gAB_B j then W * v else 1 - v) =
        ∏ i : Fin dAB, if gAB_B i then W * v else 1 - v := by
      rw [← Equiv.prod_comp eB]
      refine Finset.prod_congr rfl fun i _ => by simp [eSplitB]
    rw [hf2_s, hpA_s, hpB_s]
    simp_rw [Finset.prod_mul_distrib]; ring
  simp_rw [hterm]
  have hpull : ∀ gAB_A : Fin dAB → Bool,
      ∑ gAA : Fin dAA → Bool × Bool, ∑ gAB_B : Fin dAB → Bool,
        (∏ i : Fin dAB, (if xor (gAB_A i) (gAB_B i) then q else 1) *
          (if gAB_A i then V * u else 1 - u) * (if gAB_B i then W * v else 1 - v)) *
        (∏ j : Fin dAA, (if xor (gAA j).1 (gAA j).2 then q else 1) *
          (if (gAA j).1 then V * u else 1 - u) * (if (gAA j).2 then V * u else 1 - u)) =
      (∑ gAB_B : Fin dAB → Bool, ∏ i : Fin dAB, (if xor (gAB_A i) (gAB_B i) then q else 1) *
          (if gAB_A i then V * u else 1 - u) * (if gAB_B i then W * v else 1 - v)) *
      (∑ gAA : Fin dAA → Bool × Bool, ∏ j : Fin dAA, (if xor (gAA j).1 (gAA j).2 then q else 1) *
          (if (gAA j).1 then V * u else 1 - u) * (if (gAA j).2 then V * u else 1 - u)) := by
    intro gAB_A
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  simp_rw [hpull, ← Finset.sum_mul]
  congr 1
  · have hprod_sum :
        ∑ gAB_A : Fin dAB → Bool, ∑ gAB_B : Fin dAB → Bool,
          ∏ i : Fin dAB, ((if xor (gAB_A i) (gAB_B i) then q else 1) *
            (if gAB_A i then V * u else 1 - u)) * (if gAB_B i then W * v else 1 - v) =
        ∑ p : (Fin dAB → Bool) × (Fin dAB → Bool),
          ∏ i : Fin dAB, ((if xor (p.1 i) (p.2 i) then q else 1) *
            (if p.1 i then V * u else 1 - u)) * (if p.2 i then W * v else 1 - v) :=
      (Fintype.sum_prod_type (fun p : (Fin dAB → Bool) × (Fin dAB → Bool) =>
        ∏ i : Fin dAB, ((if xor (p.1 i) (p.2 i) then q else 1) *
          (if p.1 i then V * u else 1 - u)) * (if p.2 i then W * v else 1 - v))).symm
    rw [hprod_sum]
    let ePair : (Fin dAB → Bool) × (Fin dAB → Bool) ≃ (Fin dAB → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun g => (fun i => (g i).1, fun i => (g i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp ePair.symm]
    dsimp only [ePair, Equiv.coe_fn_symm_mk]
    refine Eq.trans (Fintype.prod_sum (fun (_ : Fin dAB) (b : Bool × Bool) =>
      ((if xor b.1 b.2 then q else 1) * (if b.1 then V * u else 1 - u)) * (if b.2 then W * v else 1 - v))).symm ?_
    have h1pair : ∑ b : Bool × Bool, ((if xor b.1 b.2 then q else 1) *
        (if b.1 then V * u else 1 - u)) * (if b.2 then W * v else 1 - v) = pAB q V W u v := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      unfold pAB; simp; ring
    simp_rw [h1pair]; simp [Finset.prod_const]
  · rw [← Fintype.prod_sum (fun (_ : Fin dAA) (b : Bool × Bool) =>
      (if xor b.1 b.2 then q else 1) * (if b.1 then V * u else 1 - u) * (if b.2 then V * u else 1 - u))]
    have h1pair : ∑ b : Bool × Bool, (if xor b.1 b.2 then q else 1) *
        (if b.1 then V * u else 1 - u) * (if b.2 then V * u else 1 - u) = pAA q V u := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      unfold pAA; simp; ring
    simp_rw [h1pair]; simp [Finset.prod_const]

/-- Pool 2 (`RS-pairs(1/2, 7, 6)`, `4 ∣ m`): exact `FinProb` and combined `choose m k * E[q^Z₂]` bound
    via Lemma 5.1 (4-line AM-GM strong concavity). -/
private theorem pool2_rs_expect_le {m : ℕ} (hm4 : 4 ∣ m) (hm_pos_nat : 1 ≤ m)
    {q V W lam0 : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hV : q ≤ V) (hW : q ≤ W) (hcAA : 0 < cAA q V)
    (y : Fin m → Bool)
    (hy0 : 1 ≤ maskWeight y) (hym : maskWeight y < m)
    (hu0_pos : 0 < (maskWeight y : ℝ) / m + ((maskWeight y : ℝ) / m * lam0 * (1 - (maskWeight y : ℝ) / m)) / 2)
    (hu0_lt : (maskWeight y : ℝ) / m + ((maskWeight y : ℝ) / m * lam0 * (1 - (maskWeight y : ℝ) / m)) / 2 < 1)
    (hv0_pos : 0 < (maskWeight y : ℝ) / m - ((maskWeight y : ℝ) / m * lam0 * (1 - (maskWeight y : ℝ) / m)) / 2)
    (hv0_lt : (maskWeight y : ℝ) / m - ((maskWeight y : ℝ) / m * lam0 * (1 - (maskWeight y : ℝ) / m)) / 2 < 1) :
    let h := m / 2
    let sA := 7 * h
    let sB := 6 * h
    let dAB := 3 * m
    let dAA := m / 4
    let dTot := dAB + dAA
    let P_rs := ((FinProb.unif (Equiv.Perm (Fin m))).prod
      ((FinProb.unif (Equiv.Perm (Fin sA))).prod (FinProb.unif (Equiv.Perm (Fin sB)))))
    let mkSlots (ω : Equiv.Perm (Fin m) × Equiv.Perm (Fin sA) × Equiv.Perm (Fin sB)) :
        Fin dTot → List (Fin m) := fun i =>
      let bitA (idx : Fin sA) : Fin m := ω.1 ⟨idx.val % h, by have := Nat.mod_lt idx.val (show 0 < h by omega); omega⟩
      let bitB (idx : Fin sB) : Fin m := ω.1 ⟨h + idx.val % h, by have := Nat.mod_lt idx.val (show 0 < h by omega); omega⟩
      if hi : i.val < dAB then
        [bitA (ω.2.1 ⟨i.val, by omega⟩), bitB (ω.2.2 ⟨i.val, by omega⟩)]
      else
        let j := i.val - dAB
        [bitA (ω.2.1 ⟨dAB + 2 * j, by omega⟩), bitA (ω.2.1 ⟨dAB + 2 * j + 1, by omega⟩)]
    (Nat.choose m (maskWeight y) : ℝ) *
      P_rs.expect (fun ω => q ^ countUniqueHits (mkSlots ω) y) ≤
      ((m : ℝ) + 1) * ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
        Real.exp ((m : ℝ) * pool2Term q V W lam0 ((maskWeight y : ℝ) / (m : ℝ))) := by
  intro h sA sB dAB dAA dTot P_rs mkSlots
  have hVpos : 0 < V := lt_of_lt_of_le hq0 hV
  have hWpos : 0 < W := lt_of_lt_of_le hq0 hW
  have hh_pos : 1 ≤ h := by omega
  have hsA_pos : 1 ≤ sA := by omega
  have hsB_pos : 1 ≤ sB := by omega
  have h2h : 2 * h = m := by omega
  have hsA_eq : sA = dAB + 2 * dAA := by omega
  have hsB_eq : sB = dAB := by omega
  set k := maskWeight y
  set x := (k : ℝ) / (m : ℝ)
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hh_r : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hm_r
  have hx1 : x < 1 := (div_lt_one hm_r).mpr (Nat.cast_lt.mpr hym)
  -- Step 1: Bound inner expectation over `(πA, πB)` for any fixed partition `πP`.
  have hsA_eq' : dAB + dAA * 2 = sA := by omega
  let eA : Fin dAB ⊕ (Fin dAA × Fin 2) ≃ Fin sA :=
    (Equiv.sumCongr (Equiv.refl (Fin dAB)) (rowMajorEquiv dAA 2)).trans
      (finSumFinEquiv.trans (finCongr hsA_eq'))
  let eB : Fin dAB ≃ Fin sB := finCongr hsB_eq.symm
  have hinner : ∀ πP : Equiv.Perm (Fin m),
      let zP : Fin m → Bool := fun i => y (πP i)
      let kA : ℕ := maskWeight (fun j : Fin h => zP ⟨j.val, by omega⟩)
      let kB : ℕ := maskWeight (fun j : Fin h => zP ⟨h + j.val, by omega⟩)
      let u : ℝ := (kA : ℝ) / (h : ℝ)
      let v : ℝ := (kB : ℝ) / (h : ℝ)
      ((FinProb.unif (Equiv.Perm (Fin sA))).prod (FinProb.unif (Equiv.Perm (Fin sB)))).expect
          (fun p => q ^ countUniqueHits (mkSlots (πP, p)) y) ≤
        ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
          Real.exp ((m : ℝ) * (3 * Real.log (pAB q V W u v) + (1 / 4) * Real.log (pAA q V u) -
            (7 / 2) * u * Real.log V - 3 * v * Real.log W)) := by
    intro πP zP kA kB u v
    let yA : Fin sA → Bool := fun idx => zP ⟨idx.val % h, by have := Nat.mod_lt idx.val (by omega : 0 < h); omega⟩
    let yB : Fin sB → Bool := fun idx => zP ⟨h + idx.val % h, by have := Nat.mod_lt idx.val (by omega : 0 < h); omega⟩
    have hyA_wt : maskWeight yA = 7 * kA := by
      let eRep : Fin 7 × Fin h ≃ Fin sA := rowMajorEquiv 7 h
      unfold maskWeight
      have hbij : (Finset.univ.filter fun idx : Fin sA => yA idx = true).card =
          (Finset.univ.filter fun p : Fin 7 × Fin h => zP ⟨p.2.val, by omega⟩ = true).card := by
        refine Finset.card_bij (fun idx _ => eRep.symm idx) ?_ ?_ ?_
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yA] at hidx ⊢
          have hmod : idx.val % h = (eRep.symm idx).2.val := rfl
          simpa [hmod] using hidx
        · intro i₁ _ i₂ _ h'; dsimp only at h'; exact eRep.symm.injective h'
        · intro p hp
          refine ⟨eRep p, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yA] at hp ⊢
          have hmod : (eRep p).val % h = p.2.val := rowMajorEquiv_val_mod p
          simpa [hmod] using hp
      rw [hbij]
      have hprod : (Finset.univ.filter fun p : Fin 7 × Fin h => zP ⟨p.2.val, by omega⟩ = true) =
          (Finset.univ : Finset (Fin 7)) ×ˢ (Finset.univ.filter fun j : Fin h => zP ⟨j.val, by omega⟩ = true) := by
        ext p; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]; rfl
    have hyB_wt : maskWeight yB = 6 * kB := by
      let eRep : Fin 6 × Fin h ≃ Fin sB := rowMajorEquiv 6 h
      unfold maskWeight
      have hbij : (Finset.univ.filter fun idx : Fin sB => yB idx = true).card =
          (Finset.univ.filter fun p : Fin 6 × Fin h => zP ⟨h + p.2.val, by omega⟩ = true).card := by
        refine Finset.card_bij (fun idx _ => eRep.symm idx) ?_ ?_ ?_
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yB] at hidx ⊢
          have hmod : idx.val % h = (eRep.symm idx).2.val := rfl
          simpa [hmod] using hidx
        · intro i₁ _ i₂ _ h'; dsimp only at h'; exact eRep.symm.injective h'
        · intro p hp
          refine ⟨eRep p, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, yB] at hp ⊢
          have hmod : (eRep p).val % h = p.2.val := rowMajorEquiv_val_mod p
          simpa [hmod] using hp
      rw [hbij]
      have hprod : (Finset.univ.filter fun p : Fin 6 × Fin h => zP ⟨h + p.2.val, by omega⟩ = true) =
          (Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ.filter fun j : Fin h => zP ⟨h + j.val, by omega⟩ = true) := by
        ext p; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]; rfl
    have hu_eq : (maskWeight yA : ℝ) / (sA : ℝ) = u := by
      rw [hyA_wt]; dsimp only [sA, u]; push_cast; field_simp
    have hv_eq : (maskWeight yB : ℝ) / (sB : ℝ) = v := by
      rw [hyB_wt]; dsimp only [sB, v]; push_cast; field_simp
    let f2 (zA : Fin sA → Bool) (zB : Fin sB → Bool) : ℝ :=
      (∏ i : Fin dAB, if xor (zA (eA (Sum.inl i))) (zB (eB i)) then q else 1) *
      (∏ j : Fin dAA, if xor (zA (eA (Sum.inr (j, 0)))) (zA (eA (Sum.inr (j, 1)))) then q else 1)
    have hf2_eq : ∀ p : Equiv.Perm (Fin sA) × Equiv.Perm (Fin sB),
        q ^ countUniqueHits (mkSlots (πP, p)) y =
        f2 (fun i => yA (p.1 i)) (fun j => yB (p.2 j)) := by
      intro p
      have hxor_hit : ∀ b1 b2 : Bool,
          (List.countP (fun b => b) [b1, b2] = 1) ↔ (xor b1 b2 = true) := by
        intro b1 b2; cases b1 <;> cases b2 <;> decide
      unfold countUniqueHits f2
      have hsplit_tot :
          (Finset.univ.filter fun i : Fin dTot => slotHits (mkSlots (πP, p) i) y = 1).card =
          (Finset.univ.filter fun i : Fin dAB => xor (yA (p.1 (eA (Sum.inl i)))) (yB (p.2 (eB i))) = true).card +
          (Finset.univ.filter fun j : Fin dAA =>
            xor (yA (p.1 (eA (Sum.inr (j, 0))))) (yA (p.1 (eA (Sum.inr (j, 1))))) = true).card := by
        have h1 : (Finset.univ.filter fun i : Fin dTot => slotHits (mkSlots (πP, p) i) y = 1).card =
            (Finset.univ.filter fun i : Fin dTot => slotHits (mkSlots (πP, p) i) y = 1 ∧ i.val < dAB).card +
            (Finset.univ.filter fun i : Fin dTot => slotHits (mkSlots (πP, p) i) y = 1 ∧ ¬ i.val < dAB).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          · rw [Finset.disjoint_left]; intro i h1 h2
            exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        rw [h1]; congr 1
        · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.2⟩) ?_ ?_ ?_
          · intro i hi
            have ⟨hhit, hlt⟩ := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [mkSlots, dif_pos hlt, slotHits, List.countP_cons, List.countP_nil] at hhit
            have hA_idx : eA (Sum.inl ⟨i.val, hlt⟩) = ⟨i.val, by omega⟩ := by
              ext; simp [eA, finSumFinEquiv]
            have hB_idx : eB ⟨i.val, hlt⟩ = ⟨i.val, by omega⟩ := by ext; simp [eB]
            rw [hA_idx, hB_idx]
            dsimp only [yA, yB, zP]
            have hcnt := hxor_hit (y (πP ⟨(p.1 ⟨i.val, by omega⟩).val % h, by have := Nat.mod_lt (p.1 ⟨i.val, by omega⟩).val (by omega : 0 < h); omega⟩))
              (y (πP ⟨h + (p.2 ⟨i.val, by omega⟩).val % h, by have := Nat.mod_lt (p.2 ⟨i.val, by omega⟩).val (by omega : 0 < h); omega⟩))
            simp only [List.countP_cons, List.countP_nil] at hcnt
            exact hcnt.mp hhit
          · intro i₁ _ i₂ _ heq; dsimp only at heq; exact Fin.ext (congrArg (Fin.val : Fin dAB → ℕ) heq)
          · intro i hi
            refine ⟨⟨i.val, by omega⟩, ?_, rfl⟩
            have hxor := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, and_true]
            simp only [mkSlots, dif_pos i.isLt, slotHits, List.countP_cons, List.countP_nil]
            have hA_idx : eA (Sum.inl i) = ⟨i.val, by omega⟩ := by ext; simp [eA, finSumFinEquiv]
            have hB_idx : eB i = ⟨i.val, by omega⟩ := by ext; simp [eB]
            rw [hA_idx, hB_idx] at hxor
            dsimp only [yA, yB, zP] at hxor
            have hcnt := hxor_hit (y (πP ⟨(p.1 ⟨i.val, by omega⟩).val % h, by have := Nat.mod_lt (p.1 ⟨i.val, by omega⟩).val (by omega : 0 < h); omega⟩))
              (y (πP ⟨h + (p.2 ⟨i.val, by omega⟩).val % h, by have := Nat.mod_lt (p.2 ⟨i.val, by omega⟩).val (by omega : 0 < h); omega⟩))
            simp only [List.countP_cons, List.countP_nil] at hcnt
            exact hcnt.mpr hxor
        · refine Finset.card_bij (fun i hi => ⟨i.val - dAB, by have := i.isLt; have := (Finset.mem_filter.mp hi).2.2; omega⟩) ?_ ?_ ?_
          · intro i hi
            have ⟨hhit, hge⟩ := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [mkSlots, dif_neg hge, slotHits, List.countP_cons, List.countP_nil] at hhit
            have h0 : eA (Sum.inr (⟨i.val - dAB, by omega⟩, 0)) = ⟨dAB + 2 * (i.val - dAB), by omega⟩ := by
              ext; simp [eA, finSumFinEquiv, rowMajorEquiv]; omega
            have h1' : eA (Sum.inr (⟨i.val - dAB, by omega⟩, 1)) = ⟨dAB + 2 * (i.val - dAB) + 1, by omega⟩ := by
              ext; simp [eA, finSumFinEquiv, rowMajorEquiv]; omega
            rw [h0, h1']; dsimp only [yA, zP]
            have hcnt := hxor_hit
              (y (πP ⟨(p.1 ⟨dAB + 2 * (i.val - dAB), by omega⟩).val % h, by have := Nat.mod_lt (p.1 ⟨dAB + 2 * (i.val - dAB), by omega⟩).val (by omega : 0 < h); omega⟩))
              (y (πP ⟨(p.1 ⟨dAB + 2 * (i.val - dAB) + 1, by omega⟩).val % h, by have := Nat.mod_lt (p.1 ⟨dAB + 2 * (i.val - dAB) + 1, by omega⟩).val (by omega : 0 < h); omega⟩))
            simp only [List.countP_cons, List.countP_nil] at hcnt
            exact hcnt.mp hhit
          · intro i₁ hi₁ i₂ hi₂ heq
            dsimp only at heq
            have h1' := (Finset.mem_filter.mp hi₁).2.2
            have h2' := (Finset.mem_filter.mp hi₂).2.2
            have hv : i₁.val - dAB = i₂.val - dAB := congrArg (Fin.val : Fin dAA → ℕ) heq
            exact Fin.ext (by omega)
          · intro j hj
            refine ⟨⟨dAB + j.val, by omega⟩, ?_, by ext; simp⟩
            have hxor := (Finset.mem_filter.mp hj).2
            have hnge : ¬ dAB + j.val < dAB := by omega
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hnge⟩
            simp only [mkSlots, dif_neg hnge, slotHits, List.countP_cons, List.countP_nil, Nat.add_sub_cancel_left]
            have h0 : eA (Sum.inr (j, 0)) = ⟨dAB + 2 * j.val, by omega⟩ := by
              ext; simp [eA, finSumFinEquiv, rowMajorEquiv]; omega
            have h1' : eA (Sum.inr (j, 1)) = ⟨dAB + 2 * j.val + 1, by omega⟩ := by
              ext; simp [eA, finSumFinEquiv, rowMajorEquiv]; omega
            rw [h0, h1'] at hxor; dsimp only [yA, zP] at hxor
            have hcnt := hxor_hit
              (y (πP ⟨(p.1 ⟨dAB + 2 * j.val, by omega⟩).val % h, by have := Nat.mod_lt (p.1 ⟨dAB + 2 * j.val, by omega⟩).val (by omega : 0 < h); omega⟩))
              (y (πP ⟨(p.1 ⟨dAB + 2 * j.val + 1, by omega⟩).val % h, by have := Nat.mod_lt (p.1 ⟨dAB + 2 * j.val + 1, by omega⟩).val (by omega : 0 < h); omega⟩))
            simp only [List.countP_cons, List.countP_nil] at hcnt
            exact hcnt.mpr hxor
      rw [hsplit_tot, pow_add]
      congr 1 <;> rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hf2_eq]
    have hf2_nn : ∀ zA zB, 0 ≤ f2 zA zB := fun zA zB =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
        (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
    have htilt2 := unif_perm_tilt2_le hsA_pos hsB_pos yA yB hVpos hWpos hf2_nn
    rw [hu_eq, hv_eq, hyA_wt, hyB_wt] at htilt2
    refine le_trans htilt2 ?_
    -- Compute the factored product sum `= pAB(u, v)^dAB * pAA(u)^dAA`!
    have hsum_fac :
        ∑ zA : Fin sA → Bool, ∑ zB : Fin sB → Bool,
          f2 zA zB * (∏ i : Fin sA, if zA i then V * u else 1 - u) *
            (∏ j : Fin sB, if zB j then W * v else 1 - v) =
        pAB q V W u v ^ dAB * pAA q V u ^ dAA :=
      pool2_sum_factor eA eB q V W u v
    rw [hsum_fac]
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg kA) hh_r.le
    have hu1 : u ≤ 1 := (div_le_one hh_r).mpr (Nat.cast_le.mpr (maskWeight_le _))
    have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg kB) hh_r.le
    have hv1 : v ≤ 1 := (div_le_one hh_r).mpr (Nat.cast_le.mpr (maskWeight_le _))
    have hABp := pAB_pos hq0 hVpos hWpos hu0 hu1 hv0 hv1
    have hAAp := pAA_pos hq0 hq1 hVpos hu0 hu1
    have hexp_eq : V ^ (-(↑(7 * kA) : ℤ)) * W ^ (-(↑(6 * kB) : ℤ)) *
        (pAB q V W u v ^ dAB * pAA q V u ^ dAA) =
        Real.exp ((m : ℝ) * (3 * Real.log (pAB q V W u v) + (1 / 4) * Real.log (pAA q V u) -
          (7 / 2) * u * Real.log V - 3 * v * Real.log W)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        Real.rpow_def_of_pos hVpos, Real.rpow_def_of_pos hWpos,
        Real.rpow_def_of_pos hABp, Real.rpow_def_of_pos hAAp,
        ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hdAB_r : (dAB : ℝ) = 3 * (m : ℝ) := by dsimp [dAB]; push_cast; ring
      have hdAA_r : (dAA : ℝ) = (m : ℝ) / 4 := by
        dsimp [dAA]
        have : (4 : ℕ) * (m / 4) = m := Nat.mul_div_cancel' hm4
        have : (4 : ℝ) * ((m / 4 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
        linarith
      have hh_eq_m : (2 : ℝ) * (h : ℝ) = (m : ℝ) := by exact_mod_cast h2h
      have hkA_r : ((7 * kA : ℕ) : ℝ) = (m : ℝ) * ((7 / 2) * u) := by
        push_cast; rw [← hh_eq_m]; dsimp only [u]; field_simp [hh_r.ne']
      have hkB_r : ((6 * kB : ℕ) : ℝ) = (m : ℝ) * (3 * v) := by
        push_cast; rw [← hh_eq_m]; dsimp only [v]; field_simp [hh_r.ne']; ring
      rw [hdAB_r, hdAA_r, hkA_r, hkB_r]; ring
    refine le_of_eq ?_
    calc ((sA : ℝ) + 1) * ((sB : ℝ) + 1) * V ^ (-(↑(7 * kA) : ℤ)) * W ^ (-(↑(6 * kB) : ℤ)) *
          (pAB q V W u v ^ dAB * pAA q V u ^ dAA)
        = ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
            (V ^ (-(↑(7 * kA) : ℤ)) * W ^ (-(↑(6 * kB) : ℤ)) * (pAB q V W u v ^ dAB * pAA q V u ^ dAA)) := by ring
      _ = _ := by rw [hexp_eq]
  -- Step 2: Average over the outer partition `πP`, cancelling `choose m k` identically!
  rw [FinProb.prod_expect_iter]
  have hout := (FinProb.unif (Equiv.Perm (Fin m))).expect_mono hinner
  have hmul_ch := mul_le_mul_of_nonneg_left hout (Nat.cast_nonneg (Nat.choose m k))
  refine le_trans hmul_ch ?_
  rw [unif_perm_eq_avg_weight y (fun zP =>
    let kA := maskWeight (fun j : Fin h => zP ⟨j.val, by omega⟩)
    let kB := maskWeight (fun j : Fin h => zP ⟨h + j.val, by omega⟩)
    let u := (kA : ℝ) / (h : ℝ)
    let v := (kB : ℝ) / (h : ℝ)
    ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
      Real.exp ((m : ℝ) * (3 * Real.log (pAB q V W u v) + (1 / 4) * Real.log (pAA q V u) -
        (7 / 2) * u * Real.log V - 3 * v * Real.log W)))]
  have hch_ne : (Nat.choose m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (maskWeight_le y)).ne'
  rw [mul_div_cancel₀ _ hch_ne]
  -- Group `zP ∈ S_k` by `j = kA(zP) ∈ Fin (m + 1)`
  let Sk := (Finset.univ : Finset (Fin m → Bool)).filter (fun z => maskWeight z = k)
  let kAOf (z : Fin m → Bool) : ℕ := maskWeight (fun j : Fin h => z ⟨j.val, by omega⟩)
  let kBOf (z : Fin m → Bool) : ℕ := maskWeight (fun j : Fin h => z ⟨h + j.val, by omega⟩)
  have hsum_AB : ∀ z : Fin m → Bool, kAOf z + kBOf z = maskWeight z := by
    intro z
    unfold kAOf kBOf maskWeight
    let eH : Fin h ⊕ Fin h ≃ Fin m := finSumFinEquiv.trans (finCongr (show h + h = m by omega))
    have hbij : (Finset.univ.filter fun i : Fin m => z i = true).card =
        (Finset.univ.filter fun s : Fin h ⊕ Fin h => z (eH s) = true).card := by
      refine Finset.card_bij (fun i _ => eH.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa using hi
      · intro i₁ _ i₂ _ h'; dsimp only at h'; exact eH.symm.injective h'
      · intro s hs; refine ⟨eH s, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs
    rw [hbij]
    have hunion : (Finset.univ.filter fun s : Fin h ⊕ Fin h => z (eH s) = true) =
        (Finset.univ.filter fun j : Fin h => z ⟨j.val, by omega⟩ = true).image Sum.inl ∪
        (Finset.univ.filter fun j : Fin h => z ⟨h + j.val, by omega⟩ = true).image Sum.inr := by
      ext s
      rcases s with j | j
      · have hcast : eH (Sum.inl j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [eH, finSumFinEquiv])
        simp [hcast]
      · have hcast : eH (Sum.inr j) = ⟨h + j.val, by omega⟩ := Fin.ext (by simp [eH, finSumFinEquiv, add_comm])
        simp [hcast]
    rw [hunion, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
    · rw [Finset.disjoint_left]; intro s h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hcontra⟩ := Finset.mem_image.mp h2
      cases hcontra
  let slice (j : Fin (m + 1)) : Finset (Fin m → Bool) := Sk.filter (fun z => kAOf z = j.val)
  have hSk_part : Sk = Finset.univ.biUnion slice := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, slice, Finset.mem_filter]
    constructor
    · intro hz
      have hle : kAOf z ≤ m := le_trans (maskWeight_le _) (by omega)
      exact ⟨⟨kAOf z, Nat.lt_succ_of_le hle⟩, hz, rfl⟩
    · rintro ⟨_, hz, _⟩; exact hz
  have hSk_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) slice := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z h1 h2
    exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  change ∑ z ∈ Sk, _ ≤ _
  rw [hSk_part, Finset.sum_biUnion hSk_disj]
  have hslice_bound : ∀ j : Fin (m + 1),
      ∑ z ∈ slice j,
        ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
          Real.exp ((m : ℝ) * (3 * Real.log (pAB q V W ((kAOf z : ℝ) / h) ((kBOf z : ℝ) / h)) +
            (1 / 4) * Real.log (pAA q V ((kAOf z : ℝ) / h)) -
            (7 / 2) * ((kAOf z : ℝ) / h) * Real.log V - 3 * ((kBOf z : ℝ) / h) * Real.log W)) ≤
      ((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp ((m : ℝ) * pool2Term q V W lam0 x) := by
    intro j
    by_cases hempty : (slice j).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hempty
      have hz₀_Sk : maskWeight z₀ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₀).1).2
      have hj_eq : kAOf z₀ = j.val := (Finset.mem_filter.mp hz₀).2
      have hj_le_h : j.val ≤ h := hj_eq ▸ maskWeight_le _
      have hj_le_k : j.val ≤ k := by have := hsum_AB z₀; omega
      have hkj_le_h : k - j.val ≤ h := by
        have hkB_le : kBOf z₀ ≤ h := maskWeight_le _
        have := hsum_AB z₀; omega
      have hcard_slice : (slice j).card ≤ Nat.choose h j.val * Nat.choose h (k - j.val) := by
        let Sh (r : ℕ) := (Finset.univ : Finset (Fin h → Bool)).filter (fun w => maskWeight w = r)
        have hSh_card : ∀ r, (Sh r).card = Nat.choose h r := by
          intro r
          have hbij : (Sh r).card = (Finset.powersetCard r (Finset.univ : Finset (Fin h))).card := by
            refine Finset.card_bij (fun w _ => Finset.univ.filter fun i : Fin h => w i = true) ?_ ?_ ?_
            · intro w hw; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
            · intro w₁ _ w₂ _ heq; dsimp only at heq; funext i
              have hi : i ∈ Finset.univ.filter (fun l => w₁ l = true) ↔ i ∈ Finset.univ.filter (fun l => w₂ l = true) := by rw [heq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
            · intro s hs; rw [Finset.mem_powersetCard] at hs
              refine ⟨fun i => decide (i ∈ s), ?_, by ext i; simp⟩
              simp only [Sh, Finset.mem_filter, Finset.mem_univ, true_and, maskWeight]
              convert hs.2 using 2; ext i; simp
          rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [← hSh_card j.val, ← hSh_card (k - j.val), ← Finset.card_product]
        refine Finset.card_le_card_of_injOn
          (fun z => (fun i : Fin h => z ⟨i.val, by omega⟩, fun i : Fin h => z ⟨h + i.val, by omega⟩)) ?_ ?_
        · intro z hz
          have hzSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hzkA := (Finset.mem_filter.mp hz).2
          have hzkB : kBOf z = k - j.val := by have := hsum_AB z; omega
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzkA⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzkB⟩⟩
        · intro z₁ _ z₂ _ heq
          funext i
          have hilt : i.val < m := i.isLt
          by_cases hi : i.val < h
          · have h1 := congrFun (Prod.mk.inj heq).1 ⟨i.val, hi⟩
            simpa using h1
          · have h2 := congrFun (Prod.mk.inj heq).2 ⟨i.val - h, by omega⟩
            have hi' : (⟨h + (i.val - h), by omega⟩ : Fin m) = i := by ext; dsimp only; omega
            simpa [hi'] using h2
      set u := (j.val : ℝ) / (h : ℝ)
      set v := ((k - j.val : ℕ) : ℝ) / (h : ℝ)
      have hconst : ∑ z ∈ slice j,
          ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
            Real.exp ((m : ℝ) * (3 * Real.log (pAB q V W ((kAOf z : ℝ) / h) ((kBOf z : ℝ) / h)) +
              (1 / 4) * Real.log (pAA q V ((kAOf z : ℝ) / h)) -
              (7 / 2) * ((kAOf z : ℝ) / h) * Real.log V - 3 * ((kBOf z : ℝ) / h) * Real.log W)) =
          ((slice j).card : ℝ) * (((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
            Real.exp ((m : ℝ) * (3 * Real.log (pAB q V W u v) + (1 / 4) * Real.log (pAA q V u) -
              (7 / 2) * u * Real.log V - 3 * v * Real.log W))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzk := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
        have hza := (Finset.mem_filter.mp hz).2
        have hzb : kBOf z = k - j.val := by have := hsum_AB z; omega
        rw [hza, hzb]
      rw [hconst]
      have hch_exp : ((slice j).card : ℝ) ≤ Real.exp ((h : ℝ) * binEntropy u + (h : ℝ) * binEntropy v) := by
        have hc_r : ((slice j).card : ℝ) ≤ (Nat.choose h j.val : ℝ) * (Nat.choose h (k - j.val) : ℝ) := by
          exact_mod_cast hcard_slice
        have h1 := choose_le_exp_binEntropy hh_pos hj_le_h
        have h2 := choose_le_exp_binEntropy hh_pos hkj_le_h
        rw [Real.exp_add]
        exact le_trans hc_r (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hh_m : (h : ℝ) = (m : ℝ) / 2 := by
        have h2 : (2 : ℝ) * (h : ℝ) = (m : ℝ) := by exact_mod_cast h2h
        rw [← h2]; ring
      have huv_sum : u + v = 2 * x := by
        dsimp only [u, v, x]
        rw [Nat.cast_sub hj_le_k, hh_m]
        field_simp [hm_r.ne']; ring
      have hx_uv : x = (u + v) / 2 := by rw [huv_sum]; ring
      have hu_eq' : x + (u - v) / 2 = u := by rw [hx_uv]; ring
      have hv_eq' : x - (u - v) / 2 = v := by rw [hx_uv]; ring
      set E_uv : ℝ := (m : ℝ) * (3 * Real.log (pAB q V W u v) + (1 / 4) * Real.log (pAA q V u) -
        (7 / 2) * u * Real.log V - 3 * v * Real.log W)
      have hmul_exp : ((slice j).card : ℝ) * (((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp E_uv) ≤
          ((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp ((m : ℝ) * G2PlusHe q V W x (u - v)) := by
        have hG2_eq : (h : ℝ) * binEntropy u + (h : ℝ) * binEntropy v + E_uv =
            (m : ℝ) * G2PlusHe q V W x (u - v) := by
          unfold G2PlusHe; dsimp only [E_uv]
          rw [hu_eq', hv_eq', hh_m]; ring
        calc ((slice j).card : ℝ) * (((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp E_uv)
            ≤ Real.exp ((h : ℝ) * binEntropy u + (h : ℝ) * binEntropy v) *
              (((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp E_uv) :=
              mul_le_mul_of_nonneg_right hch_exp (by positivity)
          _ = ((sA : ℝ) + 1) * ((sB : ℝ) + 1) *
              (Real.exp ((h : ℝ) * binEntropy u + (h : ℝ) * binEntropy v) * Real.exp E_uv) := by ring
          _ = ((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp ((m : ℝ) * G2PlusHe q V W x (u - v)) := by
              rw [← Real.exp_add, hG2_eq]
      refine le_trans hmul_exp ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hm_r.le)) (by positivity)
      have hu0 : 0 ≤ x + (u - v) / 2 := by rw [hu_eq']; exact div_nonneg (Nat.cast_nonneg _) hh_r.le
      have hu1 : x + (u - v) / 2 ≤ 1 := by rw [hu_eq']; exact (div_le_one hh_r).mpr (Nat.cast_le.mpr hj_le_h)
      have hv0 : 0 ≤ x - (u - v) / 2 := by rw [hv_eq']; exact div_nonneg (Nat.cast_nonneg _) hh_r.le
      have hv1 : x - (u - v) / 2 ≤ 1 := by rw [hv_eq']; exact (div_le_one hh_r).mpr (Nat.cast_le.mpr hkj_le_h)
      exact lemma12_amgm_strong_concave hq0 hq1 hx0 hx1 hV hW hcAA hu0_pos hu0_lt hv0_pos hv0_lt
        (u - v) hu0 hu1 hv0 hv1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]
      positivity
  calc ∑ j : Fin (m + 1), _
      ≤ ∑ _j : Fin (m + 1), (((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp ((m : ℝ) * pool2Term q V W lam0 x)) :=
        Finset.sum_le_sum fun j _ => hslice_bound j
    _ = ((m : ℝ) + 1) * ((sA : ℝ) + 1) * ((sB : ℝ) + 1) * Real.exp ((m : ℝ) * pool2Term q V W lam0 x) := by
        simp [Finset.sum_const, Nat.cast_add]; ring

/-! ### 8. Full Register Assembly & Master Per-Weight Expectation Bounds -/

/-- Universal polynomial prefactor for a `LayoutSpec` at scale `m`. -/
noncomputable def polyPref (spec : LayoutSpec) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ 2 * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) *
    (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod

theorem polyPref_pos (spec : LayoutSpec) (m : ℕ) : 0 < polyPref spec m := by
  unfold polyPref
  have hprod : 0 < (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod := by
    induction spec.unis with
    | nil => simp
    | cons kc tl ih => simp only [List.map_cons, List.prod_cons]; positivity
  positivity

/-- Helper: concatenate a list of finite independent slot-block distributions into one register
    distribution whose unique-hit expectation factors cleanly across the blocks. -/
private structure SlotBlock (m K_max : ℕ) where
  nSites : ℕ
  Ω : Type
  fintypeΩ : Fintype Ω
  prob : @FinProb Ω fintypeΩ
  assign : Ω → Fin nSites → List (Fin m)
  arity_le : ∀ ω i, (assign ω i).length ≤ K_max

attribute [instance] SlotBlock.fintypeΩ

private def SlotBlock.expHit {m K_max : ℕ} (B : SlotBlock m K_max) (q : ℝ) (y : Fin m → Bool) : ℝ :=
  B.prob.expect fun ω => q ^ countUniqueHits (B.assign ω) y

/-- Combine two independent `SlotBlock`s by concatenating their sites. -/
private def SlotBlock.append {m K_max : ℕ} (B₁ B₂ : SlotBlock m K_max) : SlotBlock m K_max where
  nSites := B₁.nSites + B₂.nSites
  Ω := B₁.Ω × B₂.Ω
  fintypeΩ := inferInstance
  prob := B₁.prob.prod B₂.prob
  assign p i :=
    match finSumFinEquiv.symm i with
    | Sum.inl i₁ => B₁.assign p.1 i₁
    | Sum.inr i₂ => B₂.assign p.2 i₂
  arity_le p i := by
    cases finSumFinEquiv.symm i with
    | inl i₁ => exact B₁.arity_le p.1 i₁
    | inr i₂ => exact B₂.arity_le p.2 i₂

private theorem SlotBlock.append_expHit {m K_max : ℕ} (B₁ B₂ : SlotBlock m K_max)
    (q : ℝ) (y : Fin m → Bool) :
    (B₁.append B₂).expHit q y = B₁.expHit q y * B₂.expHit q y := by
  unfold expHit append
  have hadd : ∀ p : B₁.Ω × B₂.Ω,
      q ^ countUniqueHits (fun i => match finSumFinEquiv.symm i with
        | Sum.inl i₁ => B₁.assign p.1 i₁ | Sum.inr i₂ => B₂.assign p.2 i₂) y =
      q ^ countUniqueHits (B₁.assign p.1) y * q ^ countUniqueHits (B₂.assign p.2) y := by
    intro p
    rw [← pow_add]
    congr 1
    unfold countUniqueHits
    have hbij : (Finset.univ.filter fun i : Fin (B₁.nSites + B₂.nSites) =>
          slotHits (match finSumFinEquiv.symm i with
            | Sum.inl i₁ => B₁.assign p.1 i₁ | Sum.inr i₂ => B₂.assign p.2 i₂) y = 1).card =
        (Finset.univ.filter fun s : Fin B₁.nSites ⊕ Fin B₂.nSites =>
          slotHits (match s with | Sum.inl i₁ => B₁.assign p.1 i₁ | Sum.inr i₂ => B₂.assign p.2 i₂) y = 1).card := by
      refine Finset.card_bij (fun i _ => finSumFinEquiv.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact finSumFinEquiv.symm.injective h
      · intro s hs; refine ⟨finSumFinEquiv s, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; simpa using hs
    rw [hbij]
    have hunion : (Finset.univ.filter fun s : Fin B₁.nSites ⊕ Fin B₂.nSites =>
          slotHits (match s with | Sum.inl i₁ => B₁.assign p.1 i₁ | Sum.inr i₂ => B₂.assign p.2 i₂) y = 1) =
        (Finset.univ.filter fun i₁ : Fin B₁.nSites => slotHits (B₁.assign p.1 i₁) y = 1).image Sum.inl ∪
        (Finset.univ.filter fun i₂ : Fin B₂.nSites => slotHits (B₂.assign p.2 i₂) y = 1).image Sum.inr := by
      ext s; rcases s with i₁ | i₂ <;> simp
    rw [hunion, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
    · rw [Finset.disjoint_left]; intro s h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hcontra⟩ := Finset.mem_image.mp h2
      cases hcontra
  simp_rw [hadd]
  exact B₁.prob.prod_expect_mul B₂.prob
    (fun ω => q ^ countUniqueHits (B₁.assign ω) y)
    (fun ω => q ^ countUniqueHits (B₂.assign ω) y)

/-- Dummy zero-arity slack block (every site gets `[]`, zero hits, expectation = `1`). -/
private def SlotBlock.slack (m K_max nSites : ℕ) : SlotBlock m K_max where
  nSites := nSites
  Ω := Unit
  fintypeΩ := inferInstance
  prob := FinProb.unit
  assign _ _ := []
  arity_le _ _ := Nat.zero_le _

private theorem SlotBlock.slack_expHit (m K_max nSites : ℕ) (q : ℝ) (y : Fin m → Bool) :
    (SlotBlock.slack m K_max nSites).expHit q y = 1 := by
  unfold expHit slack
  rw [FinProb.unit_expect]
  have h0 : countUniqueHits (fun _ : Fin nSites => ([] : List (Fin m))) y = 0 := by
    simp [countUniqueHits, slotHits]
  rw [h0, pow_zero]

/-- Reindex a `SlotBlock` along `h : B.nSites = M`. -/
private def SlotBlock.cast {m K_max M : ℕ} (B : SlotBlock m K_max) (h : B.nSites = M) :
    SlotBlock m K_max where
  nSites := M
  Ω := B.Ω
  fintypeΩ := B.fintypeΩ
  prob := B.prob
  assign ω i := B.assign ω (finCongr h.symm i)
  arity_le ω _ := B.arity_le ω _

private theorem SlotBlock.cast_expHit {m K_max M : ℕ} (B : SlotBlock m K_max) (h : B.nSites = M)
    (q : ℝ) (y : Fin m → Bool) :
    (B.cast h).expHit q y = B.expHit q y := by
  unfold expHit cast FinProb.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only
  congr 2
  unfold countUniqueHits
  refine Finset.card_bij (fun i _ => finCongr h.symm i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro i₁ _ i₂ _ heq; dsimp only at heq; exact (finCongr h.symm).injective heq
  · intro j hj; refine ⟨finCongr h j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj

/-- Any `SlotBlock` has `0 ≤ expHit q y ≤ 1` when `0 < q ≤ 1`. -/
private theorem SlotBlock.expHit_nonneg {m K_max : ℕ} (B : SlotBlock m K_max)
    {q : ℝ} (hq0 : 0 ≤ q) (y : Fin m → Bool) : 0 ≤ B.expHit q y :=
  B.prob.expect_nonneg fun _ => pow_nonneg hq0 _

private theorem SlotBlock.expHit_le_one {m K_max : ℕ} (B : SlotBlock m K_max)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Fin m → Bool) : B.expHit q y ≤ 1 := by
  simpa [FinProb.expect_const] using B.prob.expect_mono fun _ => pow_le_one₀ hq0 hq1

/-- Pool 4 block: `d` i.i.d. sites of arity `k`. -/
private noncomputable def SlotBlock.pool4 (m K_max k d : ℕ) (hm : 1 ≤ m) (_hk : 1 ≤ k) (hkK : k ≤ K_max) :
    SlotBlock m K_max where
  nSites := d
  Ω := Fin d → Fin k → Fin m
  fintypeΩ := inferInstance
  prob := @FinProb.pi (Fin d) _ _ (fun _ => Fin k → Fin m) _ (fun _ =>
    @FinProb.unif (Fin k → Fin m) _ ⟨fun _ => ⟨0, hm⟩⟩)
  assign ω i := (List.finRange k).map (ω i)
  arity_le ω i := by simp [hkK]

private theorem SlotBlock.pool4_expHit {m K_max k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkK : k ≤ K_max)
    (q : ℝ) (y : Fin m → Bool) :
    (SlotBlock.pool4 m K_max k d hm hk hkK).expHit q y =
      (1 - (1 - q) * (k : ℝ) * ((maskWeight y : ℝ) / (m : ℝ)) *
        (1 - (maskWeight y : ℝ) / (m : ℝ)) ^ (k - 1)) ^ d := by
  unfold expHit pool4
  have hprod : ∀ ω : Fin d → Fin k → Fin m,
      q ^ countUniqueHits (fun i : Fin d => (List.finRange k).map (ω i)) y =
      ∏ i : Fin d, if slotHits ((List.finRange k).map (ω i)) y = 1 then q else 1 := by
    intro ω
    unfold countUniqueHits
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hprod]
  rw [FinProb.pi_expect_prod (g := fun (_ : Fin d) (f : Fin k → Fin m) =>
    if slotHits ((List.finRange k).map f) y = 1 then q else 1)]
  have h1 := pool4_single_expect hm hk q y
  refine Eq.trans (Finset.prod_congr rfl fun _ _ => h1) ?_
  simp [Finset.prod_const]

/-- Pool 5 block: `d` i.i.d. harmonic tail sites (`M_N .. K_max`). -/
private noncomputable def SlotBlock.pool5 (m M_N K_max d : ℕ) (hm : 1 ≤ m) (hMN : 3 ≤ M_N)
    (hlt : M_N < K_max) : SlotBlock m K_max where
  nSites := d
  Ω := Fin d → Σ k : Fin (K_max - M_N + 1), Fin (M_N + k.val) → Fin m
  fintypeΩ := inferInstance
  prob := FinProb.pi fun _ => tailSiteProb m M_N K_max hm hMN hlt
  assign ω i := (List.finRange (M_N + (ω i).1.val)).map (ω i).2
  arity_le ω i := by simp; have := (ω i).1.isLt; omega

private theorem SlotBlock.pool5_expHit_le {m M_N K_max d : ℕ} (hm : 1 ≤ m) (hMN : 3 ≤ M_N)
    (hlt : M_N < K_max) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (y : Fin m → Bool) (hy_pos : 1 ≤ maskWeight y)
    (hKx : 1 ≤ (K_max : ℝ) * ((maskWeight y : ℝ) / (m : ℝ))) :
    (SlotBlock.pool5 m M_N K_max d hm hMN hlt).expHit q y ≤
      Real.exp ((d : ℝ) * -((1 - q) * ((M_N - 1 : ℕ) : ℝ) *
        (((maskWeight y : ℝ) / (m : ℝ)) * tailS M_N ((maskWeight y : ℝ) / (m : ℝ))))) := by
  unfold expHit pool5
  have hprod : ∀ ω : Fin d → Σ k : Fin (K_max - M_N + 1), Fin (M_N + k.val) → Fin m,
      q ^ countUniqueHits (fun i : Fin d => (List.finRange (M_N + (ω i).1.val)).map (ω i).2) y =
      ∏ i : Fin d, if slotHits ((List.finRange (M_N + (ω i).1.val)).map (ω i).2) y = 1 then q else 1 := by
    intro ω
    unfold countUniqueHits
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hprod]
  rw [FinProb.pi_expect_prod (g := fun (_ : Fin d) (p : Σ k : Fin (K_max - M_N + 1), Fin (M_N + k.val) → Fin m) =>
    if slotHits ((List.finRange (M_N + p.1.val)).map p.2) y = 1 then q else 1)]
  have h1 := pool5_single_expect_le hm hMN hlt hq0 hq1 y hy_pos hKx
  have hnn : 0 ≤ (tailSiteProb m M_N K_max hm hMN hlt).expect
      (fun p => if slotHits ((List.finRange (M_N + p.1.val)).map p.2) y = 1 then q else 1) :=
    (tailSiteProb m M_N K_max hm hMN hlt).expect_nonneg fun _ => by split_ifs <;> linarith
  let E : ℝ := -((1 - q) * ((M_N - 1 : ℕ) : ℝ) *
    (((maskWeight y : ℝ) / (m : ℝ)) * tailS M_N ((maskWeight y : ℝ) / (m : ℝ))))
  calc ∏ _i : Fin d, (tailSiteProb m M_N K_max hm hMN hlt).expect
          (fun p => if slotHits ((List.finRange (M_N + p.1.val)).map p.2) y = 1 then q else 1)
      ≤ ∏ _i : Fin d, Real.exp E := Finset.prod_le_prod (fun _ _ => hnn) (fun _ _ => h1)
    _ = (Real.exp E) ^ d := by simp [Finset.prod_const]
    _ = Real.exp ((d : ℝ) * E) := by rw [← Real.exp_nat_mul]

/-- Build a list of independent Pool 4 blocks from a rational list `L : List (ℕ × ℚ)` at scale `m = D * ℓ`. -/
private theorem build_pool4_list {m D K_max : ℕ} (hm : 1 ≤ m) (hD_div : ∃ ℓ : ℕ, m = D * ℓ)
    (L : List (ℕ × ℚ))
    (hL_valid : ∀ kd ∈ L, 1 ≤ kd.1 ∧ kd.1 ≤ K_max ∧ 0 < kd.2)
    (hL_int : ∀ kd ∈ L, (kd.2 * (D : ℚ)).den = 1) :
    ∃ B : SlotBlock m K_max,
      (B.nSites : ℚ) = (L.map Prod.snd).sum * (m : ℚ) ∧
      ∀ (q : ℝ), 0 < q → q < 1 → ∀ (y : Fin m → Bool),
        let x := (maskWeight y : ℝ) / (m : ℝ)
        B.expHit q y = Real.exp ((m : ℝ) * (L.map fun kd => pool4Term q kd.1 (kd.2 : ℝ) x).sum) := by
  obtain ⟨ℓ, rfl⟩ := hD_div
  induction L with
  | nil =>
    refine ⟨SlotBlock.slack (D * ℓ) K_max 0, by simp [SlotBlock.slack], fun q _ _ y => ?_⟩
    simp [SlotBlock.slack_expHit]
  | cons kd tl ih =>
    have hkd := hL_valid kd (by simp)
    have hkd_int := hL_int kd (by simp)
    obtain ⟨d, hd_eq⟩ := rat_mul_nat_exact hkd.2.2.le hkd_int ℓ
    obtain ⟨Btl, hBtl_n, hBtl_exp⟩ := ih (fun p hp => hL_valid p (List.mem_cons_of_mem _ hp))
      (fun p hp => hL_int p (List.mem_cons_of_mem _ hp))
    let Bhead := SlotBlock.pool4 (D * ℓ) K_max kd.1 d hm hkd.1 hkd.2.1
    refine ⟨Bhead.append Btl, ?_, ?_⟩
    · simp only [SlotBlock.append, Bhead, SlotBlock.pool4, List.map_cons, List.sum_cons,
        Nat.cast_add, add_mul, hd_eq, hBtl_n]
    · intro q hq0 hq1 y x
      rw [SlotBlock.append_expHit, hBtl_exp q hq0 hq1 y]
      have hhead := SlotBlock.pool4_expHit (d := d) hm hkd.1 hkd.2.1 q y
      have hm_pos : (0 : ℝ) < (D * ℓ : ℕ) := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hm_pos.le
      have hx1 : x ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (maskWeight_le y))
      have hbin : (kd.1 : ℝ) * x * (1 - x) ^ (kd.1 - 1) ≤ 1 := by
        have hb := add_pow x (1 - x) kd.1
        rw [add_sub_cancel, one_pow] at hb
        conv_rhs => rw [hb]
        have hmem : 1 ∈ Finset.range (kd.1 + 1) := Finset.mem_range.mpr (by omega)
        calc (kd.1 : ℝ) * x * (1 - x) ^ (kd.1 - 1)
            = x ^ 1 * (1 - x) ^ (kd.1 - 1) * (Nat.choose kd.1 1 : ℝ) := by
              rw [Nat.choose_one_right, pow_one]; ring
          _ ≤ ∑ j ∈ Finset.range (kd.1 + 1), x ^ j * (1 - x) ^ (kd.1 - j) * (Nat.choose kd.1 j : ℝ) :=
              Finset.single_le_sum (f := fun j => x ^ j * (1 - x) ^ (kd.1 - j) * (Nat.choose kd.1 j : ℝ))
                (fun j _ => by have h1x : 0 ≤ 1 - x := by linarith
                               positivity) hmem
      have harg_pos : 0 < 1 - (1 - q) * (kd.1 : ℝ) * x * (1 - x) ^ (kd.1 - 1) := by
        have : 0 ≤ (kd.1 : ℝ) * x * (1 - x) ^ (kd.1 - 1) := by
          have h1x : 0 ≤ 1 - x := by linarith
          positivity
        nlinarith
      have hd_r : (d : ℝ) = (kd.2 : ℝ) * ((D * ℓ : ℕ) : ℝ) := by exact_mod_cast hd_eq
      have hhead_exp : Bhead.expHit q y = Real.exp (((D * ℓ : ℕ) : ℝ) * pool4Term q kd.1 (kd.2 : ℝ) x) := by
        dsimp only [Bhead]
        rw [hhead, ← Real.rpow_natCast, Real.rpow_def_of_pos harg_pos, hd_r]
        unfold pool4Term; congr 1; ring
      rw [hhead_exp, ← Real.exp_add]
      simp only [List.map_cons, List.sum_cons, mul_add]; rfl

/-- Build a list of independent Pool 3 blocks from `unis : List (ℕ × ℕ)` at scale `m = D * ℓ`. -/
private theorem build_pool3_list {m D K_max : ℕ} (hm : 1 ≤ m) (hD_div : ∃ ℓ : ℕ, m = D * ℓ)
    (unis : List (ℕ × ℕ))
    (hu_valid : ∀ kc ∈ unis, 2 ≤ kc.1 ∧ 1 ≤ kc.2 ∧ kc.1 ≤ K_max)
    (hu_int : ∀ kc ∈ unis, ((kc.2 : ℚ) / (kc.1 : ℚ) * (D : ℚ)).den = 1) :
    ∃ B : SlotBlock m K_max,
      (B.nSites : ℚ) = (unis.map fun kc => (kc.2 : ℚ) / (kc.1 : ℚ)).sum * (m : ℚ) ∧
      ∀ (q : ℝ), 0 < q → q ≤ 1 → ∀ (Vs : List ℝ), Vs.length = unis.length → (∀ v ∈ Vs, 0 < v) →
        ∀ (y : Fin m → Bool),
          let x := (maskWeight y : ℝ) / (m : ℝ)
          B.expHit q y ≤
            (unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod *
            Real.exp ((m : ℝ) * ((unis.zip Vs).map fun p => pool3Term q p.1.1 p.1.2 p.2 x).sum) := by
  obtain ⟨ℓ, rfl⟩ := hD_div
  induction unis with
  | nil =>
    refine ⟨SlotBlock.slack (D * ℓ) K_max 0, by simp [SlotBlock.slack], fun q _ _ Vs _ _ y => ?_⟩
    simp [SlotBlock.slack_expHit]
  | cons kc tl ih =>
    have hkc := hu_valid kc (by simp)
    have hkc_int := hu_int kc (by simp)
    have hrat_nn : 0 ≤ (kc.2 : ℚ) / (kc.1 : ℚ) := by positivity
    obtain ⟨d, hd_eq⟩ := rat_mul_nat_exact hrat_nn hkc_int ℓ
    have hdk : d * kc.1 = kc.2 * (D * ℓ) := by
      have hk_ne : (kc.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq : ((d * kc.1 : ℕ) : ℚ) = ((kc.2 * (D * ℓ) : ℕ) : ℚ) := by
        push_cast at hd_eq ⊢; rw [hd_eq]; field_simp [hk_ne]
      exact_mod_cast hq
    let eSlot : Fin d × Fin kc.1 ≃ Fin (kc.2 * (D * ℓ)) := (rowMajorEquiv d kc.1).trans (finCongr hdk)
    let bitOf (idx : Fin (kc.2 * (D * ℓ))) : Fin (D * ℓ) := ⟨idx.val % (D * ℓ), Nat.mod_lt _ (by omega)⟩
    let Bhead : SlotBlock (D * ℓ) K_max :=
      { nSites := d
        Ω := Equiv.Perm (Fin (kc.2 * (D * ℓ)))
        fintypeΩ := inferInstance
        prob := FinProb.unif _
        assign π i := (List.finRange kc.1).map fun j => bitOf (π (eSlot (i, j)))
        arity_le π i := by simp [hkc.2.2] }
    obtain ⟨Btl, hBtl_n, hBtl_exp⟩ := ih (fun p hp => hu_valid p (List.mem_cons_of_mem _ hp))
      (fun p hp => hu_int p (List.mem_cons_of_mem _ hp))
    refine ⟨Bhead.append Btl, ?_, ?_⟩
    · simp only [SlotBlock.append, Bhead, List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
        hd_eq, hBtl_n]
    · intro q hq0 hq1 Vs hlen hVpos y x
      cases Vs with
      | nil => simp at hlen
      | cons V Vtl =>
        have hV : 0 < V := hVpos V (by simp)
        have hVtl_len : Vtl.length = tl.length := by simpa using hlen
        have hVtl_pos : ∀ v ∈ Vtl, 0 < v := fun v hv => hVpos v (List.mem_cons_of_mem _ hv)
        rw [SlotBlock.append_expHit]
        have h1 : Bhead.expHit q y ≤
            ((kc.2 : ℝ) * ((D * ℓ : ℕ) : ℝ) + 1) *
            Real.exp (((D * ℓ : ℕ) : ℝ) * pool3Term q kc.1 kc.2 V x) := by
          have hp3 := pool3_expect_le hm hkc.1 hkc.2.1 hdk hq0 hq1 hV y
          refine le_trans hp3 (le_of_eq ?_)
          have hd_r : (d : ℝ) = ((kc.2 : ℝ) / (kc.1 : ℝ)) * ((D * ℓ : ℕ) : ℝ) := by
            have := congrArg (Rat.cast (K := ℝ)) hd_eq; simpa using this
          have hm_ne : ((D * ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk_ne : (kc.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          unfold pool3Term
          congr 1
          · push_cast; ring
          · congr 1
            have hcw : ((kc.2 * maskWeight y : ℕ) : ℝ) =
                ((D * ℓ : ℕ) : ℝ) * (((kc.2 : ℝ) / (kc.1 : ℝ)) * ((kc.1 : ℝ) * x)) := by
              dsimp only [x]; field_simp [hm_ne, hk_ne]; push_cast; ring
            change (d : ℝ) * Real.log ((1 - x + V * x) ^ kc.1 -
                (kc.1 : ℝ) * (1 - q) * V * x * (1 - x) ^ (kc.1 - 1)) -
                ((kc.2 * maskWeight y : ℕ) : ℝ) * Real.log V = _
            rw [hd_r, hcw]; ring
        have h2 := hBtl_exp q hq0 hq1 Vtl hVtl_len hVtl_pos y
        have hnn1 : 0 ≤ Bhead.expHit q y := Bhead.expHit_nonneg hq0.le y
        have hnn2 : 0 ≤ Btl.expHit q y := Btl.expHit_nonneg hq0.le y
        have hmul := mul_le_mul h1 h2 hnn2 (by positivity)
        refine le_trans hmul (le_of_eq ?_)
        simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, List.sum_cons, mul_add,
          Real.exp_add]
        ring

/-- Pool 1 block (`r` sites without replacement out of `m`). -/
private noncomputable def SlotBlock.pool1 (m K_max r : ℕ) (hrm : r ≤ m) (hK : 1 ≤ K_max) :
    SlotBlock m K_max where
  nSites := r
  Ω := Equiv.Perm (Fin m)
  fintypeΩ := inferInstance
  prob := FinProb.unif _
  assign π i := [π (Fin.castLE hrm i)]
  arity_le _ _ := by simp [hK]

/-- Pool 2 block (`RS-pairs(1/2, 7, 6)` when `4 ∣ m` and `2 ≤ K_max`). -/
private noncomputable def SlotBlock.pool2RS (m K_max : ℕ) (hm4 : 4 ∣ m) (hm : 1 ≤ m) (hK : 2 ≤ K_max) :
    SlotBlock m K_max :=
  let h := m / 2
  let sA := 7 * h
  let sB := 6 * h
  let dAB := 3 * m
  let dAA := m / 4
  { nSites := dAB + dAA
    Ω := Equiv.Perm (Fin m) × Equiv.Perm (Fin sA) × Equiv.Perm (Fin sB)
    fintypeΩ := inferInstance
    prob := (FinProb.unif _).prod ((FinProb.unif _).prod (FinProb.unif _))
    assign ω i :=
      let bitA (idx : Fin sA) : Fin m := ω.1 ⟨idx.val % h, by have := Nat.mod_lt idx.val (show 0 < h by omega); omega⟩
      let bitB (idx : Fin sB) : Fin m := ω.1 ⟨h + idx.val % h, by have := Nat.mod_lt idx.val (show 0 < h by omega); omega⟩
      if hi : i.val < dAB then
        [bitA (ω.2.1 ⟨i.val, by omega⟩), bitB (ω.2.2 ⟨i.val, by omega⟩)]
      else
        let j := i.val - dAB
        [bitA (ω.2.1 ⟨dAB + 2 * j, by omega⟩), bitA (ω.2.1 ⟨dAB + 2 * j + 1, by omega⟩)]
    arity_le ω i := by dsimp only; split_ifs <;> simp [hK] }

/-- **Master Full-Register Existence & Expectation Theorem (at scale `m = D * ℓ`, `ℓ ≥ 1`):**
    Constructs ONE pair of independent register distributions `(B_stab, B_nor)` on `M = 4 * U`
    sites whose simultaneous expectation at EVERY mask `y` with `x = |y|/m ∈ [x_0, 1]` satisfies
    BOTH the tilted Region 2 bound (for ANY valid `tr : TrialParams`) AND the Region 3 bound! -/
theorem exists_register_blocks {spec : LayoutSpec} (hv : LayoutValid spec) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (a U : ℕ),
      (a : ℚ) = spec.x_0 * ((spec.D * ℓ : ℕ) : ℚ) ∧
      1 ≤ a ∧ a ≤ spec.D * ℓ ∧
      spec.D * ℓ - a = U + 1 ∧ 1 ≤ U ∧
      ∃ (B_stab B_nor : SlotBlock (spec.D * ℓ) spec.K_max),
        B_stab.nSites = 4 * U ∧ B_nor.nSites = 4 * U ∧
        (∀ (y : Fin (spec.D * ℓ) → Bool), a ≤ maskWeight y →
          let m := spec.D * ℓ
          let x := (maskWeight y : ℝ) / (m : ℝ)
          (∀ tr : TrialParams, TrialValid spec tr x →
            (Nat.choose m (maskWeight y) : ℝ) *
              (B_stab.expHit (qS spec) y * B_nor.expHit (qN spec) y) ≤
            polyPref spec m * Real.exp ((m : ℝ) * psiTilted spec tr x)) ∧
          (1 / 2 ≤ x →
            (Nat.choose m (maskWeight y) : ℝ) *
              (B_stab.expHit (qS spec) y * B_nor.expHit (qN spec) y) ≤
            polyPref spec m * Real.exp ((m : ℝ) * psiRegion3 spec x))) := by
  let m := spec.D * ℓ
  have hm : 1 ≤ m := Nat.mul_pos hv.hD_pos hℓ
  have hm_q_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  obtain ⟨a, ha_eq⟩ := rat_mul_nat_exact hv.hx0_pos.le hv.hint_x0 ℓ
  have ha_pos : 1 ≤ a := by
    have : (0 : ℚ) < (a : ℚ) := by rw [ha_eq]; exact mul_pos hv.hx0_pos hm_q_pos
    exact_mod_cast this
  -- Compute exact integer counts for all Stabilizer & Norrell pools
  obtain ⟨r1, hr1_eq⟩ := rat_mul_nat_exact hv.hrho1_pos.le hv.hint_rho1 ℓ
  have hr1_le_m : r1 ≤ m := by
    have : (r1 : ℚ) < (m : ℚ) := by rw [hr1_eq]; nlinarith [hv.hrho1_lt_one]
    exact_mod_cast this.le
  obtain ⟨B_unis, hBu_n, hBu_exp⟩ :=
    build_pool3_list (m := m) (D := spec.D) (K_max := spec.K_max) hm ⟨ℓ, rfl⟩
      spec.unis hv.hunis_valid hv.hint_unis
  obtain ⟨B_Si, hBSi_n, hBSi_exp⟩ :=
    build_pool4_list (m := m) (D := spec.D) (K_max := spec.K_max) hm ⟨ℓ, rfl⟩
      spec.Si hv.hSi_valid hv.hint_Si
  obtain ⟨B_Np, hBNp_n, hBNp_exp⟩ :=
    build_pool4_list (m := m) (D := spec.D) (K_max := spec.K_max) hm ⟨ℓ, rfl⟩
      spec.N_pools hv.hN_valid hv.hint_N
  obtain ⟨r_tN, hrtN_eq⟩ := rat_mul_nat_exact hv.hrho_tN_pos.le hv.hint_tN ℓ
  -- From hardened site-slack `(4*(1 - x_0) - tot) * D ≥ 4`, prove `a + 2 ≤ m` so `U = m - a - 1 ≥ 1`
  have htotS_pos : (0 : ℚ) < spec.totS := by
    unfold LayoutSpec.totS
    have h1 : 0 ≤ (if spec.use_rs then (13 : ℚ) / 4 else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ (spec.unis.map fun kc => (kc.2 : ℚ) / (kc.1 : ℚ)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨kc, _, rfl⟩ := List.mem_map.mp hx; positivity
    have h3 : 0 ≤ (spec.Si.map Prod.snd).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨kd, hkd, rfl⟩ := List.mem_map.mp hx; exact (hv.hSi_valid kd hkd).2.2.le
    linarith [hv.hrho1_pos]
  have h4ma : (4 : ℚ) * ((m : ℚ) - (a : ℚ)) - spec.totS * (m : ℚ) ≥ 4 := by
    have h1 : (4 * (1 - spec.x_0) - spec.totS) * (m : ℚ) =
        ((4 * (1 - spec.x_0) - spec.totS) * (spec.D : ℚ)) * (ℓ : ℚ) := by
      dsimp only [m]; push_cast; ring
    have h2 : (4 : ℚ) * ((m : ℚ) - (a : ℚ)) - spec.totS * (m : ℚ) =
        (4 * (1 - spec.x_0) - spec.totS) * (m : ℚ) := by rw [ha_eq]; ring
    have hℓ_q : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
    rw [h2, h1]
    nlinarith [hv.hslack_S]
  have h4ma_N : (4 : ℚ) * ((m : ℚ) - (a : ℚ)) - spec.totN * (m : ℚ) ≥ 4 := by
    have h1 : (4 * (1 - spec.x_0) - spec.totN) * (m : ℚ) =
        ((4 * (1 - spec.x_0) - spec.totN) * (spec.D : ℚ)) * (ℓ : ℚ) := by
      dsimp only [m]; push_cast; ring
    have h2 : (4 : ℚ) * ((m : ℚ) - (a : ℚ)) - spec.totN * (m : ℚ) =
        (4 * (1 - spec.x_0) - spec.totN) * (m : ℚ) := by rw [ha_eq]; ring
    have hℓ_q : (1 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ
    rw [h2, h1]
    nlinarith [hv.hslack_N]
  have ham_strict : a + 2 ≤ m := by
    have : (4 : ℚ) < (4 : ℚ) * ((m : ℚ) - (a : ℚ)) := by
      have : 0 < spec.totS * (m : ℚ) := mul_pos htotS_pos hm_q_pos
      linarith
    have hlt1 : (1 : ℚ) < (m : ℚ) - (a : ℚ) := by linarith
    have hlt2 : (a : ℤ) + 1 < (m : ℤ) := by exact_mod_cast (by linarith : (a : ℚ) + 1 < (m : ℚ))
    omega
  let U := m - a - 1
  have hU : 1 ≤ U := by omega
  have hdeg : m - a = U + 1 := by omega
  have h4U_q : ((4 * U : ℕ) : ℚ) = 4 * ((m : ℚ) - (a : ℚ)) - 4 := by
    have : 4 * U + 4 = 4 * (m - a) := by omega
    have h1 : ((4 * U : ℕ) : ℚ) + 4 = 4 * ((m - a : ℕ) : ℚ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : a ≤ m)] at h1; linarith
  -- Build Pool 1 block
  let B_p1 : SlotBlock m spec.K_max :=
    SlotBlock.pool1 m spec.K_max r1 hr1_le_m (by have := hv.hMN_ge; have := hv.hMN_lt_Kmax; omega)
  -- Build Pool 2 block (either `RS-pairs(1/2, 7, 6)` if `use_rs`, or empty `slack 0`)
  let B_p2 : SlotBlock m spec.K_max :=
    if hrs : spec.use_rs = true then
      SlotBlock.pool2RS m spec.K_max (dvd_mul_of_dvd_left (hv.hint_rs hrs) ℓ) hm
        (by have := hv.hMN_ge; have := hv.hMN_lt_Kmax; omega)
    else SlotBlock.slack m spec.K_max 0
  have hBp2_n : (B_p2.nSites : ℚ) = (if spec.use_rs then (13 : ℚ) / 4 else 0) * (m : ℚ) := by
    by_cases hrs : spec.use_rs = true
    · simp only [B_p2, dif_pos hrs, if_pos hrs, SlotBlock.pool2RS]
      have hm4 : 4 ∣ m := dvd_mul_of_dvd_left (hv.hint_rs hrs) ℓ
      have h4 : 4 * (m / 4) = m := Nat.mul_div_cancel' hm4
      have h4q : (4 : ℚ) * ((m / 4 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast h4
      push_cast; linarith
    · simp [B_p2, hrs, SlotBlock.slack]
  let B_stab_core := ((B_p1.append B_p2).append B_unis).append B_Si
  have hS_core_n : (B_stab_core.nSites : ℚ) = spec.totS * (m : ℚ) := by
    simp only [B_stab_core, SlotBlock.append, B_p1, SlotBlock.pool1, Nat.cast_add, hr1_eq, hBp2_n, hBu_n, hBSi_n,
      LayoutSpec.totS]
    ring
  have hS_le : B_stab_core.nSites ≤ 4 * U := by
    have : (B_stab_core.nSites : ℚ) ≤ ((4 * U : ℕ) : ℚ) := by rw [hS_core_n, h4U_q]; linarith
    exact_mod_cast this
  let B_stab := (B_stab_core.append (SlotBlock.slack m spec.K_max (4 * U - B_stab_core.nSites))).cast
    (Nat.add_sub_of_le hS_le)
  -- Build Norrell register: `B_Np` + `Pool 5` + slack
  let B_p5 := SlotBlock.pool5 m spec.M_N spec.K_max r_tN hm hv.hMN_ge hv.hMN_lt_Kmax
  let B_nor_core := B_Np.append B_p5
  have hN_core_n : (B_nor_core.nSites : ℚ) = spec.totN * (m : ℚ) := by
    simp only [B_nor_core, SlotBlock.append, B_p5, SlotBlock.pool5, Nat.cast_add, hBNp_n, hrtN_eq,
      LayoutSpec.totN]
    ring
  have hN_le : B_nor_core.nSites ≤ 4 * U := by
    have : (B_nor_core.nSites : ℚ) ≤ ((4 * U : ℕ) : ℚ) := by rw [hN_core_n, h4U_q]; linarith
    exact_mod_cast this
  let B_nor := (B_nor_core.append (SlotBlock.slack m spec.K_max (4 * U - B_nor_core.nSites))).cast
    (Nat.add_sub_of_le hN_le)
  refine ⟨a, U, ha_eq, ha_pos, by omega, hdeg, hU, B_stab, B_nor, rfl, rfl, ?_⟩
  intro y hy_ge
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hqS0 : 0 < qS spec := qS_pos spec
  have hqS1 : qS spec < 1 := qS_lt_one hv
  have hqN0 : 0 < qN spec := qN_pos spec
  have hqN1 : qN spec < 1 := qN_lt_one hv
  have hStab_fac : B_stab.expHit (qS spec) y =
      B_p1.expHit (qS spec) y * B_p2.expHit (qS spec) y *
      B_unis.expHit (qS spec) y * B_Si.expHit (qS spec) y := by
    simp only [B_stab, B_stab_core, SlotBlock.cast_expHit, SlotBlock.append_expHit,
      SlotBlock.slack_expHit, mul_one]
  have hNor_fac : B_nor.expHit (qN spec) y =
      B_Np.expHit (qN spec) y * B_p5.expHit (qN spec) y := by
    simp only [B_nor, B_nor_core, SlotBlock.cast_expHit, SlotBlock.append_expHit,
      SlotBlock.slack_expHit, mul_one]
  set x := (maskWeight y : ℝ) / (m : ℝ)
  have hx_ge_x0 : (spec.x_0 : ℝ) ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hm_r]
    have ha_r : (a : ℝ) = (spec.x_0 : ℝ) * (m : ℝ) := by exact_mod_cast ha_eq
    rw [← ha_r]; exact_mod_cast hy_ge
  have hKx : 1 ≤ (spec.K_max : ℝ) * x := by
    have hK0 : (1 : ℝ) ≤ (spec.K_max : ℝ) * (spec.x_0 : ℝ) := by exact_mod_cast hv.hKmax_mono
    exact le_trans hK0 (mul_le_mul_of_nonneg_left hx_ge_x0 (Nat.cast_nonneg _))
  have hr1_r : (r1 : ℝ) = (spec.rho1 : ℝ) * (m : ℝ) := by exact_mod_cast hr1_eq
  have hm_r1_r : ((m - r1 : ℕ) : ℝ) = (1 - (spec.rho1 : ℝ)) * (m : ℝ) := by
    rw [Nat.cast_sub hr1_le_m, hr1_r]; ring
  have hrtN_r : (r_tN : ℝ) = (spec.rho_tN : ℝ) * (m : ℝ) := by exact_mod_cast hrtN_eq
  have hch_nn : (0 : ℝ) ≤ (Nat.choose m (maskWeight y) : ℝ) := Nat.cast_nonneg _
  constructor
  · -- Part 1: Region 2 tilted bound
    intro tr htr
    obtain ⟨hx0, hx1, hV1, hVlen, hVpos, hrs_cond⟩ := htr
    have hp1 : B_p1.expHit (qS spec) y ≤
        ((m : ℝ) + 1) * Real.exp ((m : ℝ) * pool1Term (qS spec) (spec.rho1 : ℝ) tr.V1 x) := by
      have h := pool1_expect_le hm hr1_le_m hqS0 hqS1.le hV1 y
      refine le_trans h (le_of_eq ?_)
      congr 1; congr 1
      have hmw : (maskWeight y : ℝ) = (m : ℝ) * x := by dsimp only [x]; field_simp [hm_r.ne']
      change (r1 : ℝ) * Real.log (1 - x + qS spec * tr.V1 * x) +
          ((m - r1 : ℕ) : ℝ) * Real.log (1 - x + tr.V1 * x) - (maskWeight y : ℝ) * Real.log tr.V1 =
          (m : ℝ) * pool1Term (qS spec) (spec.rho1 : ℝ) tr.V1 x
      unfold pool1Term; rw [hr1_r, hm_r1_r, hmw]; ring
    have hp3 := hBu_exp (qS spec) hqS0 hqS1.le tr.V_unis hVlen hVpos y
    have hp4S := hBSi_exp (qS spec) hqS0 hqS1 y
    have hp4N := hBNp_exp (qN spec) hqN0 hqN1 y
    have hp5 : B_p5.expHit (qN spec) y ≤
        Real.exp ((m : ℝ) * pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x) := by
      have h := SlotBlock.pool5_expHit_le (d := r_tN) hm hv.hMN_ge hv.hMN_lt_Kmax hqN0 hqN1 y
        (le_trans ha_pos hy_ge) hKx
      refine le_trans h (le_of_eq ?_)
      congr 1; unfold pool5Term; rw [hrtN_r]; ring
    have hch_p2 : (Nat.choose m (maskWeight y) : ℝ) * B_p2.expHit (qS spec) y ≤
        ((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) *
        Real.exp ((m : ℝ) * ((if spec.use_rs then 0 else binEntropy x) +
          (if spec.use_rs then pool2Term (qS spec) tr.V2 tr.W2 tr.lam0 x else 0))) := by
      by_cases hrs : spec.use_rs = true
      · rw [if_pos hrs, if_pos hrs, zero_add]
        obtain ⟨hV2, hW2, hcAA, hu0p, hu0l, hv0p, hv0l⟩ := hrs_cond hrs
        have hm4 : 4 ∣ m := dvd_mul_of_dvd_left (hv.hint_rs hrs) ℓ
        have hym : maskWeight y < m := by
          have : (maskWeight y : ℝ) < (m : ℝ) := (div_lt_one hm_r).mp hx1
          exact_mod_cast this
        have hp2 := pool2_rs_expect_le hm4 hm hqS0 hqS1 hV2 hW2 hcAA y
          (le_trans ha_pos hy_ge) hym hu0p hu0l hv0p hv0l
        have hB2_def : B_p2 = SlotBlock.pool2RS m spec.K_max hm4 hm
            (by have := hv.hMN_ge; have := hv.hMN_lt_Kmax; omega) := by
          dsimp only [B_p2]; rw [dif_pos hrs]
        rw [hB2_def]
        unfold SlotBlock.pool2RS SlotBlock.expHit
        refine le_trans hp2 ?_
        have h7 : ((7 * (m / 2) : ℕ) : ℝ) + 1 ≤ 7 * (m : ℝ) + 1 := by
          have : 7 * (m / 2) ≤ 7 * m := Nat.mul_le_mul_left 7 (Nat.div_le_self m 2)
          have : ((7 * (m / 2) : ℕ) : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast this
          linarith
        have h6 : ((6 * (m / 2) : ℕ) : ℝ) + 1 ≤ 6 * (m : ℝ) + 1 := by
          have : 6 * (m / 2) ≤ 6 * m := Nat.mul_le_mul_left 6 (Nat.div_le_self m 2)
          have : ((6 * (m / 2) : ℕ) : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast this
          linarith
        have hm_p : 0 ≤ (m : ℝ) + 1 := by positivity
        have h7_nn : 0 ≤ ((7 * (m / 2) : ℕ) : ℝ) + 1 := by positivity
        have h6_nn : 0 ≤ ((6 * (m / 2) : ℕ) : ℝ) + 1 := by positivity
        have hpre : ((m : ℝ) + 1) * (((7 * (m / 2) : ℕ) : ℝ) + 1) * (((6 * (m / 2) : ℕ) : ℝ) + 1) ≤
            ((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) := by
          have h1 := mul_le_mul_of_nonneg_left h7 hm_p
          exact mul_le_mul h1 h6 h6_nn (by positivity)
        exact mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      · rw [if_neg hrs, if_neg hrs, add_zero]
        have hB2 : B_p2.expHit (qS spec) y = 1 := by
          simp only [B_p2, dif_neg hrs, SlotBlock.slack_expHit]
        rw [hB2, mul_one]
        have hch := choose_le_exp_binEntropy hm (maskWeight_le y)
        have hge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) := by
          have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
          have h2 : (1 : ℝ) ≤ 7 * (m : ℝ) + 1 := by linarith
          have h3 : (1 : ℝ) ≤ 6 * (m : ℝ) + 1 := by linarith
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
        calc (Nat.choose m (maskWeight y) : ℝ)
            ≤ Real.exp ((m : ℝ) * binEntropy x) := hch
          _ = 1 * Real.exp ((m : ℝ) * binEntropy x) := (one_mul _).symm
          _ ≤ ((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) *
              Real.exp ((m : ℝ) * binEntropy x) := mul_le_mul_of_nonneg_right hge1 (Real.exp_pos _).le
    rw [hStab_fac, hNor_fac, hp4S, hp4N]
    have hnn_p1 := B_p1.expHit_nonneg hqS0.le y
    have hnn_p2 := B_p2.expHit_nonneg hqS0.le y
    have hnn_u := B_unis.expHit_nonneg hqS0.le y
    have hnn_p5 := B_p5.expHit_nonneg hqN0.le y
    have hrearr :
        (Nat.choose m (maskWeight y) : ℝ) *
          (B_p1.expHit (qS spec) y * B_p2.expHit (qS spec) y * B_unis.expHit (qS spec) y *
            Real.exp ((m : ℝ) * (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum) *
          (Real.exp ((m : ℝ) * (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum) *
            B_p5.expHit (qN spec) y)) =
        ((Nat.choose m (maskWeight y) : ℝ) * B_p2.expHit (qS spec) y) *
          B_p1.expHit (qS spec) y * B_unis.expHit (qS spec) y * B_p5.expHit (qN spec) y *
          Real.exp ((m : ℝ) * (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum) *
          Real.exp ((m : ℝ) * (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum) := by
      ring
    rw [hrearr]
    have hnn_uprod : 0 ≤ (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod :=
      List.prod_nonneg fun z hz => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz; positivity
    have h12 := mul_le_mul hch_p2 hp1 hnn_p1 (by positivity)
    have h123 := mul_le_mul h12 hp3 hnn_u (by positivity)
    have h1235 := mul_le_mul h123 hp5 hnn_p5 (by positivity)
    have hfull := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1235
        (Real.exp_pos ((m : ℝ) * (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum)).le)
      (Real.exp_pos ((m : ℝ) * (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum)).le
    refine le_trans hfull (le_of_eq ?_)
    unfold polyPref psiTilted
    set e2 := Real.exp ((m : ℝ) * ((if spec.use_rs then 0 else binEntropy x) +
      (if spec.use_rs then pool2Term (qS spec) tr.V2 tr.W2 tr.lam0 x else 0)))
    set e1 := Real.exp ((m : ℝ) * pool1Term (qS spec) (spec.rho1 : ℝ) tr.V1 x)
    set e3 := Real.exp ((m : ℝ) * ((spec.unis.zip tr.V_unis).map fun p => pool3Term (qS spec) p.1.1 p.1.2 p.2 x).sum)
    set e5 := Real.exp ((m : ℝ) * pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x)
    set e4S := Real.exp ((m : ℝ) * (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum)
    set e4N := Real.exp ((m : ℝ) * (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum)
    have hexp_all : e2 * e1 * e3 * e5 * e4S * e4N =
        Real.exp ((m : ℝ) * ((if spec.use_rs then 0 else binEntropy x) +
          pool1Term (qS spec) (spec.rho1 : ℝ) tr.V1 x +
          (if spec.use_rs then pool2Term (qS spec) tr.V2 tr.W2 tr.lam0 x else 0) +
          ((spec.unis.zip tr.V_unis).map fun p => pool3Term (qS spec) p.1.1 p.1.2 p.2 x).sum +
          (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum +
          (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum +
          pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x)) := by
      dsimp only [e2, e1, e3, e5, e4S, e4N]
      simp_rw [← Real.exp_add]; congr 1; ring
    change (((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) * e2) *
          (((m : ℝ) + 1) * e1) *
          ((spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod * e3) *
          e5 * e4S * e4N =
        ((m : ℝ) + 1) ^ 2 * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) *
          (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod *
          Real.exp ((m : ℝ) * ((if spec.use_rs then 0 else binEntropy x) +
            pool1Term (qS spec) (spec.rho1 : ℝ) tr.V1 x +
            (if spec.use_rs then pool2Term (qS spec) tr.V2 tr.W2 tr.lam0 x else 0) +
            ((spec.unis.zip tr.V_unis).map fun p => pool3Term (qS spec) p.1.1 p.1.2 p.2 x).sum +
            (spec.Si.map fun kd => pool4Term (qS spec) kd.1 (kd.2 : ℝ) x).sum +
            (spec.N_pools.map fun kd => pool4Term (qN spec) kd.1 (kd.2 : ℝ) x).sum +
            pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x))
    rw [← hexp_all]; ring
  · -- Part 2: Region 3 bound (drop all pools except Pool 1 at `V1 = 1`!)
    intro _hx_half
    rw [hStab_fac, hNor_fac]
    have hp1 : B_p1.expHit (qS spec) y ≤
        ((m : ℝ) + 1) * Real.exp ((m : ℝ) * ((spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x))) := by
      have h := pool1_expect_le hm hr1_le_m hqS0 hqS1.le one_pos y
      refine le_trans h (le_of_eq ?_)
      congr 1; congr 1
      rw [Real.log_one, mul_zero, sub_zero, show 1 - x + 1 * x = 1 by ring, Real.log_one,
        mul_zero, add_zero, hr1_r, show 1 - x + qS spec * 1 * x = 1 - (1 - qS spec) * x by ring]
      ring
    have hle1_p2 := B_p2.expHit_le_one hqS0.le hqS1.le y
    have hle1_u := B_unis.expHit_le_one hqS0.le hqS1.le y
    have hle1_Si := B_Si.expHit_le_one hqS0.le hqS1.le y
    have hle1_Np := B_Np.expHit_le_one hqN0.le hqN1.le y
    have hle1_p5 := B_p5.expHit_le_one hqN0.le hqN1.le y
    have hnn_p1 := B_p1.expHit_nonneg hqS0.le y
    have hnn_p2 := B_p2.expHit_nonneg hqS0.le y
    have hnn_u := B_unis.expHit_nonneg hqS0.le y
    have hnn_Si := B_Si.expHit_nonneg hqS0.le y
    have hnn_Np := B_Np.expHit_nonneg hqN0.le y
    have hnn_p5 := B_p5.expHit_nonneg hqN0.le y
    have hprod_le : B_p1.expHit (qS spec) y * B_p2.expHit (qS spec) y *
        B_unis.expHit (qS spec) y * B_Si.expHit (qS spec) y *
        (B_Np.expHit (qN spec) y * B_p5.expHit (qN spec) y) ≤ B_p1.expHit (qS spec) y := by
      have hrest : B_p2.expHit (qS spec) y * B_unis.expHit (qS spec) y *
          B_Si.expHit (qS spec) y * (B_Np.expHit (qN spec) y * B_p5.expHit (qN spec) y) ≤ 1 := by
        have a1 : B_p2.expHit (qS spec) y * B_unis.expHit (qS spec) y ≤ 1 :=
          mul_le_one₀ hle1_p2 hnn_u hle1_u
        have a2 : B_p2.expHit (qS spec) y * B_unis.expHit (qS spec) y * B_Si.expHit (qS spec) y ≤ 1 :=
          mul_le_one₀ a1 hnn_Si hle1_Si
        have a3 : B_Np.expHit (qN spec) y * B_p5.expHit (qN spec) y ≤ 1 :=
          mul_le_one₀ hle1_Np hnn_p5 hle1_p5
        exact mul_le_one₀ a2 (mul_nonneg hnn_Np hnn_p5) a3
      calc B_p1.expHit (qS spec) y * B_p2.expHit (qS spec) y * B_unis.expHit (qS spec) y *
            B_Si.expHit (qS spec) y * (B_Np.expHit (qN spec) y * B_p5.expHit (qN spec) y)
          = B_p1.expHit (qS spec) y * (B_p2.expHit (qS spec) y * B_unis.expHit (qS spec) y *
              B_Si.expHit (qS spec) y * (B_Np.expHit (qN spec) y * B_p5.expHit (qN spec) y)) := by ring
        _ ≤ B_p1.expHit (qS spec) y * 1 := mul_le_mul_of_nonneg_left hrest hnn_p1
        _ = B_p1.expHit (qS spec) y := mul_one _
    have hch := choose_le_exp_binEntropy hm (maskWeight_le y)
    have hpref_ge : (m : ℝ) + 1 ≤ polyPref spec m := by
      unfold polyPref
      have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ 7 * (m : ℝ) + 1 := by linarith
      have h3 : (1 : ℝ) ≤ 6 * (m : ℝ) + 1 := by linarith
      have hprod_ge : (1 : ℝ) ≤ (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod := by
        induction spec.unis with
        | nil => simp
        | cons kc tl ih =>
          simp only [List.map_cons, List.prod_cons]
          have hhd : (1 : ℝ) ≤ (kc.2 : ℝ) * (m : ℝ) + 1 := by
            have : 0 ≤ (kc.2 : ℝ) * (m : ℝ) := by positivity
            linarith
          exact one_le_mul_of_one_le_of_one_le hhd ih
      have hm1_nn : 0 ≤ (m : ℝ) + 1 := by positivity
      calc (m : ℝ) + 1 = ((m : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) *
            (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod) := by
            refine mul_le_mul_of_nonneg_left ?_ hm1_nn
            have a1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * (7 * (m : ℝ) + 1) :=
              one_le_mul_of_one_le_of_one_le h1 h2
            have a2 : (1 : ℝ) ≤ ((m : ℝ) + 1) * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) :=
              one_le_mul_of_one_le_of_one_le a1 h3
            exact one_le_mul_of_one_le_of_one_le a2 hprod_ge
        _ = _ := by ring
    calc (Nat.choose m (maskWeight y) : ℝ) * _
        ≤ (Nat.choose m (maskWeight y) : ℝ) * B_p1.expHit (qS spec) y :=
          mul_le_mul_of_nonneg_left hprod_le hch_nn
      _ ≤ Real.exp ((m : ℝ) * binEntropy x) *
            (((m : ℝ) + 1) * Real.exp ((m : ℝ) * ((spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x)))) :=
          mul_le_mul hch hp1 hnn_p1 (Real.exp_pos _).le
      _ = ((m : ℝ) + 1) * Real.exp ((m : ℝ) * psiRegion3 spec x) := by
          unfold psiRegion3; rw [mul_add, Real.exp_add]; ring
      _ ≤ polyPref spec m * Real.exp ((m : ℝ) * psiRegion3 spec x) :=
          mul_le_mul_of_nonneg_right hpref_ge (Real.exp_pos _).le

/-! ### 9. Theorem 5.2: Strict `< b` Exponential & `limsup` Closure (Zero Circularity) -/

/-- Elementary polynomial-vs-exponential absorption: for any `c > 0`, `C ≥ 0`, and degree `d : ℕ`,
    there exists `L₀ ≥ 1` such that `C * (x + 1)^d ≤ exp (c * x)` for all `x ≥ L₀`. -/
private theorem poly_le_exp_eventually {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (d : ℕ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ m : ℕ, L₀ ≤ m → C * ((m : ℝ) + 1) ^ d ≤ Real.exp (c * (m : ℝ)) := by
  have hpow : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y ^ n / (Nat.factorial n : ℝ) ≤ Real.exp y := by
    intro n y hy
    simpa using Real.sum_le_exp_of_nonneg hy (n + 1) |>.trans'
      (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hy j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  let M : ℝ := C * (2 : ℝ) ^ d * (Nat.factorial (d + 1) : ℝ) / c ^ (d + 1)
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (max M 1)
  refine ⟨L₀, by
    have : (1 : ℝ) < (L₀ : ℝ) := lt_of_le_of_lt (le_max_right M 1) hL₀
    exact_mod_cast this.le, fun m hm => ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : (1 : ℝ) < (L₀ : ℝ) := lt_of_le_of_lt (le_max_right M 1) hL₀
    have : (L₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hm_gtM : M < (m : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M 1) hL₀) (Nat.cast_le.mpr hm)
  have h2m : ((m : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (m : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) d
  have hfac_pos : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc_pow : 0 < c ^ (d + 1) := pow_pos hc (d + 1)
  have hstep : C * ((m : ℝ) + 1) ^ d ≤ (c * (m : ℝ)) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by
    calc C * ((m : ℝ) + 1) ^ d
        ≤ C * ((2 : ℝ) ^ d * (m : ℝ) ^ d) := mul_le_mul_of_nonneg_left h2m hC
      _ = (M * c ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) * (m : ℝ) ^ d := by
          dsimp only [M]; field_simp [hc_pow.ne', hfac_pos.ne']
      _ ≤ ((m : ℝ) * c ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) * (m : ℝ) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) d)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_gtM.le hc_pow.le) hfac_pos.le
      _ = (c * (m : ℝ)) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by
          rw [mul_pow, pow_succ (m : ℝ) d]; ring
  exact le_trans hstep (hpow (d + 1) (c * (m : ℝ)) (by positivity))

/-- Upper bound `polyPref spec m ≤ C_p * (m + 1)^(4 + spec.unis.length)` for all `m`. -/
private theorem polyPref_le_pow (spec : LayoutSpec) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ m : ℕ, polyPref spec m ≤ C_p * ((m : ℝ) + 1) ^ (4 + spec.unis.length) := by
  let C_u : ℝ := (spec.unis.map fun kc => (kc.2 : ℝ) + 1).prod
  have hCu_pos : 0 < C_u := by
    dsimp only [C_u]
    induction spec.unis with
    | nil => simp
    | cons kc tl ih => simp only [List.map_cons, List.prod_cons]; positivity
  refine ⟨42 * C_u, by positivity, fun m => ?_⟩
  unfold polyPref
  have h7 : 7 * (m : ℝ) + 1 ≤ 7 * ((m : ℝ) + 1) := by linarith
  have h6 : 6 * (m : ℝ) + 1 ≤ 6 * ((m : ℝ) + 1) := by linarith
  have hprod : (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod ≤
      C_u * ((m : ℝ) + 1) ^ spec.unis.length := by
    dsimp only [C_u]
    induction spec.unis with
    | nil => simp
    | cons kc tl ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      have hhd : (kc.2 : ℝ) * (m : ℝ) + 1 ≤ ((kc.2 : ℝ) + 1) * ((m : ℝ) + 1) := by
        have : 0 ≤ (kc.2 : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hnn_tl : 0 ≤ (tl.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod :=
        List.prod_nonneg fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; positivity
      calc ((kc.2 : ℝ) * (m : ℝ) + 1) * (tl.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod
          ≤ (((kc.2 : ℝ) + 1) * ((m : ℝ) + 1)) * ((tl.map fun kc => (kc.2 : ℝ) + 1).prod * ((m : ℝ) + 1) ^ tl.length) :=
            mul_le_mul hhd ih hnn_tl (by positivity)
        _ = ((kc.2 : ℝ) + 1) * (tl.map fun kc => (kc.2 : ℝ) + 1).prod * (((m : ℝ) + 1) ^ tl.length * ((m : ℝ) + 1)) := by ring
  have hnn1 : 0 ≤ ((m : ℝ) + 1) ^ 2 := sq_nonneg _
  have hnn7 : 0 ≤ 7 * (m : ℝ) + 1 := by positivity
  have hnn6 : 0 ≤ 6 * (m : ℝ) + 1 := by positivity
  have hnnP : 0 ≤ (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod :=
    List.prod_nonneg fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; positivity
  have h1 : ((m : ℝ) + 1) ^ 2 * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) ≤
      42 * ((m : ℝ) + 1) ^ 4 := by
    calc ((m : ℝ) + 1) ^ 2 * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1)
        ≤ ((m : ℝ) + 1) ^ 2 * (7 * ((m : ℝ) + 1)) * (6 * ((m : ℝ) + 1)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h7 hnn1) h6 hnn6 (by positivity)
      _ = 42 * ((m : ℝ) + 1) ^ 4 := by ring
  calc ((m : ℝ) + 1) ^ 2 * (7 * (m : ℝ) + 1) * (6 * (m : ℝ) + 1) *
        (spec.unis.map fun kc => (kc.2 : ℝ) * (m : ℝ) + 1).prod
      ≤ (42 * ((m : ℝ) + 1) ^ 4) * (C_u * ((m : ℝ) + 1) ^ spec.unis.length) :=
        mul_le_mul h1 hprod hnnP (by positivity)
    _ = 42 * C_u * ((m : ℝ) + 1) ^ (4 + spec.unis.length) := by rw [pow_add]; ring

/-- **Master Theorem 5.2 (Strict `< b` Exponential Closure — Zero Circularity):**
    Given a valid `LayoutSpec`, a Norrell bound `d4Rank (norStdVec n) ≤ C_N · 3^{p_N n}`,
    and a uniform strictly negative bound `≤ -δ₀ < 0` across all `x ∈ [x_0, 1]` (via either
    Region 2 `psiTilted` or Region 3 `psiRegion3`), there exists `b' < spec.b` and `C > 0`
    such that `symVPlusRank n ≤ C · 3^{b' n}` for ALL `n : ℕ`. -/
theorem vplus_strict_exp_bound_of_cert {spec : LayoutSpec} (hv : LayoutValid spec)
    {C_N : ℝ} (hCN : 0 < C_N)
    (hNor : ∀ n : ℕ, (d4Rank (norStdVec n) : ℝ) ≤ C_N * (3 : ℝ) ^ ((spec.p_N : ℝ) * (n : ℝ)))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hneg : ∀ x ∈ Set.Icc (spec.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec tr x ∧ psiTilted spec tr x ≤ -δ₀) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec x ≤ -δ₀)) :
    ∃ b' : ℝ, b' < (spec.b : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let S_exp : Set ℝ := { γ : ℝ | ∃ C > 0, ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (γ * (n : ℝ)) }
  have hS_ne : S_exp.Nonempty := by
    refine ⟨Real.log 2 / Real.log 3, 1, one_pos, fun n => ?_⟩
    rw [one_mul]
    have h2 : (symVPlusRank n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast symVPlusRank_le_two_pow n
    refine le_trans h2 (le_of_eq ?_)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos h3pos]
    congr 1; field_simp [hlog3.ne']
  have hS_bdd : BddBelow S_exp := by
    refine ⟨0, fun γ hγ => ?_⟩
    obtain ⟨C, hC, hbd⟩ := hγ
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log C / ((-γ) * Real.log 3))
    have hpos_r : (1 : ℝ) ≤ (symVPlusRank n : ℝ) := by exact_mod_cast symVPlusRank_pos n
    have hle := hbd n
    have hlt1 : C * (3 : ℝ) ^ (γ * (n : ℝ)) < 1 := by
      have hden : 0 < (-γ) * Real.log 3 := mul_pos (by linarith) hlog3
      have h1 : Real.log C < (n : ℝ) * ((-γ) * Real.log 3) := (div_lt_iff₀ hden).mp hn
      have h2 : Real.log C + γ * (n : ℝ) * Real.log 3 < 0 := by linarith
      calc C * (3 : ℝ) ^ (γ * (n : ℝ))
          = Real.exp (Real.log C) * Real.exp (Real.log 3 * (γ * (n : ℝ))) := by
            rw [Real.exp_log hC, Real.rpow_def_of_pos h3pos]
        _ = Real.exp (Real.log C + γ * (n : ℝ) * Real.log 3) := by rw [← Real.exp_add]; congr 1; ring
        _ < Real.exp 0 := Real.exp_lt_exp.mpr h2
        _ = 1 := Real.exp_zero
    linarith
  set γStar := sInf S_exp
  -- Core contradiction: prove `γStar < spec.b` strictly!
  have hγ_lt_b : γStar < (spec.b : ℝ) := by
    by_contra hge; push Not at hge
    have h1mx0 : 0 < 1 - (spec.x_0 : ℝ) := by
      have : (spec.x_0 : ℝ) < 1 := by exact_mod_cast hv.hx0_lt_one
      linarith
    let η : ℝ := δ₀ / (16 * (1 - (spec.x_0 : ℝ)) * Real.log 3)
    have hη : 0 < η := by positivity
    -- Pick `γ₁ ∈ S_exp` with `γ₁ < γStar + η`, hence `R(d) ≤ C₁ · 3^{(γStar + η) d}` with `C₁ ≥ 1`
    obtain ⟨γ₁, hγ₁_mem, hγ₁_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (by linarith : γStar < γStar + η)
    obtain ⟨C₀, hC₀, hR₀⟩ := hγ₁_mem
    let C₁ : ℝ := max C₀ 1
    have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁_ge1
    have hR₁ : ∀ d : ℕ, (symVPlusRank d : ℝ) ≤ C₁ * (3 : ℝ) ^ ((γStar + η) * (d : ℝ)) := by
      intro d
      refine le_trans (hR₀ d) ?_
      have hpow : (3 : ℝ) ^ (γ₁ * (d : ℝ)) ≤ (3 : ℝ) ^ ((γStar + η) * (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hγ₁_lt.le (Nat.cast_nonneg d))
      exact mul_le_mul (le_max_left _ _) hpow (Real.rpow_pos_of_pos h3pos _).le hC₁_pos.le
    -- Since `spec.b ≤ γStar < γStar + η`, `3^{-(γStar + η)} ≤ qS` and `3^{p_N - (γStar + η)} ≤ qN`
    have hqS_le : (3 : ℝ) ^ (-(γStar + η)) ≤ qS spec :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hqN_le : (3 : ℝ) ^ ((spec.p_N : ℝ) - (γStar + η)) ≤ qN spec :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    -- Step A: For every `ℓ ≥ 1`, prove `R(N_ℓ) ≤ K_const * (m + 1) * polyPref m * exp (-δ₀ * m) * 3^{(γStar + η) * N_ℓ}`
    let K_const : ℝ := 32 * C_N * C₁ ^ (2 * spec.K_max)
    have hK_const_pos : 0 < K_const := by positivity
    obtain ⟨C_p, hCp_pos, hpoly_le⟩ := polyPref_le_pow spec
    -- Choose `L₀ ≥ 1` so `K_const * C_p * (m + 1)^(5 + unis.length) ≤ exp ((δ₀ / 4) * m)` for `m ≥ L₀`
    obtain ⟨M₀, hM₀_ge1, habsorb⟩ := poly_le_exp_eventually
      (c := δ₀ / 4) (C := K_const * C_p) (by positivity) (by positivity) (5 + spec.unis.length)
    -- For every `ℓ ≥ M₀`, `m = D * ℓ ≥ M₀`, giving `R(N_ℓ) ≤ 3^{(γStar - η / 2) * N_ℓ}`!
    have hgrid : ∀ ℓ : ℕ, M₀ ≤ ℓ →
        ∃ U : ℕ, (U : ℚ) = (1 - spec.x_0) * ((spec.D * ℓ : ℕ) : ℚ) - 1 ∧
          (symVPlusRank (8 * U) : ℝ) ≤ (3 : ℝ) ^ ((γStar - η / 2) * ((8 * U : ℕ) : ℝ)) := by
      intro ℓ hℓM
      have hℓ1 : 1 ≤ ℓ := le_trans hM₀_ge1 hℓM
      obtain ⟨a, U, ha_eq, ha_pos, ham, hdeg, hU, B_stab, B_nor, hBs_n, hBn_n, hExp⟩ :=
        exists_register_blocks hv hℓ1
      let m := spec.D * ℓ
      have hm_ge_M0 : M₀ ≤ m := le_trans hℓM (Nat.le_mul_of_pos_left ℓ hv.hD_pos)
      have hU_q : (U : ℚ) = (1 - spec.x_0) * (m : ℚ) - 1 := by
        have h1 : ((U : ℕ) : ℚ) + 1 = (m : ℚ) - (a : ℚ) := by
          have : U + 1 = m - a := hdeg.symm
          have h2 : ((U + 1 : ℕ) : ℚ) = ((m - a : ℕ) : ℚ) := by exact_mod_cast this
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub ham] at h2; exact h2
        rw [ha_eq] at h1; linarith
      refine ⟨U, hU_q, ?_⟩
      -- Build a deterministic `SlotAssign m U spec.K_max` from each outcome `(ωS, ωN)` of `B_stab × B_nor`
      let mkSA (ω : B_stab.Ω × B_nor.Ω) : SlotAssign m U spec.K_max :=
        { slots := fun t₀ r i =>
            if r = stabReg t₀ then B_stab.assign ω.1 (finCongr hBs_n.symm i)
            else B_nor.assign ω.2 (finCongr hBn_n.symm i)
          arity_le := fun t₀ r i => by
            split_ifs
            · exact B_stab.arity_le ω.1 _
            · exact B_nor.arity_le ω.2 _ }
      let masks := (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y)
      let cost (ω : B_stab.Ω × B_nor.Ω) : ℝ :=
        ∑ y ∈ masks,
          (qS spec) ^ countUniqueHits (B_stab.assign ω.1) y *
          (qN spec) ^ countUniqueHits (B_nor.assign ω.2) y
      -- Step A1: For every `ω`, `symVPlusRank (8 * U) ≤ K_const * 3^{(γStar + η) * (8 * U)} * cost ω`
      have hdet : ∀ ω : B_stab.Ω × B_nor.Ω,
          (symVPlusRank (8 * U) : ℝ) ≤
            K_const * (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ)) * cost ω := by
        intro ω
        have htr := symVPlusRank_le_of_slotAssign ha_pos ham hdeg hU
          (by have := hv.hMN_ge; have := hv.hMN_lt_Kmax; omega) (mkSA ω)
        have htr_r : (symVPlusRank (8 * U) : ℝ) ≤
            ∑ t₀ : Fin 2, ∑ y ∈ masks,
              16 * (d4Rank (norStdVec ((mkSA ω).fN t₀ y)) : ℝ) *
                ∏ r : Fin 2,
                  ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                    (symVPlusRank ((mkSA ω).nGroup t₀ y r h) : ℝ) := by
          exact_mod_cast htr
        refine le_trans htr_r ?_
        have hcard_h : ((Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1)).card =
            spec.K_max := by
          have h1lt : 1 < spec.K_max + 1 := by have := hv.hMN_ge; have := hv.hMN_lt_Kmax; omega
          have heq : (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1) =
              Finset.univ.erase ⟨1, h1lt⟩ := by
            ext h; simp [Fin.ext_iff]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hfS_eq : ∀ t₀ y, (mkSA ω).fS t₀ y = countUniqueHits (B_stab.assign ω.1) y := by
          intro t₀ y
          unfold SlotAssign.fS countUniqueHits
          refine Finset.card_bij (fun i _ => finCongr hBs_n.symm i) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSA, ↓reduceIte] at hi ⊢; exact hi
          · intro i₁ _ i₂ _ h'; exact (finCongr hBs_n.symm).injective h'
          · intro j hj; refine ⟨finCongr hBs_n j, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSA, ↓reduceIte] at hj ⊢; simpa using hj
        have hfN_eq : ∀ t₀ y, (mkSA ω).fN t₀ y = countUniqueHits (B_nor.assign ω.2) y := by
          intro t₀ y
          have hne : norReg t₀ ≠ stabReg t₀ := by match t₀ with | 0 => decide | 1 => decide
          unfold SlotAssign.fN countUniqueHits
          refine Finset.card_bij (fun i _ => finCongr hBn_n.symm i) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSA, if_neg hne] at hi ⊢; exact hi
          · intro i₁ _ i₂ _ h'; exact (finCongr hBn_n.symm).injective h'
          · intro j hj; refine ⟨finCongr hBn_n j, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSA, if_neg hne] at hj ⊢; simpa using hj
        have hterm : ∀ t₀ : Fin 2, ∀ y ∈ masks,
            16 * (d4Rank (norStdVec ((mkSA ω).fN t₀ y)) : ℝ) *
              (∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                (symVPlusRank ((mkSA ω).nGroup t₀ y r h) : ℝ)) ≤
            (16 * C_N * C₁ ^ (2 * spec.K_max) * (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ))) *
              ((qS spec) ^ countUniqueHits (B_stab.assign ω.1) y *
               (qN spec) ^ countUniqueHits (B_nor.assign ω.2) y) := by
          intro t₀ y _
          have hprod_le :
              ∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                (symVPlusRank ((mkSA ω).nGroup t₀ y r h) : ℝ) ≤
              C₁ ^ (2 * spec.K_max) *
                (3 : ℝ) ^ ((γStar + η) *
                  ((∑ r : Fin 2, ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                    (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ)) := by
            have h1 : ∀ r : Fin 2,
                ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                  (symVPlusRank ((mkSA ω).nGroup t₀ y r h) : ℝ) ≤
                C₁ ^ spec.K_max *
                  (3 : ℝ) ^ ((γStar + η) *
                    ((∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                      (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ)) := by
              intro r
              calc ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                    (symVPlusRank ((mkSA ω).nGroup t₀ y r h) : ℝ)
                  ≤ ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                      (C₁ * (3 : ℝ) ^ ((γStar + η) * ((mkSA ω).nGroup t₀ y r h : ℝ))) :=
                    Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun h _ => hR₁ _)
                _ = C₁ ^ spec.K_max *
                    ∏ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                      (3 : ℝ) ^ ((γStar + η) * ((mkSA ω).nGroup t₀ y r h : ℝ)) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_h]
                _ = C₁ ^ spec.K_max * (3 : ℝ) ^ ((γStar + η) *
                    ((∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                      (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ)) := by
                    congr 1
                    rw [← Real.rpow_sum_of_pos h3pos, ← Finset.mul_sum, Nat.cast_sum]
            calc ∏ r : Fin 2, _
                ≤ ∏ r : Fin 2, (C₁ ^ spec.K_max * (3 : ℝ) ^ ((γStar + η) *
                    ((∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                      (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ))) :=
                  Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (fun r _ => h1 r)
              _ = C₁ ^ (2 * spec.K_max) * (3 : ℝ) ^ ((γStar + η) *
                    ((∑ r : Fin 2, ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                      (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ)) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                    ← pow_mul, mul_comm spec.K_max 2, ← Real.rpow_sum_of_pos h3pos, ← Finset.mul_sum,
                    Nat.cast_sum]
          have hsum_grp : (mkSA ω).fS t₀ y + (mkSA ω).fN t₀ y +
              ∑ r : Fin 2, ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                (mkSA ω).nGroup t₀ y r h = 8 * U := by
            have h1lt : 1 < spec.K_max + 1 := by have := hv.hMN_ge; have := hv.hMN_lt_Kmax; omega
            have hfilt : (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1) =
                Finset.univ.erase ⟨1, h1lt⟩ := by
              ext h; simp [Fin.ext_iff]
            have hsplit : ∀ r : Fin 2,
                (mkSA ω).nGroup t₀ y r ⟨1, h1lt⟩ +
                  ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                    (mkSA ω).nGroup t₀ y r h =
                ∑ h : Fin (spec.K_max + 1), (mkSA ω).nGroup t₀ y r h := by
              intro r; rw [hfilt, Finset.add_sum_erase _ _ (Finset.mem_univ _)]
            have hreg1 : (mkSA ω).nGroup t₀ y 0 ⟨1, h1lt⟩ + (mkSA ω).nGroup t₀ y 1 ⟨1, h1lt⟩ =
                (mkSA ω).fS t₀ y + (mkSA ω).fN t₀ y := by
              have ht0 : t₀ = 0 ∨ t₀ = 1 := by omega
              rcases ht0 with rfl | rfl
              · rfl
              · simp only [add_comm]; rfl
            have htot := (mkSA ω).sum_groups t₀ y
            have hsum_add : ∑ r : Fin 2, ((mkSA ω).nGroup t₀ y r ⟨1, h1lt⟩ +
                  ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                    (mkSA ω).nGroup t₀ y r h) = 8 * U := by
              simp_rw [hsplit]; exact htot
            rw [Finset.sum_add_distrib, Fin.sum_univ_two, hreg1] at hsum_add
            exact hsum_add
          have hsum_r : ((∑ r : Fin 2, ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
              (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ) =
              ((8 * U : ℕ) : ℝ) - ((mkSA ω).fS t₀ y : ℝ) - ((mkSA ω).fN t₀ y : ℝ) := by
            have : ((mkSA ω).fS t₀ y : ℝ) + ((mkSA ω).fN t₀ y : ℝ) +
                ((∑ r : Fin 2, ∑ h ∈ (Finset.univ : Finset (Fin (spec.K_max + 1))).filter (fun h => h.val ≠ 1),
                  (mkSA ω).nGroup t₀ y r h : ℕ) : ℝ) = ((8 * U : ℕ) : ℝ) := by
              exact_mod_cast hsum_grp
            linarith
          have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (hNor ((mkSA ω).fN t₀ y)) (by norm_num : (0 : ℝ) ≤ 16))
            hprod_le (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
          refine le_trans hmul ?_
          rw [hsum_r]
          have hpow_split :
              (3 : ℝ) ^ ((spec.p_N : ℝ) * ((mkSA ω).fN t₀ y : ℝ)) *
                (3 : ℝ) ^ ((γStar + η) * (((8 * U : ℕ) : ℝ) - ((mkSA ω).fS t₀ y : ℝ) - ((mkSA ω).fN t₀ y : ℝ))) =
              (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ)) *
                ((3 : ℝ) ^ (-(γStar + η))) ^ ((mkSA ω).fS t₀ y) *
                ((3 : ℝ) ^ ((spec.p_N : ℝ) - (γStar + η))) ^ ((mkSA ω).fN t₀ y) := by
            rw [← Real.rpow_natCast ((3 : ℝ) ^ (-(γStar + η))),
                ← Real.rpow_natCast ((3 : ℝ) ^ ((spec.p_N : ℝ) - (γStar + η))),
                ← Real.rpow_mul h3pos.le, ← Real.rpow_mul h3pos.le,
                ← Real.rpow_add h3pos, ← Real.rpow_add h3pos, ← Real.rpow_add h3pos]
            congr 1; ring
          have hq_pow :
              ((3 : ℝ) ^ (-(γStar + η))) ^ ((mkSA ω).fS t₀ y) *
                ((3 : ℝ) ^ ((spec.p_N : ℝ) - (γStar + η))) ^ ((mkSA ω).fN t₀ y) ≤
              (qS spec) ^ countUniqueHits (B_stab.assign ω.1) y *
                (qN spec) ^ countUniqueHits (B_nor.assign ω.2) y := by
            rw [hfS_eq, hfN_eq]
            exact mul_le_mul (pow_le_pow_left₀ (Real.rpow_pos_of_pos h3pos _).le hqS_le _)
              (pow_le_pow_left₀ (Real.rpow_pos_of_pos h3pos _).le hqN_le _)
              (pow_nonneg (Real.rpow_pos_of_pos h3pos _).le _) (pow_nonneg (qS_pos spec).le _)
          calc 16 * (C_N * (3 : ℝ) ^ ((spec.p_N : ℝ) * ((mkSA ω).fN t₀ y : ℝ))) *
                (C₁ ^ (2 * spec.K_max) * (3 : ℝ) ^ ((γStar + η) * (((8 * U : ℕ) : ℝ) - ((mkSA ω).fS t₀ y : ℝ) - ((mkSA ω).fN t₀ y : ℝ))))
              = 16 * C_N * C₁ ^ (2 * spec.K_max) *
                  ((3 : ℝ) ^ ((spec.p_N : ℝ) * ((mkSA ω).fN t₀ y : ℝ)) *
                    (3 : ℝ) ^ ((γStar + η) * (((8 * U : ℕ) : ℝ) - ((mkSA ω).fS t₀ y : ℝ) - ((mkSA ω).fN t₀ y : ℝ)))) := by ring
            _ = (16 * C_N * C₁ ^ (2 * spec.K_max) * (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ))) *
                  (((3 : ℝ) ^ (-(γStar + η))) ^ ((mkSA ω).fS t₀ y) *
                    ((3 : ℝ) ^ ((spec.p_N : ℝ) - (γStar + η))) ^ ((mkSA ω).fN t₀ y)) := by
                rw [hpow_split]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hq_pow (by positivity)
        calc ∑ t₀ : Fin 2, ∑ y ∈ masks, _
            ≤ ∑ _t₀ : Fin 2, ∑ y ∈ masks,
                (16 * C_N * C₁ ^ (2 * spec.K_max) * (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ))) *
                  ((qS spec) ^ countUniqueHits (B_stab.assign ω.1) y *
                   (qN spec) ^ countUniqueHits (B_nor.assign ω.2) y) :=
              Finset.sum_le_sum fun t₀ _ => Finset.sum_le_sum fun y hy => hterm t₀ y hy
          _ = K_const * (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ)) * cost ω := by
              simp only [Fin.sum_univ_two, ← Finset.mul_sum, K_const, cost]; ring
      -- Step A2: Choose `ω` achieving `cost ω ≤ E[cost]` by Markov (`exists_le_expect`)
      obtain ⟨ω, hω⟩ := (B_stab.prob.prod B_nor.prob).exists_le_expect cost
      refine le_trans (hdet ω) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hω (by positivity)) ?_
      -- Step A3: Bound `E[cost] = ∑_{k=a}^m ∑_{y: |y|=k} E[qS^fS] E[qN^fN] ≤ (m + 1) * polyPref m * exp (-δ₀ * m)`
      have hE_cost : (B_stab.prob.prod B_nor.prob).expect cost ≤
          ((m : ℝ) + 1) * polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) := by
        dsimp only [cost]
        rw [FinProb.expect_sum]
        have hfac_y : ∀ y : Fin m → Bool,
            (B_stab.prob.prod B_nor.prob).expect (fun ω =>
              (qS spec) ^ countUniqueHits (B_stab.assign ω.1) y *
              (qN spec) ^ countUniqueHits (B_nor.assign ω.2) y) =
            B_stab.expHit (qS spec) y * B_nor.expHit (qN spec) y := fun y => by
          unfold SlotBlock.expHit
          exact B_stab.prob.prod_expect_mul B_nor.prob
            (fun ω => (qS spec) ^ countUniqueHits (B_stab.assign ω) y)
            (fun ω => (qN spec) ^ countUniqueHits (B_nor.assign ω) y)
        simp_rw [hfac_y]
        let slice (k : Fin (m + 1)) := masks.filter (fun y => maskWeight y = k.val)
        have hpart : masks = Finset.univ.biUnion slice := by
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, slice, Finset.mem_filter]
          exact ⟨fun hy => ⟨⟨maskWeight y, Nat.lt_succ_of_le (maskWeight_le y)⟩, hy, rfl⟩,
            fun ⟨_, hy, _⟩ => hy⟩
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) slice := by
          intro k₁ _ k₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro y h1 h2
          exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hpart, Finset.sum_biUnion hdisj]
        have hslice_le : ∀ k : Fin (m + 1),
            ∑ y ∈ slice k, B_stab.expHit (qS spec) y * B_nor.expHit (qN spec) y ≤
              polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) := by
          intro k
          by_cases hne : (slice k).Nonempty
          · have hcard_k : (slice k).card ≤ Nat.choose m k.val := by
              have hsub : slice k ⊆ Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = k.val) :=
                fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
              refine le_trans (Finset.card_le_card hsub) (le_of_eq ?_)
              have hbij : (Finset.univ.filter fun y : Fin m → Bool => maskWeight y = k.val).card =
                  (Finset.powersetCard k.val (Finset.univ : Finset (Fin m))).card := by
                refine Finset.card_bij (fun y _ => Finset.univ.filter fun i : Fin m => y i = true) ?_ ?_ ?_
                · intro y hy; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
                · intro y₁ _ y₂ _ heq; dsimp only at heq; funext i
                  have hi : i ∈ Finset.univ.filter (fun l => y₁ l = true) ↔ i ∈ Finset.univ.filter (fun l => y₂ l = true) := by rw [heq]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
                · intro s hs; rw [Finset.mem_powersetCard] at hs
                  refine ⟨fun i => decide (i ∈ s), ?_, by ext i; simp⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maskWeight]
                  convert hs.2 using 2; ext i; simp
              rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            have hterm_y : ∀ y ∈ slice k,
                (Nat.choose m k.val : ℝ) * (B_stab.expHit (qS spec) y * B_nor.expHit (qN spec) y) ≤
                polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) := by
              intro y hy
              have hy_a : a ≤ maskWeight y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
              have hy_k : maskWeight y = k.val := (Finset.mem_filter.mp hy).2
              have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hv.hD_pos hℓ1)
              set x := (maskWeight y : ℝ) / (m : ℝ)
              have hx_mem : x ∈ Set.Icc (spec.x_0 : ℝ) 1 := by
                constructor
                · dsimp only [x]; rw [le_div_iff₀ hm_pos_r]
                  have ha_r : (a : ℝ) = (spec.x_0 : ℝ) * (m : ℝ) := by exact_mod_cast ha_eq
                  rw [← ha_r]; exact_mod_cast hy_a
                · dsimp only [x]; exact (div_le_one hm_pos_r).mpr (Nat.cast_le.mpr (maskWeight_le y))
              rw [← hy_k]
              rcases hneg x hx_mem with ⟨tr, htr, hpsi⟩ | ⟨hxhalf, hpsi3⟩
              · refine le_trans ((hExp y hy_a).1 tr htr) ?_
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (polyPref_pos spec m).le
                calc (m : ℝ) * psiTilted spec tr x ≤ (m : ℝ) * (-δ₀) := mul_le_mul_of_nonneg_left hpsi hm_pos_r.le
                  _ = -δ₀ * (m : ℝ) := by ring
              · refine le_trans ((hExp y hy_a).2 hxhalf) ?_
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (polyPref_pos spec m).le
                calc (m : ℝ) * psiRegion3 spec x ≤ (m : ℝ) * (-δ₀) := mul_le_mul_of_nonneg_left hpsi3 hm_pos_r.le
                  _ = -δ₀ * (m : ℝ) := by ring
            have hch_pos : (0 : ℝ) < (Nat.choose m k.val : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt))
            have hsum_le : ∑ y ∈ slice k, B_stab.expHit (qS spec) y * B_nor.expHit (qN spec) y ≤
                ((slice k).card : ℝ) * (polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) / (Nat.choose m k.val : ℝ)) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun y hy => ?_
              rw [le_div_iff₀ hch_pos, mul_comm]
              exact hterm_y y hy
            refine le_trans hsum_le ?_
            rw [mul_div_assoc', mul_comm ((slice k).card : ℝ), mul_div_assoc]
            have hratio : ((slice k).card : ℝ) / (Nat.choose m k.val : ℝ) ≤ 1 :=
              (div_le_one hch_pos).mpr (Nat.cast_le.mpr hcard_k)
            calc polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) * (((slice k).card : ℝ) / (Nat.choose m k.val : ℝ))
                ≤ polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hratio (mul_nonneg (polyPref_pos spec m).le (Real.exp_pos _).le)
              _ = _ := mul_one _
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact mul_nonneg (polyPref_pos spec m).le (Real.exp_pos _).le
        calc ∑ k : Fin (m + 1), _
            ≤ ∑ _k : Fin (m + 1), (polyPref spec m * Real.exp (-δ₀ * (m : ℝ))) :=
              Finset.sum_le_sum fun k _ => hslice_le k
          _ = ((m : ℝ) + 1) * polyPref spec m * Real.exp (-δ₀ * (m : ℝ)) := by
              simp [Finset.sum_const, Nat.cast_add, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left hE_cost (by positivity)) ?_
      -- Step A4: Absorb polynomial factor into `exp ((δ₀ / 4) * m)` and beat `3^{(γStar - η / 2) * (8 * U)}`!
      have hpoly_abs : K_const * (((m : ℝ) + 1) * polyPref spec m) ≤ Real.exp ((δ₀ / 4) * (m : ℝ)) := by
        have hp := hpoly_le m
        have h1 : K_const * (((m : ℝ) + 1) * polyPref spec m) ≤
            (K_const * C_p) * ((m : ℝ) + 1) ^ (5 + spec.unis.length) := by
          calc K_const * (((m : ℝ) + 1) * polyPref spec m)
              ≤ K_const * (((m : ℝ) + 1) * (C_p * ((m : ℝ) + 1) ^ (4 + spec.unis.length))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hK_const_pos.le
            _ = (K_const * C_p) * ((m : ℝ) + 1) ^ (5 + spec.unis.length) := by
                rw [show 5 + spec.unis.length = (4 + spec.unis.length) + 1 by omega, pow_succ]; ring
        exact le_trans h1 (habsorb m hm_ge_M0)
      have h8U_lt : ((8 * U : ℕ) : ℝ) < 8 * (1 - (spec.x_0 : ℝ)) * (m : ℝ) := by
        have hU_r : (U : ℝ) = (1 - (spec.x_0 : ℝ)) * (m : ℝ) - 1 := by exact_mod_cast hU_q
        push_cast; rw [hU_r]; linarith
      have hη_bound : (3 / 2) * η * ((8 * U : ℕ) : ℝ) * Real.log 3 ≤ (3 / 4) * δ₀ * (m : ℝ) := by
        have h1 : η * ((8 * U : ℕ) : ℝ) * Real.log 3 ≤ (δ₀ / 2) * (m : ℝ) := by
          have h_eq : η * (8 * (1 - (spec.x_0 : ℝ)) * (m : ℝ)) * Real.log 3 = (δ₀ / 2) * (m : ℝ) := by
            dsimp only [η]; field_simp [h1mx0.ne', hlog3.ne']; ring
          have h_lt : η * ((8 * U : ℕ) : ℝ) * Real.log 3 < η * (8 * (1 - (spec.x_0 : ℝ)) * (m : ℝ)) * Real.log 3 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h8U_lt hη) hlog3
          linarith
        linarith
      calc K_const * (3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ)) *
            (((m : ℝ) + 1) * polyPref spec m * Real.exp (-δ₀ * (m : ℝ)))
          = (K_const * (((m : ℝ) + 1) * polyPref spec m)) *
              ((3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ)) * Real.exp (-δ₀ * (m : ℝ))) := by ring
        _ ≤ Real.exp ((δ₀ / 4) * (m : ℝ)) *
              ((3 : ℝ) ^ ((γStar + η) * ((8 * U : ℕ) : ℝ)) * Real.exp (-δ₀ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hpoly_abs (by positivity)
        _ = Real.exp ((γStar + η) * ((8 * U : ℕ) : ℝ) * Real.log 3 - (3 / 4) * δ₀ * (m : ℝ)) := by
            rw [Real.rpow_def_of_pos h3pos, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp ((γStar - η / 2) * ((8 * U : ℕ) : ℝ) * Real.log 3) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = (3 : ℝ) ^ ((γStar - η / 2) * ((8 * U : ℕ) : ℝ)) := by
            rw [Real.rpow_def_of_pos h3pos]; congr 1; ring
    -- Step B: Extend from arithmetic progression `N_ℓ = 8 * U_ℓ` to ALL `n : ℕ` by submultiplicativity!
    obtain ⟨U0, hU0_q, _⟩ := hgrid M₀ le_rfl
    obtain ⟨step1, hstep1_eq⟩ := rat_mul_nat_exact (by linarith [hv.hx0_lt_one] : (0 : ℚ) ≤ 1 - spec.x_0)
      (by
        have h1 : ((1 - spec.x_0) * (spec.D : ℚ)) = (spec.D : ℚ) - spec.x_0 * (spec.D : ℚ) := by ring
        have hden := hv.hint_x0
        have h2 : ((spec.x_0 * (spec.D : ℚ)).num : ℚ) = spec.x_0 * (spec.D : ℚ) := by
          have := Rat.num_div_den (spec.x_0 * (spec.D : ℚ)); rw [hden] at this; simpa using this
        rw [h1, ← h2]
        have hsub : (spec.D : ℚ) - ((spec.x_0 * (spec.D : ℚ)).num : ℚ) =
            (((spec.D : ℤ) - (spec.x_0 * (spec.D : ℚ)).num : ℤ) : ℚ) := by push_cast; ring
        rw [hsub, Rat.den_intCast]) 1
    have hstep1_pos : 1 ≤ step1 := by
      have h1 : (0 : ℚ) < (step1 : ℚ) := by
        rw [hstep1_eq]; have : (0 : ℚ) < 1 - spec.x_0 := by linarith [hv.hx0_lt_one]
        have : (0 : ℚ) < ((spec.D * 1 : ℕ) : ℚ) := by
          simp; exact Nat.cast_pos.mpr hv.hD_pos
        exact mul_pos ‹_› ‹_›
      exact_mod_cast h1
    let Δ : ℕ := 8 * step1
    have hΔ_pos : 1 ≤ Δ := by omega
    have hN_prog : ∀ q : ℕ, (symVPlusRank (8 * U0 + q * Δ) : ℝ) ≤
        (3 : ℝ) ^ ((γStar - η / 2) * ((8 * U0 + q * Δ : ℕ) : ℝ)) := by
      intro q
      obtain ⟨Uq, hUq_q, hUq_bd⟩ := hgrid (M₀ + q) (Nat.le_add_right M₀ q)
      have hUq_eq : 8 * Uq = 8 * U0 + q * Δ := by
        have hstep_q : (step1 : ℚ) = (1 - spec.x_0) * (spec.D : ℚ) := by
          simpa using hstep1_eq
        have hq : ((8 * Uq : ℕ) : ℚ) = ((8 * U0 + q * Δ : ℕ) : ℚ) := by
          dsimp only [Δ]; push_cast; rw [hUq_q, hU0_q, hstep_q]; push_cast; ring
        exact_mod_cast hq
      rwa [← hUq_eq]
    let β : ℝ := γStar - η / 2
    let C_all : ℝ := (2 : ℝ) ^ (8 * U0 + Δ) * (3 : ℝ) ^ (|β| * ((8 * U0 + Δ : ℕ) : ℝ))
    have hC_all_pos : 0 < C_all := by positivity
    have hβ_mem : β ∈ S_exp := by
      refine ⟨C_all, hC_all_pos, fun n => ?_⟩
      by_cases hlt : n < 8 * U0
      · have h2 : (symVPlusRank n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast symVPlusRank_le_two_pow n
        have h2le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (8 * U0 + Δ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ (|β| * ((8 * U0 + Δ : ℕ) : ℝ)) * (3 : ℝ) ^ (β * (n : ℝ)) := by
          rw [← Real.rpow_add h3pos]
          refine Real.one_le_rpow (by norm_num) ?_
          have h1 : -|β| ≤ β := neg_abs_le β
          have h2' : (n : ℝ) ≤ ((8 * U0 + Δ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have h3 : -(|β| * ((8 * U0 + Δ : ℕ) : ℝ)) ≤ β * (n : ℝ) := by
            calc -(|β| * ((8 * U0 + Δ : ℕ) : ℝ))
                ≤ -(|β| * (n : ℝ)) := neg_le_neg (mul_le_mul_of_nonneg_left h2' (abs_nonneg β))
              _ = (-|β|) * (n : ℝ) := by ring
              _ ≤ β * (n : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
          linarith
        calc (symVPlusRank n : ℝ) ≤ (2 : ℝ) ^ (8 * U0 + Δ) := le_trans h2 h2le
          _ = (2 : ℝ) ^ (8 * U0 + Δ) * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ (8 * U0 + Δ) * ((3 : ℝ) ^ (|β| * ((8 * U0 + Δ : ℕ) : ℝ)) * (3 : ℝ) ^ (β * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h3ge (by positivity)
          _ = C_all * (3 : ℝ) ^ (β * (n : ℝ)) := by dsimp only [C_all]; ring
      · push Not at hlt
        let q := (n - 8 * U0) / Δ
        let r := (n - 8 * U0) % Δ
        have hr_lt : r < Δ := Nat.mod_lt _ (by omega)
        have hn_eq : n = (8 * U0 + q * Δ) + r := by
          have := Nat.div_add_mod (n - 8 * U0) Δ
          have : q * Δ + r = n - 8 * U0 := by dsimp [q, r]; linarith
          omega
        have hsub : (symVPlusRank n : ℝ) ≤
            (symVPlusRank (8 * U0 + q * Δ) : ℝ) * (symVPlusRank r : ℝ) := by
          rw [hn_eq]; exact_mod_cast symVPlusRank_add_le (8 * U0 + q * Δ) r
        have h2r : (symVPlusRank r : ℝ) ≤ (2 : ℝ) ^ (8 * U0 + Δ) := by
          have h2r' : (symVPlusRank r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast symVPlusRank_le_two_pow r
          refine le_trans h2r' ?_
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul := mul_le_mul (hN_prog q) h2r (Nat.cast_nonneg _) (Real.rpow_pos_of_pos h3pos _).le
        refine le_trans hsub (le_trans hmul ?_)
        have h3_exp : (3 : ℝ) ^ (β * ((8 * U0 + q * Δ : ℕ) : ℝ)) ≤
            (3 : ℝ) ^ (|β| * ((8 * U0 + Δ : ℕ) : ℝ)) * (3 : ℝ) ^ (β * (n : ℝ)) := by
          rw [← Real.rpow_add h3pos]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hn_r : (n : ℝ) = ((8 * U0 + q * Δ : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
          rw [hn_r]
          have h1 : -(β * (r : ℝ)) ≤ |β| * ((8 * U0 + Δ : ℕ) : ℝ) := by
            have hr_le : (r : ℝ) ≤ ((8 * U0 + Δ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            calc -(β * (r : ℝ)) = (-β) * (r : ℝ) := by ring
              _ ≤ |β| * (r : ℝ) := mul_le_mul_of_nonneg_right (neg_le_abs β) (Nat.cast_nonneg r)
              _ ≤ |β| * ((8 * U0 + Δ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr_le (abs_nonneg β)
          linarith
        calc (3 : ℝ) ^ (β * ((8 * U0 + q * Δ : ℕ) : ℝ)) * (2 : ℝ) ^ (8 * U0 + Δ)
            ≤ ((3 : ℝ) ^ (|β| * ((8 * U0 + Δ : ℕ) : ℝ)) * (3 : ℝ) ^ (β * (n : ℝ))) * (2 : ℝ) ^ (8 * U0 + Δ) :=
              mul_le_mul_of_nonneg_right h3_exp (by positivity)
          _ = C_all * (3 : ℝ) ^ (β * (n : ℝ)) := by dsimp only [C_all]; ring
    have hle_inf : γStar ≤ β := csInf_le hS_bdd hβ_mem
    dsimp only [β] at hle_inf
    linarith
  -- Since `γStar = sInf S_exp < spec.b`, pick `b' ∈ S_exp` with `b' < spec.b`!
  obtain ⟨b', hb'_mem, hb'_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hγ_lt_b
  obtain ⟨C, hC, hbd⟩ := hb'_mem
  exact ⟨b', hb'_lt, C, hC, hbd⟩

/-- Immediate `Filter.limsup` corollary of `vplus_strict_exp_bound_of_cert`:
    `Filter.limsup (fun n => log (symVPlusRank n) / (log 3 * n)) atTop < spec.b`. -/
theorem vplus_limsup_lt_of_strict_exp {b' b C : ℝ} (hb' : b' < b) (hC : 0 < C)
    (hbd : ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ))) :
    Filter.limsup (fun n : ℕ => Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ))) Filter.atTop < b := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let mid : ℝ := (b' + b) / 2
  have hmid_gt : b' < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < b := by dsimp [mid]; linarith
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ)) ≤ mid := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (Real.log C / ((mid - b') * Real.log 3)) 0)
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
    have hden_pos : 0 < Real.log 3 * (n : ℝ) := mul_pos hlog3 hn_pos
    rw [div_le_iff₀ hden_pos]
    have hR_pos : (0 : ℝ) < (symVPlusRank n : ℝ) := Nat.cast_pos.mpr (symVPlusRank_pos n)
    have hlog_le : Real.log (symVPlusRank n : ℝ) ≤ Real.log C + b' * (n : ℝ) * Real.log 3 := by
      calc Real.log (symVPlusRank n : ℝ)
          ≤ Real.log (C * (3 : ℝ) ^ (b' * (n : ℝ))) := Real.log_le_log hR_pos (hbd n)
        _ = Real.log C + Real.log ((3 : ℝ) ^ (b' * (n : ℝ))) :=
            Real.log_mul hC.ne' (Real.rpow_pos_of_pos h3pos _).ne'
        _ = Real.log C + b' * (n : ℝ) * Real.log 3 := by
            rw [Real.log_rpow h3pos]
    have hN_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
    have hlogC : Real.log C ≤ (mid - b') * Real.log 3 * (n : ℝ) := by
      have hpos_d : 0 < (mid - b') * Real.log 3 := mul_pos (by linarith) hlog3
      have hlt' : Real.log C / ((mid - b') * Real.log 3) < (n : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN₀) hN_le
      have := (div_lt_iff₀ hpos_d).mp hlt'
      linarith
    linarith
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ))) := by
    refine ⟨0, fun a ha => ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at ha
    obtain ⟨N, hN⟩ := ha
    have h1 := hN (max N 1) (le_max_left _ _)
    have hR1 : (1 : ℝ) ≤ (symVPlusRank (max N 1) : ℝ) := by exact_mod_cast symVPlusRank_pos _
    exact le_trans (div_nonneg (Real.log_nonneg hR1) (mul_nonneg hlog3.le (Nat.cast_nonneg _))) h1
  exact lt_of_le_of_lt (Filter.limsup_le_of_le hcobdd hev_le) hmid_lt

/-- Immediate `|H_3⟩` corollaries (`d4Rank`, `prodStabRank`, `stabRankP 3`) from `symVPlusRank`. -/
theorem h3_ranks_le_of_symVPlus_bound {b C : ℝ}
    (hbd : ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b * (n : ℝ))) (n : ℕ) :
    (d4Rank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b * (n : ℝ)) ∧
    (prodStabRank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b * (n : ℝ)) ∧
    (stabRankP 3 (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b * (n : ℝ)) := by
  refine ⟨le_trans (by exact_mod_cast d4Rank_h3Vec_le_symVPlusRank n) (hbd n),
          le_trans (by exact_mod_cast prodStabRank_h3Vec_le_symVPlusRank n) (hbd n),
          le_trans (by exact_mod_cast stabRankP_h3Vec_le_symVPlusRank n) (hbd n)⟩

end VPlusTetra
