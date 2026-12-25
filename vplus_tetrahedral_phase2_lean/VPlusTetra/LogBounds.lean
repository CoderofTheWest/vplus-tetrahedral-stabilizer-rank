/-
VPlusTetra.LogBounds
====================
Pure-kernel two-sided rational/real bounds on `Real.log` via the hyperbolic arctangent series:
  `artanhSum N t = 2 * ∑ n ∈ Finset.range N, t ^ (2 * n + 1) / (2 * n + 1)`
with exact remainder bound (proved via MVT / monotonicity of `f` and `g`, zero power-series overhead):
  For `0 ≤ t ≤ r < 1`:
    `artanhSum N t ≤ Real.log ((1 + t) / (1 - t)) ≤ artanhSum N t + 2 * t^(2*N+1) / ((2*N+1) * (1 - r^2))`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace VPlusTetra

open scoped BigOperators

/-- Partial sum `2 * ∑_{n < N} t^(2n+1) / (2n+1)` approximating `log ((1 + t) / (1 - t))`. -/
noncomputable def artanhSum (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.range N, t ^ (2 * n + 1) / (2 * (n : ℝ) + 1)

theorem artanhSum_zero (N : ℕ) : artanhSum N 0 = 0 := by
  simp [artanhSum]

theorem artanhSum_neg (N : ℕ) (t : ℝ) : artanhSum N (-t) = -artanhSum N t := by
  unfold artanhSum
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩]
  ring

theorem hasDerivAt_artanhSum (N : ℕ) (t : ℝ) :
    HasDerivAt (artanhSum N) (2 * ∑ n ∈ Finset.range N, t ^ (2 * n)) t := by
  unfold artanhSum
  have hterm : ∀ n ∈ Finset.range N,
      HasDerivAt (fun x : ℝ => x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (t ^ (2 * n)) t := by
    intro n _
    have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
      simpa using hasDerivAt_pow (2 * n + 1) t
    have hdiv := hpow.div_const (2 * (n : ℝ) + 1)
    convert hdiv using 1
    push_cast
    field_simp [hne]
  have hsum : HasDerivAt (fun x : ℝ => ∑ n ∈ Finset.range N, x ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
      (∑ n ∈ Finset.range N, t ^ (2 * n)) t := by
    convert HasDerivAt.fun_sum hterm using 1
  exact hsum.const_mul 2

private theorem geom_sum_sq (N : ℕ) (t : ℝ) (ht : 1 - t ^ 2 ≠ 0) :
    ∑ n ∈ Finset.range N, t ^ (2 * n) = (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
  have h : (∑ n ∈ Finset.range N, (t ^ 2) ^ n) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hpow : ∀ n : ℕ, (t ^ 2) ^ n = t ^ (2 * n) := fun n => (pow_mul t 2 n).symm
  simp_rw [hpow] at h
  exact eq_div_of_mul_eq ht h

theorem hasDerivAt_log_one_add_div_one_sub {t : ℝ} (h1 : 1 + t ≠ 0) (h2 : 1 - t ≠ 0) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := hnum.div hden h2
  have hne : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1 h2
  have hlog := hq.log hne
  convert hlog using 1
  have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [hsq]
  field_simp [h1, h2]
  ring

/-- Lower bound for `0 ≤ t < 1`: `artanhSum N t ≤ log ((1 + t) / (1 - t))`. -/
theorem artanhSum_le_log (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    artanhSum N t ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - artanhSum N x
  have hf0 : f 0 = 0 := by simp [f, artanhSum_zero]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * x ^ (2 * N) / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hsub := (hasDerivAt_log_one_add_div_one_sub h1 h2).sub (hasDerivAt_artanhSum N x)
    convert hsub using 1
    rw [geom_sum_sq N x hsq]
    field_simp [hsq]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hx0 : 0 ≤ x := hx'.1
      have hnum : 0 ≤ 2 * x ^ (2 * N) := by positivity
      exact div_nonneg hnum hden.le
  have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at hle
  linarith

/-- Upper bound for `0 ≤ t ≤ r < 1`:
    `log ((1 + t) / (1 - t)) ≤ artanhSum N t + 2 * t^(2N+1) / ((2N+1) * (1 - r^2))`. -/
theorem log_le_artanhSum_add (N : ℕ) {t r : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) (hr1 : r < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      artanhSum N t + 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - r ^ 2)) := by
  let g : ℝ → ℝ := fun x =>
    artanhSum N x + 2 * x ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - r ^ 2))
      - Real.log ((1 + x) / (1 - x))
  have hg0 : g 0 = 0 := by simp [g, artanhSum_zero]
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [ht0, htr, hr1]
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ (2 * N) * (1 / (1 - r ^ 2) - 1 / (1 - x ^ 2))) x := by
    intro x hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2, htr, hr1]
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, htr, hr1]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * x ^ (2 * N)) x := by
      simpa using hasDerivAt_pow (2 * N + 1) x
    have hrem : HasDerivAt (fun y : ℝ => 2 * y ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - r ^ 2)))
        (2 * x ^ (2 * N) / (1 - r ^ 2)) x := by
      have h1' := (hpow.const_mul 2).div_const ((2 * (N : ℝ) + 1) * (1 - r ^ 2))
      convert h1' using 1
      push_cast
      field_simp [hNpos.ne', hr2.ne']
    have htot := ((hasDerivAt_artanhSum N x).add hrem).sub
      (hasDerivAt_log_one_add_div_one_sub h1 h2)
    convert htot using 1
    rw [geom_sum_sq N x hsq]
    field_simp [hsq, hr2.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2, htr, hr1]
      have hle_sq : 1 - r ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2, htr]
      have hdiff : 0 ≤ 1 / (1 - r ^ 2) - 1 / (1 - x ^ 2) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hr2 hle_sq
      have hx0 : 0 ≤ x := hx'.1
      exact mul_nonneg (by positivity) hdiff
  have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hg0] at hle
  linarith

/-- Convenient wrapper for `u ≥ 1`: setting `t = (u - 1) / (u + 1) ∈ [0, 1)`. -/
theorem log_bounds_of_ge_one (N : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    let t := (u - 1) / (u + 1)
    artanhSum N t ≤ Real.log u ∧
      Real.log u ≤ artanhSum N t + 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
  intro t
  have hu1 : 0 < u + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hu1.le
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hu1]
    linarith
  have hfrac : (1 + t) / (1 - t) = u := by
    dsimp only [t]
    have hne : u + 1 ≠ 0 := hu1.ne'
    have h1mt : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by field_simp [hne]; ring
    have h1pt : 1 + (u - 1) / (u + 1) = 2 * u / (u + 1) := by field_simp [hne]; ring
    rw [h1pt, h1mt]
    field_simp [hne]
  rw [← hfrac]
  exact ⟨artanhSum_le_log N ht0 ht1, log_le_artanhSum_add N ht0 le_rfl ht1⟩

/-- Convenient wrapper for `0 < u ≤ 1`: using `log u = -log (u⁻¹)`. -/
theorem log_bounds_of_le_one (N : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let t := (1 - u) / (1 + u);
    -(artanhSum N t + 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2))) ≤ Real.log u ∧
      Real.log u ≤ -artanhSum N t := by
  intro t
  have hinv : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hu1
  have hb := log_bounds_of_ge_one N hinv
  have ht : (u⁻¹ - 1) / (u⁻¹ + 1) = t := by
    dsimp only [t]
    field_simp [hu0.ne']
  rw [ht, Real.log_inv] at hb
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

end VPlusTetra
