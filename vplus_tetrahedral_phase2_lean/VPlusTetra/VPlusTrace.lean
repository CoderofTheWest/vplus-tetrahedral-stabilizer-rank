/-
VPlusTetra.VPlusTrace
=====================
Track C — Sections 2, 3, and 4 Purely Algebraic End-to-End Rank Reduction:
- Section 4: Homogenized Lagrange Bridge (Lemma 4.1) from `N + 1` regular points to `Sym^N(V_+)`
- Section 2.2: Purely Algebraic Degree-4 Trace Formula over arbitrary integral domains (`ℂ` and `ℂ⟦X⟧`)
- Section 2.3: Exact 2-Node Hermite Interpolation at `t ∈ {1, 2}` via Bézout/CRT
- Section 2.4: Formal Power Series Hensel Lifting for Simple Roots in `ℂ⟦X⟧` (zero analytic IFT)
- Section 3.1: Boolean-Layer Identity (Lemma 3.1) via `ℤ⟦X⟧`
- Section 3.2–3.3: Slot-Multiplier Power Series Degree Bound (Lemma 3.2) and Fiberwise Common
  `D_N`-List Construction (`symVPlusRank_le_of_slotAssign`)

Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusGeometry
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.FieldDivision

namespace VPlusTetra

open scoped BigOperators
open Polynomial

/-! ### 1. Section 4: Homogenized Lagrange Bridge (Lemma 4.1) -/

/-- Univariate Lagrange basis polynomial `L_r(X) = ∏_{r' ≠ r} (X - x_{r'}) / (x_r - x_{r'})`. -/
noncomputable def lagrangeBasis {n : ℕ} (x : Fin n → ℂ) (r : Fin n) : Polynomial ℂ :=
  ∏ r' ∈ Finset.univ.erase r, C ((x r - x r')⁻¹) * (X - C (x r'))

theorem lagrangeBasis_natDegree_le {n : ℕ} (x : Fin n → ℂ) (r : Fin n) :
    (lagrangeBasis x r).natDegree ≤ n - 1 := by
  classical
  unfold lagrangeBasis
  refine le_trans (natDegree_prod_le _ _) ?_
  calc ∑ r' ∈ Finset.univ.erase r, (C ((x r - x r')⁻¹) * (X - C (x r'))).natDegree
      ≤ ∑ _r' ∈ Finset.univ.erase r, 1 := by
        refine Finset.sum_le_sum fun r' _ => ?_
        refine le_trans (natDegree_C_mul_le _ _) ?_
        simp
    _ = (Finset.univ.erase r).card := by simp
    _ = n - 1 := by simp [Finset.card_erase_of_mem]

theorem lagrangeBasis_eval_self {n : ℕ} {x : Fin n → ℂ} (hx : Function.Injective x) (r : Fin n) :
    (lagrangeBasis x r).eval (x r) = 1 := by
  unfold lagrangeBasis
  rw [eval_prod]
  refine Finset.prod_eq_one fun r' hr' => ?_
  have hne : x r - x r' ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr').1 (hx h).symm
  simp [hne]

theorem lagrangeBasis_eval_ne {n : ℕ} {x : Fin n → ℂ} {r s : Fin n} (hrs : s ≠ r) :
    (lagrangeBasis x r).eval (x s) = 0 := by
  unfold lagrangeBasis
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ s⟩) ?_
  simp

/-- Univariate Lagrange interpolation: any `P : Polynomial ℂ` of degree `≤ N` is uniquely
    recovered from its values on `N + 1` distinct points `x : Fin (N + 1) → ℂ`. -/
theorem lagrange_interp_eq {N : ℕ} {x : Fin (N + 1) → ℂ} (hx : Function.Injective x)
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ N) :
    P = ∑ r : Fin (N + 1), C (P.eval (x r)) * lagrangeBasis x r := by
  classical
  let Q := P - ∑ r : Fin (N + 1), C (P.eval (x r)) * lagrangeBasis x r
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  by_contra hQne
  have hQdeg : Q.natDegree ≤ N := by
    refine le_trans (natDegree_sub_le _ _) (max_le hdeg ?_)
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun r _ => ?_)
    refine le_trans (natDegree_C_mul_le _ _) ?_
    simpa using lagrangeBasis_natDegree_le x r
  have hroots : ∀ s : Fin (N + 1), x s ∈ Q.roots := by
    intro s
    rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    simp only [Q, eval_sub, eval_finset_sum, eval_mul, eval_C]
    rw [Finset.sum_eq_single s]
    · rw [lagrangeBasis_eval_self hx s, mul_one, sub_self]
    · intro r _ hrs; rw [lagrangeBasis_eval_ne hrs.symm, mul_zero]
    · simp
  have hcard_le : (Finset.univ.image x).card ≤ Q.roots.card := by
    have hsub : (Finset.univ.image x).val ≤ Q.roots := by
      rw [Multiset.le_iff_count]
      intro z
      by_cases hz : z ∈ Finset.univ.image x
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
        have h1 : Multiset.count (x s) (Finset.univ.image x).val = 1 :=
          Multiset.count_eq_one_of_mem (Finset.nodup _) hz
        rw [h1]
        exact Multiset.one_le_count_iff_mem.mpr (hroots s)
      · have h0 : Multiset.count z (Finset.univ.image x).val = 0 :=
          Multiset.count_eq_zero.mpr hz
        rw [h0]; exact Nat.zero_le _
    exact Multiset.card_le_card hsub
  have hcard_img : (Finset.univ.image x).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  have hroots_le := Polynomial.card_roots' Q
  omega

/-- **Lemma 4.1 (Homogenized Lagrange Bridge, Section 4):**
    For ANY `N + 1` pairwise distinct points `x : Fin (N + 1) → ℂ` and ANY `(D, E) : ℂ × ℂ`
    (including `|H_3⟩`, chart infinity `2 D - E = 0`, Stabilizer rays, and Norrell rays),
    `(D, E, E)^{⊗ N}` is an explicit linear combination of `r(x_r)^{⊗ N}`. -/
theorem homogenized_lagrange_vPlusPow {N : ℕ} {x : Fin (N + 1) → ℂ} (hx : Function.Injective x)
    (D E : ℂ) :
    vPlusPow N D E =
      ∑ r : Fin (N + 1),
        (∏ r' ∈ Finset.univ.erase r,
          (((D - E) - x r' * (2 * D - E)) / (x r - x r'))) •
          vPlusPow N (1 - x r) (1 - 2 * x r) := by
  funext idx
  rw [vPlusPow_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, vPlusPow_apply]
  set a := countZeros (digitsP 3 N idx)
  have ha : a ≤ N := countZeros_le _
  set μ := D - E
  set lam := 2 * D - E
  have hD : D = lam - μ := by dsimp [lam, μ]; ring
  have hE : E = lam - 2 * μ := by dsimp [lam, μ]; ring
  rw [hD, hE]
  let P_lhs : Polynomial ℂ := (X - C μ) ^ a * (X - C (2 * μ)) ^ (N - a)
  let P_rhs : Polynomial ℂ :=
    ∑ r : Fin (N + 1),
      (∏ r' ∈ Finset.univ.erase r,
        C ((x r - x r')⁻¹) * (C μ - C (x r') * X)) *
      C ((1 - x r) ^ a * (1 - 2 * x r) ^ (N - a))
  have heval_eq : ∀ L : ℂ, L ≠ 0 → P_lhs.eval L = P_rhs.eval L := by
    intro L hL
    let t := μ / L
    have hμ : μ = t * L := (div_mul_cancel₀ μ hL).symm
    let Q : Polynomial ℂ := (1 - X) ^ a * (1 - C 2 * X) ^ (N - a)
    have hQdeg : Q.natDegree ≤ N := by
      have h1 : ((1 - X : Polynomial ℂ) ^ a).natDegree ≤ a := by
        refine le_trans (natDegree_pow_le) ?_
        have : (1 - X : Polynomial ℂ).natDegree ≤ 1 := by
          refine le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
        nlinarith
      have h2 : ((1 - C (2 : ℂ) * X) ^ (N - a)).natDegree ≤ N - a := by
        refine le_trans (natDegree_pow_le) ?_
        have : (1 - C (2 : ℂ) * X).natDegree ≤ 1 := by
          refine le_trans (natDegree_sub_le _ _)
            (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp)))
        nlinarith
      have h3 : Q.natDegree ≤ ((1 - X : Polynomial ℂ) ^ a).natDegree +
          ((1 - C (2 : ℂ) * X) ^ (N - a)).natDegree := natDegree_mul_le
      omega
    have hinterp := congrArg (Polynomial.eval t) (lagrange_interp_eq hx Q hQdeg)
    simp only [Q, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, eval_finset_sum] at hinterp
    have hL_pow : P_lhs.eval L = L ^ N * ((1 - t) ^ a * (1 - 2 * t) ^ (N - a)) := by
      simp only [P_lhs, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hμ]
      have h1 : L - t * L = L * (1 - t) := by ring
      have h2 : L - 2 * (t * L) = L * (1 - 2 * t) := by ring
      rw [h1, h2, mul_pow, mul_pow]
      calc L ^ a * (1 - t) ^ a * (L ^ (N - a) * (1 - 2 * t) ^ (N - a))
          = (L ^ a * L ^ (N - a)) * ((1 - t) ^ a * (1 - 2 * t) ^ (N - a)) := by ring
        _ = L ^ N * ((1 - t) ^ a * (1 - 2 * t) ^ (N - a)) := by
            rw [← pow_add, Nat.add_sub_of_le ha]
    have hR_pow : P_rhs.eval L = L ^ N *
        ∑ r : Fin (N + 1),
          ((1 - x r) ^ a * (1 - 2 * x r) ^ (N - a)) * (lagrangeBasis x r).eval t := by
      simp only [P_rhs, eval_finset_sum, eval_mul, eval_prod, eval_sub, eval_C, eval_X,
        lagrangeBasis, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hprod : ∏ r' ∈ Finset.univ.erase r, (x r - x r')⁻¹ * (μ - x r' * L) =
          L ^ N * ∏ r' ∈ Finset.univ.erase r, (x r - x r')⁻¹ * (t - x r') := by
        have hfac : ∀ r' ∈ Finset.univ.erase r,
            (x r - x r')⁻¹ * (μ - x r' * L) = L * ((x r - x r')⁻¹ * (t - x r')) := by
          intro r' _; rw [hμ]; ring
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
        simp [Finset.card_erase_of_mem]
      rw [hprod]; ring
    rw [hL_pow, hR_pow, hinterp]
  have hpoly_eq : P_lhs = P_rhs := by
    by_contra hne
    have hsub_ne : P_lhs - P_rhs ≠ 0 := sub_ne_zero.mpr hne
    have hinf : ({L : ℂ | L ≠ 0}).Infinite :=
      Set.infinite_univ.diff (Set.finite_singleton 0) |>.mono fun z hz => by
        simpa [Set.mem_diff] using hz
    have hfin : ({L : ℂ | (P_lhs - P_rhs).eval L = 0}).Finite :=
      ((P_lhs - P_rhs).roots.toFinset.finite_toSet).subset fun z hz =>
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr hz))
    exact hinf (hfin.subset fun L hL => by
      simp only [Set.mem_setOf_eq, eval_sub, sub_eq_zero]
      exact heval_eq L hL)
  have hfinal := congrArg (Polynomial.eval lam) hpoly_eq
  simpa only [P_lhs, P_rhs, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_finset_sum,
    eval_prod, div_eq_inv_mul] using hfinal

/-- If a submodule `W` contains `vPlusPow N (1 - x_*) (1 - 2 x_*)` for every regular point `x_*`,
    then `SymVPlus N ≤ W`. -/
theorem symVPlus_le_of_regular_chart_mem {N : ℕ} (W : Submodule ℂ (Fin (3 ^ N) → ℂ))
    (hreg : ∀ xStar : ℂ, IsRegularChartPt xStar →
      vPlusPow N (1 - xStar) (1 - 2 * xStar) ∈ W) :
    SymVPlus N ≤ W := by
  obtain ⟨x, hx_inj, hx_reg⟩ := exists_distinct_regular_pts (N + 1)
  have hall : ∀ D E : ℂ, vPlusPow N D E ∈ W := by
    intro D E
    rw [homogenized_lagrange_vPlusPow hx_inj D E]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hreg (x r) (hx_reg r))
  rw [SymVPlus, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  let pts : Fin (N + 1) → ℂ := fun k => (k.val : ℂ)
  have hpts_inj : Function.Injective pts := fun i j hij =>
    Fin.ext (Nat.cast_injective hij)
  have hsum : symBasis N a =
      ∑ k : Fin (N + 1), ((lagrangeBasis pts k).coeff a.val) • vPlusPow N (pts k) 1 := by
    simp_rw [vPlusPow_eq_sum_symBasis, one_pow, mul_one, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff_id : ∀ b : Fin (N + 1),
        ∑ k : Fin (N + 1), (lagrangeBasis pts k).coeff a.val * pts k ^ b.val =
          if b = a then 1 else 0 := by
      intro b
      have hbdeg : (X ^ b.val : Polynomial ℂ).natDegree ≤ N := by
        rw [natDegree_X_pow]; omega
      have hi := congrArg (fun p : Polynomial ℂ => p.coeff a.val)
        (lagrange_interp_eq hpts_inj (X ^ b.val) hbdeg)
      simp only [coeff_X_pow, finset_sum_coeff, coeff_C_mul, eval_pow, eval_X] at hi
      have hcomm : ∑ k : Fin (N + 1), (lagrangeBasis pts k).coeff a.val * pts k ^ b.val =
          ∑ k : Fin (N + 1), pts k ^ b.val * (lagrangeBasis pts k).coeff a.val :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, ← hi]
      by_cases hba : b = a
      · subst hba; simp
      · have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
        simp [hba, hne]
    conv_rhs =>
      arg 2; ext b
      rw [← Finset.sum_smul, hcoeff_id b]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · simp
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hall (pts k) 1)

/-! ### 2. Section 2.2: Purely Algebraic Degree-4 Trace Formula -/

/-- Decomposition of any polynomial `P` of degree `< 4 k` in the `(p_A, p_B)` basis:
    `P = ∑_{s < k} R_s * p_A^s * p_B^{k - 1 - s}` with `deg R_s ≤ 3`. -/
theorem poly_decomp_pA_pB : ∀ (k : ℕ), 1 ≤ k → ∀ (P : Polynomial ℂ), P.natDegree < 4 * k →
    ∃ R : Fin k → Polynomial ℂ,
      (∀ s : Fin k, (R s).natDegree ≤ 3) ∧
      P = ∑ s : Fin k, R s * pAPoly ^ s.val * pBPoly ^ (k - 1 - s.val)
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, P, hdeg => by
    refine ⟨fun _ => P, fun _ => by dsimp only; omega, ?_⟩
    simp
  | k + 2, _, P, hdeg => by
    let vals : Fin 4 → ℂ := fun m => P.eval (rootB m) / (pAPoly.eval (rootB m)) ^ (k + 1)
    let Rlast : Polynomial ℂ := ∑ m : Fin 4, C (vals m) * lagrangeBasis rootB m
    have hRlast_deg : Rlast.natDegree ≤ 3 := by
      refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun m _ => ?_)
      refine le_trans (natDegree_C_mul_le _ _) ?_
      simpa using lagrangeBasis_natDegree_le rootB m
    let diff := P - Rlast * pAPoly ^ (k + 1)
    have hdiff_zero : ∀ m : Fin 4, diff.eval (rootB m) = 0 := by
      intro m
      simp only [diff, Rlast, vals, eval_sub, eval_mul, eval_pow, eval_finset_sum, eval_C]
      rw [Finset.sum_eq_single m]
      · rw [lagrangeBasis_eval_self rootB_injective m, mul_one,
          div_mul_cancel₀ _ (pow_ne_zero _ (pAPoly_eval_rootB_ne_zero m)), sub_self]
      · intro j _ hjm; rw [lagrangeBasis_eval_ne hjm.symm, mul_zero]
      · simp
    have hdvd_prod : (∏ m : Fin 4, (X - C (rootB m))) ∣ diff := by
      have hlin : ∀ m ∈ (Finset.univ : Finset (Fin 4)), (X - C (rootB m)) ∣ diff := fun m _ =>
        Polynomial.dvd_iff_isRoot.mpr (hdiff_zero m)
      have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
          (fun i j => IsCoprime (X - C (rootB i)) (X - C (rootB j))) := by
        intro i _ j _ hij
        have hne : rootB j - rootB i ≠ 0 := sub_ne_zero.mpr (fun h => hij (rootB_injective h).symm)
        refine ⟨C ((rootB j - rootB i)⁻¹), -C ((rootB j - rootB i)⁻¹), ?_⟩
        calc C ((rootB j - rootB i)⁻¹) * (X - C (rootB i)) +
              (-C ((rootB j - rootB i)⁻¹)) * (X - C (rootB j))
            = C ((rootB j - rootB i)⁻¹) * C (rootB j - rootB i) := by
              simp only [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
      exact Finset.prod_dvd_of_coprime hpair hlin
    have hdvd_pB : pBPoly ∣ diff := by
      rw [pBPoly_eq_prod]
      obtain ⟨q, hq⟩ := hdvd_prod
      refine ⟨C ((65 : ℂ)⁻¹) * q, ?_⟩
      rw [hq]
      calc (∏ m : Fin 4, (X - C (rootB m))) * q
          = (C (65 : ℂ) * C (65 : ℂ)⁻¹) * ((∏ m : Fin 4, (X - C (rootB m))) * q) := by
            rw [← map_mul]; norm_num
        _ = (C 65 * ∏ i : Fin 4, (X - C (rootB i))) * (C (65 : ℂ)⁻¹ * q) := by ring
    obtain ⟨Q, hQ⟩ := hdvd_pB
    have hQdeg : Q.natDegree < 4 * (k + 1) := by
      by_cases hQ0 : Q = 0
      · subst hQ0; simp
      · have hdiff_deg : diff.natDegree < 4 * (k + 2) := by
          refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hdeg ?_)
          have hpA_pow : (pAPoly ^ (k + 1)).natDegree ≤ 4 * (k + 1) := by
            refine le_trans natDegree_pow_le ?_
            rw [pAPoly_natDegree]; omega
          have hmul_le := le_trans natDegree_mul_le (Nat.add_le_add hRlast_deg hpA_pow)
          omega
        have hpB_ne : pBPoly ≠ 0 := fun h => by
          have := congrArg (Polynomial.eval (0 : ℂ)) h; simp [pBPoly] at this
        have hdeg_eq : diff.natDegree = pBPoly.natDegree + Q.natDegree := by
          rw [hQ, natDegree_mul hpB_ne hQ0]
        rw [pBPoly_natDegree] at hdeg_eq
        omega
    obtain ⟨Rprev, hRprev_deg, hQeq⟩ := poly_decomp_pA_pB (k + 1) (by omega) Q hQdeg
    let R : Fin (k + 2) → Polynomial ℂ := Fin.snoc Rprev Rlast
    refine ⟨R, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ ?_ s
      · simpa [R] using hRlast_deg
      · intro i; simpa [R] using hRprev_deg i
    · have hsum_snoc :
          ∑ s : Fin (k + 2), R s * pAPoly ^ s.val * pBPoly ^ (k + 1 - s.val) =
          (∑ i : Fin (k + 1), Rprev i * pAPoly ^ i.val * pBPoly ^ (k + 1 - i.val)) +
            Rlast * pAPoly ^ (k + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp only [R, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
          Nat.sub_self, pow_zero, mul_one]
      have hsub_step :
          ∑ i : Fin (k + 1), Rprev i * pAPoly ^ i.val * pBPoly ^ (k + 1 - i.val) =
          pBPoly * Q := by
        rw [hQeq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        have hexp : k + 1 - i.val = (k - i.val) + 1 := by omega
        have hprev_exp : k + 1 - 1 - i.val = k - i.val := by omega
        rw [hexp, hprev_exp, pow_succ]; ring
      rw [show k + 2 - 1 = k + 1 from rfl, hsum_snoc, hsub_step, ← hQ]
      simp [diff]

/-- Explicit homogeneous degree-`k` trace polynomial in `(a, b)` over any commutative `ℂ`-algebra `K`. -/
noncomputable def traceEval {K : Type*} [CommRing K] [Algebra ℂ K]
    (k : ℕ) (R : Fin k → Polynomial ℂ) (a b : K) : K :=
  ∑ s : Fin k, a ^ s.val * b ^ (k - 1 - s.val) *
    ∑ m : Fin 4,
      algebraMap ℂ K ((R s).eval (rootB m) /
        (pBPoly.derivative.eval (rootB m) * pAPoly.eval (rootB m))) *
      (a * algebraMap ℂ K (pBPoly.derivative.eval (rootB m)) -
       b * algebraMap ℂ K (pAPoly.derivative.eval (rootB m)))

/-- For linear `A_poly, B_poly : Polynomial ℂ`, `traceEval` is a polynomial of degree `≤ k`. -/
theorem traceEval_poly_natDegree_le {k : ℕ} (hk : 1 ≤ k) (R : Fin k → Polynomial ℂ)
    {A_poly B_poly : Polynomial ℂ} (hA : A_poly.natDegree ≤ 1) (hB : B_poly.natDegree ≤ 1) :
    (traceEval k R A_poly B_poly).natDegree ≤ k := by
  unfold traceEval
  refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun s _ => ?_)
  have h1 : (A_poly ^ s.val * B_poly ^ (k - 1 - s.val)).natDegree ≤ k - 1 := by
    have ha : (A_poly ^ s.val).natDegree ≤ s.val := by
      have := le_trans natDegree_pow_le (Nat.mul_le_mul_left s.val hA); omega
    have hb : (B_poly ^ (k - 1 - s.val)).natDegree ≤ k - 1 - s.val := by
      have := le_trans natDegree_pow_le (Nat.mul_le_mul_left (k - 1 - s.val) hB); omega
    have hm : (A_poly ^ s.val * B_poly ^ (k - 1 - s.val)).natDegree ≤
        (A_poly ^ s.val).natDegree + (B_poly ^ (k - 1 - s.val)).natDegree := natDegree_mul_le
    have hs : s.val ≤ k - 1 := Nat.le_pred_of_lt s.isLt
    omega
  have h2 : (∑ m : Fin 4,
      algebraMap ℂ (Polynomial ℂ) ((R s).eval (rootB m) /
        (pBPoly.derivative.eval (rootB m) * pAPoly.eval (rootB m))) *
      (A_poly * algebraMap ℂ (Polynomial ℂ) (pBPoly.derivative.eval (rootB m)) -
       B_poly * algebraMap ℂ (Polynomial ℂ) (pAPoly.derivative.eval (rootB m)))).natDegree ≤ 1 := by
    refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun m _ => ?_)
    refine le_trans (natDegree_C_mul_le _ _) ?_
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [mul_comm]; exact le_trans (natDegree_C_mul_le _ _) hA
    · rw [mul_comm]; exact le_trans (natDegree_C_mul_le _ _) hB
  have htot : (A_poly ^ s.val * B_poly ^ (k - 1 - s.val) *
      ∑ m : Fin 4,
        algebraMap ℂ (Polynomial ℂ) ((R s).eval (rootB m) /
          (pBPoly.derivative.eval (rootB m) * pAPoly.eval (rootB m))) *
        (A_poly * algebraMap ℂ (Polynomial ℂ) (pBPoly.derivative.eval (rootB m)) -
         B_poly * algebraMap ℂ (Polynomial ℂ) (pAPoly.derivative.eval (rootB m)))).natDegree ≤
      (A_poly ^ s.val * B_poly ^ (k - 1 - s.val)).natDegree +
      (∑ m : Fin 4,
        algebraMap ℂ (Polynomial ℂ) ((R s).eval (rootB m) /
          (pBPoly.derivative.eval (rootB m) * pAPoly.eval (rootB m))) *
        (A_poly * algebraMap ℂ (Polynomial ℂ) (pBPoly.derivative.eval (rootB m)) -
         B_poly * algebraMap ℂ (Polynomial ℂ) (pAPoly.derivative.eval (rootB m)))).natDegree :=
    natDegree_mul_le
  have hk1 : k - 1 + 1 = k := by omega
  dsimp only [Function.comp_apply]
  omega

/-- **Master Purely Algebraic Trace Identity (works over BOTH `ℂ` and `PowerSeries ℂ`!):**
    Over any integral domain `K` with `[Algebra ℂ K]`, if `b · p_A(X) - a · p_B(X)` factors as
    `ℓ · ∏_{i < 4} (X - x_i)` with `b ≠ 0`, `p_B(x_i) ≠ 0`, and `u_i · p_B(x_i) = b`,
    `u_i · p_A(x_i) = a`, then `traceEval k R a b = ∑_{i < 4} P(x_i) · u_i^k`. -/
theorem traceEval_eq_root_sum {K : Type*} [CommRing K] [IsDomain K] [Algebra ℂ K]
    {k : ℕ} (hk : 1 ≤ k) {P : Polynomial ℂ} {R : Fin k → Polynomial ℂ}
    (hRdeg : ∀ s, (R s).natDegree ≤ 3)
    (hP : P = ∑ s : Fin k, R s * pAPoly ^ s.val * pBPoly ^ (k - 1 - s.val))
    {a b ℓ : K} (hb : b ≠ 0)
    (x u : Fin 4 → K)
    (hfac : C b * pAPoly.map (algebraMap ℂ K) - C a * pBPoly.map (algebraMap ℂ K) =
      C ℓ * ∏ i : Fin 4, (X - C (x i)))
    (hpB_ne : ∀ i : Fin 4, (pBPoly.map (algebraMap ℂ K)).eval (x i) ≠ 0)
    (huB : ∀ i : Fin 4, u i * (pBPoly.map (algebraMap ℂ K)).eval (x i) = b)
    (huA : ∀ i : Fin 4, u i * (pAPoly.map (algebraMap ℂ K)).eval (x i) = a) :
    traceEval k R a b =
      ∑ i : Fin 4, (P.map (algebraMap ℂ K)).eval (x i) * (u i) ^ k := by
  have _ := hk
  let F := FractionRing K
  let ι : K →+* F := algebraMap K F
  let φ : ℂ →+* F := ι.comp (algebraMap ℂ K)
  have hι_inj : Function.Injective ι := IsFractionRing.injective K F
  apply hι_inj
  have hmap_eval : ∀ (Q : Polynomial ℂ) (y : K),
      ι ((Q.map (algebraMap ℂ K)).eval y) = (Q.map φ).eval (ι y) := by
    intro Q y
    rw [Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.hom_eval₂]
  have heval_phi : ∀ (Q : Polynomial ℂ) (z : ℂ), (Q.map φ).eval (φ z) = φ (Q.eval z) := by
    intro Q z
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial d c => simp
  have hι_b : ι b ≠ 0 := fun h => hb (hι_inj (by simpa using h))
  have hpB_F_ne : ∀ i : Fin 4, (pBPoly.map φ).eval (ι (x i)) ≠ 0 := fun i h =>
    hpB_ne i (hι_inj (by rw [hmap_eval, h, map_zero]))
  have huB_F : ∀ i : Fin 4, ι (u i) = ι b / (pBPoly.map φ).eval (ι (x i)) := by
    intro i
    rw [eq_div_iff (hpB_F_ne i), ← hmap_eval, ← map_mul, huB i]
  have hpA_div_pB : ∀ i : Fin 4,
      (pAPoly.map φ).eval (ι (x i)) / (pBPoly.map φ).eval (ι (x i)) = ι a / ι b := by
    intro i
    rw [div_eq_div_iff (hpB_F_ne i) hι_b]
    have h := congrArg ι (by
      have h1 : u i * ((pAPoly.map (algebraMap ℂ K)).eval (x i) * b) =
          u i * (a * (pBPoly.map (algebraMap ℂ K)).eval (x i)) := by
        calc u i * ((pAPoly.map (algebraMap ℂ K)).eval (x i) * b)
            = (u i * (pAPoly.map (algebraMap ℂ K)).eval (x i)) * b := by ring
          _ = a * b := by rw [huA i]
          _ = a * (u i * (pBPoly.map (algebraMap ℂ K)).eval (x i)) := by rw [huB i]
          _ = u i * (a * (pBPoly.map (algebraMap ℂ K)).eval (x i)) := by ring
      have hui : u i ≠ 0 := fun h0 => by
        have := huB i; rw [h0, zero_mul] at this; exact hb this.symm
      exact mul_left_cancel₀ hui h1)
    simpa only [map_mul, hmap_eval] using h
  let Fpoly : Polynomial F := C (ι b) * pAPoly.map φ - C (ι a) * pBPoly.map φ
  have hFfac : Fpoly = C (ι ℓ) * ∏ i : Fin 4, (X - C (ι (x i))) := by
    have h := congrArg (Polynomial.map ι) hfac
    simpa only [Fpoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_prod, Polynomial.map_X, Polynomial.map_map] using h
  have hlogderiv : ∀ m : Fin 4,
      ι b * ∑ i : Fin 4, ((ι (x i) - φ (rootB m))⁻¹) =
        (ι a * φ (pBPoly.derivative.eval (rootB m)) -
         ι b * φ (pAPoly.derivative.eval (rootB m))) / φ (pAPoly.eval (rootB m)) := by
    intro m
    set zm := φ (rootB m)
    have hF_zm : Fpoly.eval zm = ι b * φ (pAPoly.eval (rootB m)) := by
      simp only [Fpoly, eval_sub, eval_mul, eval_C, zm, heval_phi, pBPoly_eval_rootB,
        map_zero, mul_zero, sub_zero]
    have hpA_zm_ne : φ (pAPoly.eval (rootB m)) ≠ 0 :=
      (map_ne_zero φ).mpr (pAPoly_eval_rootB_ne_zero m)
    have hF_zm_ne : Fpoly.eval zm ≠ 0 := by
      rw [hF_zm]; exact mul_ne_zero hι_b hpA_zm_ne
    have hF_prod : Fpoly.eval zm = ι ℓ * ∏ i : Fin 4, (zm - ι (x i)) := by
      rw [hFfac, eval_mul, eval_C, eval_prod]
      simp [eval_sub, eval_X, eval_C]
    have hne_fac : ∀ i : Fin 4, zm - ι (x i) ≠ 0 := fun i h0 =>
      hF_zm_ne (by rw [hF_prod]; exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) h0))
    have hF'_zm : Fpoly.derivative.eval zm =
        ι b * φ (pAPoly.derivative.eval (rootB m)) - ι a * φ (pBPoly.derivative.eval (rootB m)) := by
      simp only [Fpoly, map_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_sub, eval_mul, eval_C, zm]
      rw [Polynomial.derivative_map, Polynomial.derivative_map, heval_phi, heval_phi]
    have hF'_prod : Fpoly.derivative.eval zm =
        Fpoly.eval zm * ∑ i : Fin 4, (zm - ι (x i))⁻¹ := by
      rw [hFfac, Fin.prod_univ_four]
      have h0 := hne_fac 0; have h1 := hne_fac 1; have h2 := hne_fac 2; have h3 := hne_fac 3
      set d0 := zm - ι (x 0)
      set d1 := zm - ι (x 1)
      set d2 := zm - ι (x 2)
      set d3 := zm - ι (x 3)
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_sub,
        derivative_X, sub_zero, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one,
        Fin.sum_univ_four]
      have hmul : (d0 * d1 * d2 * d3) * (d0⁻¹ + d1⁻¹ + d2⁻¹ + d3⁻¹) =
          d1 * d2 * d3 + d0 * d2 * d3 + d0 * d1 * d3 + d0 * d1 * d2 := by
        have c0 : d0 * d0⁻¹ = 1 := mul_inv_cancel₀ h0
        have c1 : d1 * d1⁻¹ = 1 := mul_inv_cancel₀ h1
        have c2 : d2 * d2⁻¹ = 1 := mul_inv_cancel₀ h2
        have c3 : d3 * d3⁻¹ = 1 := mul_inv_cancel₀ h3
        linear_combination d1 * d2 * d3 * c0 + d0 * d2 * d3 * c1 + d0 * d1 * d3 * c2 + d0 * d1 * d2 * c3
      linear_combination -(ι ℓ) * hmul
    have hsum_neg : ∑ i : Fin 4, (ι (x i) - zm)⁻¹ = -(∑ i : Fin 4, (zm - ι (x i))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← inv_neg, neg_sub]
    rw [hsum_neg, mul_neg, eq_div_iff hpA_zm_ne]
    have hdiv : ∑ i : Fin 4, (zm - ι (x i))⁻¹ = Fpoly.derivative.eval zm / Fpoly.eval zm :=
      eq_div_of_mul_eq hF_zm_ne (by rw [mul_comm]; exact hF'_prod.symm)
    rw [hdiv, hF_zm, hF'_zm]
    have hprod_ne : ι b * φ (pAPoly.eval (rootB m)) ≠ 0 := mul_ne_zero hι_b hpA_zm_ne
    have hrearr :
        -(ι b * ((ι b * φ (pAPoly.derivative.eval (rootB m)) - ι a * φ (pBPoly.derivative.eval (rootB m))) /
          (ι b * φ (pAPoly.eval (rootB m))))) * φ (pAPoly.eval (rootB m)) =
        -((ι b * φ (pAPoly.eval (rootB m))) *
          (ι b * φ (pAPoly.derivative.eval (rootB m)) - ι a * φ (pBPoly.derivative.eval (rootB m))) /
          (ι b * φ (pAPoly.eval (rootB m)))) := by ring
    rw [hrearr, mul_div_cancel_left₀ _ hprod_ne]
    ring
  have hpart_frac : ∀ (Q : Polynomial ℂ), Q.natDegree ≤ 3 → ∀ i : Fin 4,
      (Q.map φ).eval (ι (x i)) / (pBPoly.map φ).eval (ι (x i)) =
        ∑ m : Fin 4,
          (φ (Q.eval (rootB m)) / φ (pBPoly.derivative.eval (rootB m))) *
          (ι (x i) - φ (rootB m))⁻¹ := by
    intro Q hQdeg i
    have hQlag := lagrange_interp_eq rootB_injective Q hQdeg
    have hderiv_eq : ∀ m : Fin 4,
        pBPoly.derivative.eval (rootB m) = 65 * ∏ j ∈ Finset.univ.erase m, (rootB m - rootB j) := by
      intro m
      rw [pBPoly_eq_prod, Fin.prod_univ_four]
      match m with
      | 0 =>
        rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]
        simp [derivative_mul, derivative_sub]; ring
      | 1 =>
        rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide]
        simp [derivative_mul, derivative_sub]; ring
      | 2 =>
        rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide]
        simp [derivative_mul, derivative_sub]; ring
      | 3 =>
        rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]
        simp [derivative_mul, derivative_sub]; ring
    have hpB_prod_xi : (pBPoly.map φ).eval (ι (x i)) =
        65 * ∏ j : Fin 4, (ι (x i) - φ (rootB j)) := by
      rw [pBPoly_eq_prod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      simp [eval_mul, eval_C, eval_prod, eval_sub, eval_X, map_ofNat]
    have hxi_ne_zm : ∀ m : Fin 4, ι (x i) - φ (rootB m) ≠ 0 := fun m h0 =>
      hpB_F_ne i (by rw [hpB_prod_xi]; exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ m) h0))
    have hQ_xi : (Q.map φ).eval (ι (x i)) =
        ((∑ m : Fin 4, C (Q.eval (rootB m)) * lagrangeBasis rootB m).map φ).eval (ι (x i)) :=
      congrArg (fun p : Polynomial ℂ => (p.map φ).eval (ι (x i))) hQlag
    rw [hQ_xi]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, eval_finset_sum,
      eval_mul, eval_C]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hlag_xi : ((lagrangeBasis rootB m).map φ).eval (ι (x i)) =
        (∏ j ∈ Finset.univ.erase m, (ι (x i) - φ (rootB j))) /
        φ (∏ j ∈ Finset.univ.erase m, (rootB m - rootB j)) := by
      unfold lagrangeBasis
      rw [Polynomial.map_prod, eval_prod]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        eval_mul, eval_C, eval_sub, eval_X, map_inv₀, map_prod, map_sub]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_inv_mul]
    have hden_ne : φ (∏ j ∈ Finset.univ.erase m, (rootB m - rootB j)) ≠ 0 := by
      rw [_root_.map_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (rootB_injective h).symm
    have h65_ne : (65 : F) ≠ 0 := by
      simpa only [map_ofNat] using (_root_.map_ne_zero φ).mpr (by norm_num : (65 : ℂ) ≠ 0)
    have hsplit_prod : ∏ j : Fin 4, (ι (x i) - φ (rootB j)) =
        (ι (x i) - φ (rootB m)) * ∏ j ∈ Finset.univ.erase m, (ι (x i) - φ (rootB j)) := by
      rw [Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun j => ι (x i) - φ (rootB j)) (Finset.mem_univ m)]
    rw [hlag_xi, hpB_prod_xi, hsplit_prod, hderiv_eq m, map_mul, map_ofNat]
    set numP := ∏ j ∈ Finset.univ.erase m, (ι (x i) - φ (rootB j))
    set denP := φ (∏ j ∈ Finset.univ.erase m, (rootB m - rootB j))
    have hxm := hxi_ne_zm m
    have hnum_ne : numP ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hxi_ne_zm j
    have hden_tot : (65 : F) * ((ι (x i) - φ (rootB m)) * numP) ≠ 0 :=
      mul_ne_zero h65_ne (mul_ne_zero hxm hnum_ne)
    have hden_rhs : (65 : F) * denP ≠ 0 := mul_ne_zero h65_ne hden_ne
    rw [← mul_div_assoc, div_div, ← div_eq_mul_inv, div_div,
      div_eq_div_iff (mul_ne_zero hden_ne hden_tot) (mul_ne_zero hden_rhs hxm)]
    ring
  have hRHS : ι (∑ i : Fin 4, (P.map (algebraMap ℂ K)).eval (x i) * u i ^ k) =
      ∑ s : Fin k, ι a ^ s.val * ι b ^ (k - 1 - s.val) *
        (ι b * ∑ i : Fin 4, ((R s).map φ).eval (ι (x i)) / (pBPoly.map φ).eval (ι (x i))) := by
    rw [map_sum]
    have hterm : ∀ i : Fin 4,
        ι ((P.map (algebraMap ℂ K)).eval (x i) * u i ^ k) =
        ∑ s : Fin k, ι a ^ s.val * ι b ^ (k - 1 - s.val) *
          (ι b * (((R s).map φ).eval (ι (x i)) / (pBPoly.map φ).eval (ι (x i)))) := by
      intro i
      rw [map_mul, map_pow, hmap_eval, hP, Polynomial.map_sum, eval_finset_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow, huB_F i]
      set pAi := (pAPoly.map φ).eval (ι (x i))
      set pBi := (pBPoly.map φ).eval (ι (x i))
      have hpBi : pBi ≠ 0 := hpB_F_ne i
      have hAB : pAi = pBi * (ι a / ι b) := by
        rw [← hpA_div_pB i, mul_div_cancel₀ _ hpBi]
      have hks : s.val + (k - 1 - s.val) + 1 = k := by have := s.isLt; omega
      have hpow_b : (ι b) ^ k = (ι b) ^ s.val * (ι b) ^ (k - 1 - s.val) * ι b := by
        conv_lhs => rw [← hks]
        rw [pow_succ, pow_add]
      have hpow_pB : pBi ^ k = pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi := by
        conv_lhs => rw [← hks]
        rw [pow_succ, pow_add]
      rw [hAB, mul_pow, div_pow, div_pow, hpow_b, hpow_pB]
      have hpB1 : pBi ^ s.val ≠ 0 := pow_ne_zero _ hpBi
      have hpB2 : pBi ^ (k - 1 - s.val) ≠ 0 := pow_ne_zero _ hpBi
      have hb1 : (ι b) ^ s.val ≠ 0 := pow_ne_zero _ hι_b
      set rVal := ((R s).map φ).eval (ι (x i))
      have h1 : pBi ^ s.val * (ι a ^ s.val / ι b ^ s.val) * pBi ^ (k - 1 - s.val) *
          (ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b / (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi)) =
          ι a ^ s.val * ι b ^ (k - 1 - s.val) * (ι b / pBi) := by
        have hden1 : pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi ≠ 0 :=
          mul_ne_zero (mul_ne_zero hpB1 hpB2) hpBi
        apply mul_left_cancel₀ (mul_ne_zero hb1 hden1)
        have hc1 : ι b ^ s.val * (ι a ^ s.val / ι b ^ s.val) = ι a ^ s.val := mul_div_cancel₀ _ hb1
        have hc2 : (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi) *
            ((ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b) / (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi)) =
            ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b := mul_div_cancel₀ _ hden1
        have hc3 : pBi * (ι b / pBi) = ι b := mul_div_cancel₀ _ hpBi
        calc ι b ^ s.val * (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi) *
              (pBi ^ s.val * (ι a ^ s.val / ι b ^ s.val) * pBi ^ (k - 1 - s.val) *
                ((ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b) / (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi)))
            = pBi ^ s.val * (ι b ^ s.val * (ι a ^ s.val / ι b ^ s.val)) * pBi ^ (k - 1 - s.val) *
              ((pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi) *
                ((ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b) / (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi))) := by ring
          _ = pBi ^ s.val * ι a ^ s.val * pBi ^ (k - 1 - s.val) * (ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b) := by rw [hc1, hc2]
          _ = ι b ^ s.val * pBi ^ s.val * pBi ^ (k - 1 - s.val) * ι a ^ s.val * ι b ^ (k - 1 - s.val) * (pBi * (ι b / pBi)) := by rw [hc3]; ring
          _ = ι b ^ s.val * (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi) * (ι a ^ s.val * ι b ^ (k - 1 - s.val) * (ι b / pBi)) := by ring
      calc rVal * (pBi ^ s.val * (ι a ^ s.val / ι b ^ s.val)) * pBi ^ (k - 1 - s.val) *
            (ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b / (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi))
          = rVal * (pBi ^ s.val * (ι a ^ s.val / ι b ^ s.val) * pBi ^ (k - 1 - s.val) *
            (ι b ^ s.val * ι b ^ (k - 1 - s.val) * ι b / (pBi ^ s.val * pBi ^ (k - 1 - s.val) * pBi))) := by ring
        _ = rVal * (ι a ^ s.val * ι b ^ (k - 1 - s.val) * (ι b / pBi)) := by rw [h1]
        _ = ι a ^ s.val * ι b ^ (k - 1 - s.val) * (ι b * (rVal / pBi)) := by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hRHS]
  unfold traceEval
  simp only [map_sum, map_mul, map_pow, map_sub]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp_rw [hpart_frac (R s) (hRdeg s)]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hlogderiv m]
  change φ ((R s).eval (rootB m) / (pBPoly.derivative.eval (rootB m) * pAPoly.eval (rootB m))) *
      (ι a * φ (pBPoly.derivative.eval (rootB m)) - ι b * φ (pAPoly.derivative.eval (rootB m))) = _
  rw [map_div₀, map_mul]
  have hd_ne : φ (pBPoly.derivative.eval (rootB m)) ≠ 0 :=
    (map_ne_zero φ).mpr (pBPoly_deriv_rootB_ne_zero m)
  have ha_ne : φ (pAPoly.eval (rootB m)) ≠ 0 :=
    (map_ne_zero φ).mpr (pAPoly_eval_rootB_ne_zero m)
  rw [div_mul_div_comm, div_mul_eq_mul_div]

/-! ### 3. Section 2.3: Exact 2-Node Hermite Interpolation at `t ∈ {1, 2}` -/

/-- **Section 2.3 (Exact 2-Node Hermite Interpolation):**
    For every `U : ℕ`, there exist exact scalars `h1 : Fin (U + 2) → ℂ` and `h2 : Fin (U + 1) → ℂ`
    such that every polynomial `W : Polynomial ℂ` of degree `≤ 2 U + 2` satisfies:
      `W.eval 0 = ∑_{j < U + 2} h1 j * (W.comp (X + C 1)).coeff j
                + ∑_{j < U + 1} h2 j * (W.comp (X + C 2)).coeff j`. -/
theorem hermite_two_node (U : ℕ) :
    ∃ (h1 : Fin (U + 2) → ℂ) (h2 : Fin (U + 1) → ℂ),
      ∀ W : Polynomial ℂ, W.natDegree ≤ 2 * U + 2 →
        W.eval 0 =
          (∑ j : Fin (U + 2), h1 j * (W.comp (X + C 1)).coeff j.val) +
          (∑ j : Fin (U + 1), h2 j * (W.comp (X + C 2)).coeff j.val) := by
  let p1 : Polynomial ℂ := (X - C 1) ^ (U + 2)
  let p2 : Polynomial ℂ := (X - C 2) ^ (U + 1)
  have hcop12 : IsCoprime (X - C (1 : ℂ)) (X - C 2) := by
    refine ⟨1, -1, ?_⟩
    simp only [map_one, map_ofNat]; ring
  have hcop : IsCoprime p1 p2 := (hcop12.pow_left (m := U + 2)).pow_right (n := U + 1)
  obtain ⟨a, b, hab⟩ := hcop
  let M : Polynomial ℂ := p1 * p2
  have hM_monic : M.Monic :=
    (Polynomial.monic_X_sub_C 1).pow (U + 2) |>.mul ((Polynomial.monic_X_sub_C 2).pow (U + 1))
  have hM_deg : M.natDegree = 2 * U + 3 := by
    have hp1_m : p1.Monic := (Polynomial.monic_X_sub_C 1).pow (U + 2)
    have hp2_m : p2.Monic := (Polynomial.monic_X_sub_C 2).pow (U + 1)
    have hd1 : p1.natDegree = U + 2 := by
      dsimp [p1]; rw [(Polynomial.monic_X_sub_C 1).natDegree_pow, natDegree_X_sub_C]; simp
    have hd2 : p2.natDegree = U + 1 := by
      dsimp [p2]; rw [(Polynomial.monic_X_sub_C 2).natDegree_pow, natDegree_X_sub_C]; simp
    rw [hp1_m.natDegree_mul hp2_m, hd1, hd2]; omega
  have hexists_rem : ∀ P : Polynomial ℂ,
      ∃ q r : Polynomial ℂ, P = M * q + r ∧ (r = 0 ∨ r.natDegree < M.natDegree) := by
    intro P
    induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
    | h d ih =>
      by_cases hlt : P = 0 ∨ P.natDegree < M.natDegree
      · exact ⟨0, P, by ring, hlt⟩
      · push Not at hlt
        have hP0 : P ≠ 0 := hlt.1
        have hge : M.natDegree ≤ P.natDegree := hlt.2
        let P' : Polynomial ℂ := P - C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M
        have hdrop : P'.natDegree < d := by
          by_cases hP'0 : P' = 0
          · rw [hP'0, natDegree_zero]; omega
          · have hsub_deg : P'.natDegree ≤ P.natDegree := by
              refine le_trans (natDegree_sub_le _ _) (max_le le_rfl ?_)
              refine le_trans natDegree_mul_le ?_
              have h1 : (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree)).natDegree ≤ P.natDegree - M.natDegree :=
                le_trans (natDegree_C_mul_le _ _) (by simp)
              omega
            have hne_top : P'.coeff P.natDegree = 0 := by
              have hMlead : M.coeff M.natDegree = 1 := hM_monic.coeff_natDegree
              have hmul_c : (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M).coeff P.natDegree =
                  P.leadingCoeff := by
                rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
                rw [if_pos (Nat.sub_le P.natDegree M.natDegree),
                  show P.natDegree - (P.natDegree - M.natDegree) = M.natDegree by omega,
                  hMlead, mul_one]
              rw [coeff_sub, hmul_c, ← Polynomial.leadingCoeff, sub_self]
            have hne_eq : P'.natDegree ≠ P.natDegree := fun heq => by
              have hlc : P'.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq]; exact hne_top
              exact hP'0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
            omega
        obtain ⟨q', r', hq', hr'⟩ := ih P'.natDegree hdrop P' rfl
        refine ⟨q' + C P.leadingCoeff * X ^ (P.natDegree - M.natDegree), r', ?_, hr'⟩
        have hP_back : P = P' + C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M := by
          dsimp [P']; ring
        conv_lhs => rw [hP_back, hq']
        ring
  choose q1 r1 hq1 hr1 using fun j : Fin (U + 2) => hexists_rem (b * p2 * (X - C 1) ^ j.val)
  choose q2 r2 hq2 hr2 using fun j : Fin (U + 1) => hexists_rem (a * p1 * (X - C 2) ^ j.val)
  let h1 : Fin (U + 2) → ℂ := fun j => (r1 j).eval 0
  let h2 : Fin (U + 1) → ℂ := fun j => (r2 j).eval 0
  refine ⟨h1, h2, fun W hWdeg => ?_⟩
  let W1 : Polynomial ℂ := ∑ j : Fin (U + 2), C ((W.comp (X + C 1)).coeff j.val) * (X - C 1) ^ j.val
  let W2 : Polynomial ℂ := ∑ j : Fin (U + 1), C ((W.comp (X + C 2)).coeff j.val) * (X - C 2) ^ j.val
  have hdvd_shift : ∀ (c : ℂ) (d : ℕ),
      (X - C c) ^ d ∣ W - ∑ j : Fin d, C ((W.comp (X + C c)).coeff j.val) * (X - C c) ^ j.val := by
    intro c d
    let T := W.comp (X + C c)
    have hT_split : X ^ d ∣ T - ∑ j : Fin d, C (T.coeff j.val) * X ^ j.val := by
      rw [Polynomial.X_pow_dvd_iff]
      intro n hn
      simp only [coeff_sub, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hj; simp [show n ≠ j.val from fun h => hj (Fin.ext h.symm)]
      · simp
    obtain ⟨q, hq⟩ := hT_split
    refine ⟨q.comp (X - C c), ?_⟩
    have hcomp := congrArg (fun p : Polynomial ℂ => p.comp (X - C c)) hq
    have hW_back : T.comp (X - C c) = W := by
      simp only [T, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have : X - C c + C c = X := by ring
      rw [this, Polynomial.comp_X]
    simpa only [hW_back, Polynomial.sub_comp, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp] using hcomp
  have hdvd1 : p1 ∣ W - W1 := hdvd_shift 1 (U + 2)
  have hdvd2 : p2 ∣ W - W2 := hdvd_shift 2 (U + 1)
  let R := b * p2 * W1 + a * p1 * W2
  have hdvdM : M ∣ W - R := by
    have h1' : p1 ∣ W - R := by
      have heq : W - R = b * p2 * (W - W1) + a * p1 * (W - W2) := by
        calc W - R = (a * p1 + b * p2) * W - (b * p2 * W1 + a * p1 * W2) := by rw [hab, one_mul]
          _ = b * p2 * (W - W1) + a * p1 * (W - W2) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_left (dvd_mul_left p1 a) _)
    have h2' : p2 ∣ W - R := by
      have heq : W - R = b * p2 * (W - W1) + a * p1 * (W - W2) := by
        calc W - R = (a * p1 + b * p2) * W - (b * p2 * W1 + a * p1 * W2) := by rw [hab, one_mul]
          _ = b * p2 * (W - W1) + a * p1 * (W - W2) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left p2 b) _) (dvd_mul_of_dvd_right hdvd2 _)
    obtain ⟨q1', hq1'⟩ := h1'
    obtain ⟨q2', hq2'⟩ := h2'
    refine ⟨a * q2' + b * q1', ?_⟩
    calc W - R = (a * p1 + b * p2) * (W - R) := by rw [hab, one_mul]
      _ = a * p1 * (p2 * q2') + b * p2 * (p1 * q1') := by rw [add_mul, hq2', ← hq2', hq1']
      _ = M * (a * q2' + b * q1') := by dsimp [M]; ring
  let R_rem : Polynomial ℂ :=
    (∑ j : Fin (U + 2), C ((W.comp (X + C 1)).coeff j.val) * r1 j) +
    (∑ j : Fin (U + 1), C ((W.comp (X + C 2)).coeff j.val) * r2 j)
  have hdvd_rem : M ∣ R - R_rem := by
    refine ⟨(∑ j : Fin (U + 2), C ((W.comp (X + C 1)).coeff j.val) * q1 j) +
            (∑ j : Fin (U + 1), C ((W.comp (X + C 2)).coeff j.val) * q2 j), ?_⟩
    have hS1 : b * p2 * W1 - ∑ j : Fin (U + 2), C ((W.comp (X + C 1)).coeff j.val) * r1 j =
        M * ∑ j : Fin (U + 2), C ((W.comp (X + C 1)).coeff j.val) * q1 j := by
      dsimp only [W1]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hq1 j
      calc b * p2 * (C ((W.comp (X + C 1)).coeff j.val) * (X - C 1) ^ j.val) -
            C ((W.comp (X + C 1)).coeff j.val) * r1 j
          = C ((W.comp (X + C 1)).coeff j.val) * (b * p2 * (X - C 1) ^ j.val - r1 j) := by ring
        _ = C ((W.comp (X + C 1)).coeff j.val) * (M * q1 j) := by rw [hj]; ring
        _ = M * (C ((W.comp (X + C 1)).coeff j.val) * q1 j) := by ring
    have hS2 : a * p1 * W2 - ∑ j : Fin (U + 1), C ((W.comp (X + C 2)).coeff j.val) * r2 j =
        M * ∑ j : Fin (U + 1), C ((W.comp (X + C 2)).coeff j.val) * q2 j := by
      dsimp only [W2]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hq2 j
      calc a * p1 * (C ((W.comp (X + C 2)).coeff j.val) * (X - C 2) ^ j.val) -
            C ((W.comp (X + C 2)).coeff j.val) * r2 j
          = C ((W.comp (X + C 2)).coeff j.val) * (a * p1 * (X - C 2) ^ j.val - r2 j) := by ring
        _ = C ((W.comp (X + C 2)).coeff j.val) * (M * q2 j) := by rw [hj]; ring
        _ = M * (C ((W.comp (X + C 2)).coeff j.val) * q2 j) := by ring
    dsimp only [R, R_rem]
    linear_combination hS1 + hS2
  have hdvd_diff : M ∣ W - R_rem := by
    have : W - R_rem = (W - R) + (R - R_rem) := by ring
    rw [this]; exact dvd_add hdvdM hdvd_rem
  have hRrem_deg : R_rem.natDegree ≤ 2 * U + 2 := by
    have hdeg_le : ∀ p : Polynomial ℂ, (p = 0 ∨ p.natDegree < M.natDegree) → p.natDegree ≤ 2 * U + 2 := by
      intro p hp
      rcases hp with rfl | hlt
      · simp
      · omega
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
      exact le_trans (natDegree_C_mul_le _ _) (hdeg_le (r1 j) (hr1 j))
    · refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
      exact le_trans (natDegree_C_mul_le _ _) (hdeg_le (r2 j) (hr2 j))
  have hW_eq_rem : W = R_rem := by
    obtain ⟨q, hq⟩ := hdvd_diff
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; exact sub_eq_zero.mp hq
    · exfalso
      have hdiff_deg : (W - R_rem).natDegree ≤ 2 * U + 2 :=
        le_trans (natDegree_sub_le _ _) (max_le hWdeg hRrem_deg)
      have hmul_deg : (M * q).natDegree = M.natDegree + q.natDegree :=
        hM_monic.natDegree_mul' hq0
      rw [hq, hmul_deg, hM_deg] at hdiff_deg
      omega
  have hWev : W.eval 0 = R_rem.eval 0 := congrArg (fun p : Polynomial ℂ => p.eval 0) hW_eq_rem
  rw [hWev]
  simp only [R_rem, eval_add, eval_finset_sum, eval_mul, eval_C, h1, h2]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-! ### 4. Section 2.4: Formal Power Series Hensel Lifting in `ℂ⟦X⟧` (Zero Analytic IFT) -/

/-- Truncation of a formal power series `x : PowerSeries ℂ` to degrees `< n`. -/
noncomputable def psTrunc (n : ℕ) (x : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if k < n then PowerSeries.coeff k x else 0

theorem coeff_psTrunc (n k : ℕ) (x : PowerSeries ℂ) :
    PowerSeries.coeff k (psTrunc n x) = if k < n then PowerSeries.coeff k x else 0 :=
  PowerSeries.coeff_mk k _

theorem coeff_zero_pow_ps (x : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff 0 (x ^ m) = (PowerSeries.coeff 0 x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.antidiagonal_zero,
      Finset.sum_singleton, ih]

theorem coeff_zero_aeval_ps (P : Polynomial ℂ) (x : PowerSeries ℂ) :
    PowerSeries.coeff 0 (P.aeval x) = P.eval (PowerSeries.coeff 0 x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add]; rw [hp, hq]
  | monomial d a =>
    rw [Polynomial.aeval_monomial, eval_monomial]
    change PowerSeries.coeff 0 (PowerSeries.C a * x ^ d) = _
    rw [PowerSeries.coeff_C_mul, coeff_zero_pow_ps]

theorem coeff_aeval_agree_le (P : Polynomial ℂ) {x y : PowerSeries ℂ} {n : ℕ}
    (hxy : ∀ k ≤ n, PowerSeries.coeff k x = PowerSeries.coeff k y) :
    ∀ k ≤ n, PowerSeries.coeff k (P.aeval x) = PowerSeries.coeff k (P.aeval y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro k hk
    simp only [map_add]
    rw [hp k hk, hq k hk]
  | monomial d a =>
    intro k hk
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    change PowerSeries.coeff k (PowerSeries.C a * x ^ d) =
      PowerSeries.coeff k (PowerSeries.C a * y ^ d)
    simp only [PowerSeries.coeff_C_mul]
    congr 1
    induction d generalizing k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega), hxy p.2 (by omega)]

/-- Exact Taylor step for polynomial evaluation on formal power series:
    if `x` and `y` agree on degrees `≤ n` and `coeff (n + 1) y = 0`, then
      `coeff (n + 1) (P.aeval x) = coeff (n + 1) (P.aeval y) + P'(x_0) * coeff (n + 1) x`. -/
theorem coeff_aeval_step (P : Polynomial ℂ) {x y : PowerSeries ℂ} {n : ℕ}
    (hxy : ∀ k ≤ n, PowerSeries.coeff k x = PowerSeries.coeff k y)
    (hy0 : PowerSeries.coeff (n + 1) y = 0) :
    PowerSeries.coeff (n + 1) (P.aeval x) =
      PowerSeries.coeff (n + 1) (P.aeval y) +
        P.derivative.eval (PowerSeries.coeff 0 x) * PowerSeries.coeff (n + 1) x := by
  have hxy0 : PowerSeries.coeff 0 x = PowerSeries.coeff 0 y := hxy 0 (Nat.zero_le n)
  have hpow_step : ∀ m : ℕ,
      PowerSeries.coeff (n + 1) (x ^ m) =
        PowerSeries.coeff (n + 1) (y ^ m) +
          (m : ℂ) * (PowerSeries.coeff 0 x) ^ (m - 1) * PowerSeries.coeff (n + 1) x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hsplit : ∀ f : ℕ × ℕ → ℂ,
          ∑ p ∈ Finset.antidiagonal (n + 1), f p =
            f (0, n + 1) + f (n + 1, 0) +
            ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0), f p := by
        intro f
        have hmem1 : (0, n + 1) ∈ Finset.antidiagonal (n + 1) := by simp
        have hmem2 : (n + 1, 0) ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1) := by simp
        rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2, ← add_assoc]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨i, j⟩
        simp only [Finset.mem_erase, Finset.mem_antidiagonal, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, hsum⟩
          refine ⟨hsum, ?_, ?_⟩
          · intro hi0; apply h2; exact Prod.ext hi0 (by omega)
          · intro hj0; apply h1; exact Prod.ext (by omega) hj0
        · rintro ⟨hsum, hi, hj⟩
          exact ⟨fun h => hj (Prod.mk.inj h).2, fun h => hi (Prod.mk.inj h).1, hsum⟩
      rw [hsplit, hsplit]
      have hmid :
          ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
            PowerSeries.coeff p.1 (x ^ m) * PowerSeries.coeff p.2 x =
          ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
            PowerSeries.coeff p.1 (y ^ m) * PowerSeries.coeff p.2 y := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        have hne := (Finset.mem_filter.mp hp).2
        have hp1 : p.1 ≤ n := by omega
        have hp2 : p.2 ≤ n := by omega
        have hpow_eq : PowerSeries.coeff p.1 (x ^ m) = PowerSeries.coeff p.1 (y ^ m) := by
          simpa [Polynomial.aeval_X_pow] using
            coeff_aeval_agree_le (X ^ m) hxy p.1 hp1
        rw [hpow_eq, hxy p.2 hp2]
      rw [hmid, hy0, mul_zero, zero_add, ih, coeff_zero_pow_ps, ← hxy0]
      cases m with
      | zero => simp; ring
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add]
    rw [hp, hq]; ring
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, derivative_monomial, eval_monomial]
    change PowerSeries.coeff (n + 1) (PowerSeries.C a * x ^ d) =
      PowerSeries.coeff (n + 1) (PowerSeries.C a * y ^ d) + _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hpow_step d]
    ring

/-- **Hensel Lifting in `PowerSeries ℂ`:**
    Given `P₀, P₁ : Polynomial ℂ` and a simple root `z₀` of `P₀` (`P₀(z₀) = 0`, `P₀'(z₀) ≠ 0`),
    there exists a formal power series `x : PowerSeries ℂ` with constant term `z₀` solving
      `P₀(x) + u · P₁(x) = 0` in `PowerSeries ℂ`. -/
theorem hensel_linear_lift (P₀ P₁ : Polynomial ℂ) (z₀ : ℂ)
    (h0 : P₀.eval z₀ = 0) (h0' : P₀.derivative.eval z₀ ≠ 0) :
    ∃ x : PowerSeries ℂ,
      PowerSeries.coeff 0 x = z₀ ∧
      P₀.aeval x + PowerSeries.X * P₁.aeval x = 0 := by
  let coeffFn : ℕ → ℂ := Nat.strongRec (fun n rec =>
    match n with
    | 0 => z₀
    | m + 1 =>
      -(PowerSeries.coeff (m + 1) (P₀.aeval (PowerSeries.mk fun k => if hk : k < m + 1 then rec k hk else 0)) +
        PowerSeries.coeff m (P₁.aeval (PowerSeries.mk fun k => if hk : k < m + 1 then rec k hk else 0))) /
        P₀.derivative.eval z₀)
  let x : PowerSeries ℂ := PowerSeries.mk coeffFn
  have hx0 : PowerSeries.coeff 0 x = z₀ := by
    rw [PowerSeries.coeff_mk]
    dsimp only [coeffFn]
    rw [Nat.strongRec_eq]
  have hx_succ : ∀ m : ℕ,
      PowerSeries.coeff (m + 1) x =
        -(PowerSeries.coeff (m + 1) (P₀.aeval (psTrunc (m + 1) x)) +
          PowerSeries.coeff m (P₁.aeval (psTrunc (m + 1) x))) /
          P₀.derivative.eval z₀ := by
    intro m
    rw [PowerSeries.coeff_mk]
    dsimp only [coeffFn]
    rw [Nat.strongRec_eq]
    have hy_eq : (PowerSeries.mk fun k => if hk : k < m + 1 then coeffFn k else 0) =
        psTrunc (m + 1) x := by
      ext k
      rw [PowerSeries.coeff_mk, coeff_psTrunc, PowerSeries.coeff_mk]
      split_ifs <;> rfl
    exact congrArg (fun y => -(PowerSeries.coeff (m + 1) (P₀.aeval y) +
      PowerSeries.coeff m (P₁.aeval y)) / P₀.derivative.eval z₀) hy_eq
  refine ⟨x, hx0, ?_⟩
  ext n
  rw [map_zero]
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero, coeff_zero_aeval_ps, hx0, h0]
  | succ m =>
    rw [map_add, PowerSeries.coeff_succ_X_mul]
    have hxy : ∀ k ≤ m, PowerSeries.coeff k x = PowerSeries.coeff k (psTrunc (m + 1) x) := by
      intro k hk; rw [coeff_psTrunc, if_pos (by omega)]
    have hy0 : PowerSeries.coeff (m + 1) (psTrunc (m + 1) x) = 0 := by
      rw [coeff_psTrunc, if_neg (by omega)]
    rw [coeff_aeval_step P₀ hxy hy0, coeff_aeval_agree_le P₁ hxy m le_rfl, hx0, hx_succ m]
    field_simp [h0']
    ring

/-- Lifting all 4 distinct simple roots of a degree-4 family `P₀(X) + u · P₁(X)` in `(ℂ⟦X⟧)[Y]`
    yields an exact factorization `P₀(Y) + u · P₁(Y) = C (ℓ₀ + u ℓ₁) * ∏_{i < 4} (Y - C (x_i(u)))`. -/
theorem hensel_quartic_factor (P₀ P₁ : Polynomial ℂ) (ℓ₀ ℓ₁ : ℂ) (r : Fin 4 → ℂ)
    (hr_inj : Function.Injective r)
    (hP₀_fac : P₀ = C ℓ₀ * ∏ i : Fin 4, (X - C (r i)))
    (hℓ₀ : ℓ₀ ≠ 0)
    (hP₁_deg : P₁.natDegree ≤ 4)
    (hP₁_c4 : P₁.coeff 4 = ℓ₁) :
    ∃ x : Fin 4 → PowerSeries ℂ,
      (∀ i, PowerSeries.coeff 0 (x i) = r i) ∧
      (P₀.map (PowerSeries.C (R := ℂ)) + C PowerSeries.X * P₁.map (PowerSeries.C (R := ℂ))) =
        C (PowerSeries.C ℓ₀ + PowerSeries.C ℓ₁ * PowerSeries.X) *
          ∏ i : Fin 4, (X - C (x i)) := by
  have hroot : ∀ i, P₀.eval (r i) = 0 := fun i => by
    rw [hP₀_fac, eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have hderiv : ∀ i, P₀.derivative.eval (r i) ≠ 0 := by
    intro i
    rw [hP₀_fac, Fin.prod_univ_four]
    have hne : ∀ a b : Fin 4, a ≠ b → r a - r b ≠ 0 := fun a b h heq => h (hr_inj (sub_eq_zero.mp heq))
    have hval : ∀ i : Fin 4,
        (C ℓ₀ * ((X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)))).derivative.eval (r i) =
          ℓ₀ * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
      intro i
      match i with
      | 0 => rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]; simp [derivative_mul, derivative_sub]; left; ring
      | 1 => rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide]; simp [derivative_mul, derivative_sub]; left; ring
      | 2 => rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide]; simp [derivative_mul, derivative_sub]; left; ring
      | 3 => rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]; simp [derivative_mul, derivative_sub]; left; ring
    rw [hval i]
    exact mul_ne_zero hℓ₀ (Finset.prod_ne_zero_iff.mpr fun j hj => hne i j (Finset.mem_erase.mp hj).1.symm)
  choose x hx0 hxeq using fun i => hensel_linear_lift P₀ P₁ (r i) (hroot i) (hderiv i)
  refine ⟨x, hx0, ?_⟩
  let F : Polynomial (PowerSeries ℂ) :=
    P₀.map (PowerSeries.C (R := ℂ)) + C PowerSeries.X * P₁.map (PowerSeries.C (R := ℂ))
  have hF_root : ∀ i : Fin 4, F.eval (x i) = 0 := by
    intro i
    simp only [F, eval_add, eval_mul, eval_C, Polynomial.eval_map]
    exact hxeq i
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun i j => IsCoprime (X - C (x i)) (X - C (x j))) := by
    intro i _ j _ hij
    have hunit : IsUnit (x j - x i) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        map_sub, hx0 j, hx0 i, isUnit_iff_ne_zero]
      exact sub_ne_zero.mpr fun h => hij (hr_inj h).symm
    obtain ⟨u, hu⟩ := hunit
    refine ⟨C ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ), -C ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ), ?_⟩
    calc C ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * (X - C (x i)) +
          (-C ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) * (X - C (x j))
        = C ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * C (x j - x i) := by simp only [map_sub]; ring
      _ = C (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * (u : PowerSeries ℂ)) := by rw [← map_mul, hu]
      _ = 1 := by rw [Units.inv_mul, map_one]
  have hdvd : (∏ i : Fin 4, (X - C (x i))) ∣ F :=
    Finset.prod_dvd_of_coprime hpair (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hF_root i))
  obtain ⟨Q, hQ⟩ := hdvd
  let G : Polynomial (PowerSeries ℂ) := ∏ i : Fin 4, (X - C (x i))
  have hG_monic : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hG_deg : G.natDegree = 4 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hF_deg_le : F.natDegree ≤ 4 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_map_le ?_
      rw [hP₀_fac]
      have hdeg0 : (∏ i : Fin 4, (X - C (r i))).natDegree = 4 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
        simp
      exact le_trans (natDegree_C_mul_le _ _) (by rw [hdeg0])
    · exact le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_map_le hP₁_deg)
  have hQ_deg0 : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have h1 : F.natDegree = G.natDegree + Q.natDegree := by
        rw [hQ, hG_monic.natDegree_mul' hQ0]
      omega
  have hQ_const : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
  have hF_c4 : F.coeff 4 = PowerSeries.C ℓ₀ + PowerSeries.C ℓ₁ * PowerSeries.X := by
    have hP₀_c4 : P₀.coeff 4 = ℓ₀ := by
      let G0 : Polynomial ℂ := ∏ i : Fin 4, (X - C (r i))
      have hm : G0.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
      have hd : G0.natDegree = 4 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]; simp
      have hc4 : G0.coeff 4 = 1 := by rw [← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
      rw [hP₀_fac]
      change (C ℓ₀ * G0).coeff 4 = ℓ₀
      rw [coeff_C_mul, hc4, mul_one]
    simp only [F, coeff_add, coeff_C_mul, coeff_map, hP₀_c4, hP₁_c4]
    ring
  have hQ0_eq : Q.coeff 0 = F.coeff 4 := by
    have hG4 : G.coeff 4 = 1 := by rw [← hG_deg, ← Polynomial.leadingCoeff, hG_monic.leadingCoeff]
    have hF4 : F.coeff 4 = Q.coeff 0 := by
      calc F.coeff 4 = (G * C (Q.coeff 0)).coeff 4 := by rw [hQ, ← hQ_const]
        _ = G.coeff 4 * Q.coeff 0 := Polynomial.coeff_mul_C _ _ _
        _ = Q.coeff 0 := by rw [hG4, one_mul]
    exact hF4.symm
  change F = C (PowerSeries.C ℓ₀ + PowerSeries.C ℓ₁ * PowerSeries.X) * G
  rw [hQ, hQ_const, hQ0_eq, hF_c4, mul_comm]

/-! ### 5. Section 3.1: Boolean-Layer Identity (Lemma 3.1) -/

/-- Hamming weight of a Boolean mask `y : Fin m → Bool`. -/
def maskWeight {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => y i = true)).card

/-- **Lemma 3.1 (Boolean-Layer Identity — monomial form):**
    For `1 ≤ a ≤ m` and any `S : Finset (Fin m)` with `S.card ≤ m - a`,
      `∑_{y : |y| ≥ a} (-1)^{|y| - a} * choose (|y| - 1) (a - 1) * (∏ i ∈ S, if y i then 1 else 0)
        = if S = ∅ then 1 else 0`. -/
theorem boolean_layer_monomial {m a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m)
    (S : Finset (Fin m)) (hS : S.card ≤ m - a) :
    ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y),
      ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ) *
        if ∀ i ∈ S, y i = true then 1 else 0) =
      if S = ∅ then 1 else 0 := by
  classical
  have hbinom_int : ∀ (s : ℕ), s ≤ m - a →
      ∑ r ∈ Finset.range (m - a + 1),
        (-1 : ℤ) ^ r * (Nat.choose (r + a - 1) (a - 1) : ℤ) *
          (Nat.choose (m - s) (m - a - r) : ℤ) =
        if s = 0 then 1 else 0 := by
    intro s hs
    let invPow : ℕ → PowerSeries ℤ := fun k =>
      if k = 0 then 1
      else PowerSeries.mk fun r => (-1 : ℤ) ^ r * (Nat.choose (r + k - 1) (k - 1) : ℤ)
    have hinv_step : ∀ k : ℕ, (1 + PowerSeries.X) * invPow (k + 1) = invPow k := by
      intro k
      ext r
      rw [add_mul, one_mul, map_add]
      cases k with
      | zero =>
        cases r with
        | zero => simp [invPow]
        | succ r =>
          simp only [invPow, ↓reduceIte,
            PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, Nat.add_sub_cancel,
            Nat.choose_zero_right, Nat.cast_one, mul_one, PowerSeries.coeff_one,
            Nat.succ_ne_zero]
          rw [pow_succ]; ring
      | succ k =>
        cases r with
        | zero => simp [invPow]
        | succ r =>
          simp only [invPow, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
          have h1 : r + 1 + (k + 2) - 1 = (r + k + 1) + 1 := by omega
          have h2 : r + (k + 2) - 1 = r + k + 1 := by omega
          have h3 : r + 1 + (k + 1) - 1 = r + k + 1 := by omega
          have hk1 : k + 2 - 1 = k + 1 := by omega
          have hk0 : k + 1 - 1 = k := by omega
          rw [h1, h2, h3, hk1, hk0, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
    have hinv_mul : ∀ k : ℕ, (1 + PowerSeries.X) ^ k * invPow k = 1 := by
      intro k
      induction k with
      | zero => simp [invPow]
      | succ k ih =>
        rw [pow_succ, mul_assoc, hinv_step k, ih]
    have hmain : (1 + PowerSeries.X) ^ (m - s) * invPow a = (1 + PowerSeries.X) ^ (m - a - s) := by
      have hexp : m - s = (m - a - s) + a := by omega
      rw [hexp, pow_add, mul_assoc, hinv_mul a, mul_one]
    have hcoeff_pow : ∀ (d j : ℕ),
        PowerSeries.coeff j ((1 + PowerSeries.X : PowerSeries ℤ) ^ d) = (Nat.choose d j : ℤ) := by
      intro d j
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one, map_sum]
      have hterm : ∀ k ∈ Finset.range (d + 1),
          PowerSeries.coeff j (PowerSeries.X ^ k * (Nat.choose d k : PowerSeries ℤ)) =
            if j = k then (Nat.choose d k : ℤ) else 0 := by
        intro k _
        rw [mul_comm, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hjd : j ≤ d
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : k < d + 1 := Finset.mem_range.mp hk
        simp [show j ≠ k by omega]
    have hstep := congrArg (PowerSeries.coeff (m - a)) hmain
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hstep
    rw [hcoeff_pow (m - a - s) (m - a)] at hstep
    have hlhs :
        ∑ r ∈ Finset.range (m - a + 1),
          PowerSeries.coeff (m - a - r) ((1 + PowerSeries.X : PowerSeries ℤ) ^ (m - s)) *
          PowerSeries.coeff r (invPow a) =
        ∑ r ∈ Finset.range (m - a + 1),
          (-1 : ℤ) ^ r * (Nat.choose (r + a - 1) (a - 1) : ℤ) *
          (Nat.choose (m - s) (m - a - r) : ℤ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcoeff_pow (m - s) (m - a - r)]
      simp only [invPow, show a ≠ 0 by omega, ↓reduceIte, PowerSeries.coeff_mk]
      ring
    have hrev :
        ∑ k ∈ Finset.range (m - a + 1),
          PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℤ) ^ (m - s)) *
          PowerSeries.coeff (m - a - k) (invPow a) =
        ∑ r ∈ Finset.range (m - a + 1),
          PowerSeries.coeff (m - a - r) ((1 + PowerSeries.X : PowerSeries ℤ) ^ (m - s)) *
          PowerSeries.coeff r (invPow a) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ m - a := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle]
    rw [hrev, hlhs] at hstep
    rw [hstep]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rw [if_neg hs0, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hgroup :
      ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y),
        ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ) *
          if ∀ i ∈ S, y i = true then 1 else 0) =
      ∑ r ∈ Finset.range (m - a + 1),
        (-1 : ℂ) ^ r * (Nat.choose (r + a - 1) (a - 1) : ℂ) *
          ((Finset.univ.filter (fun y : Fin m → Bool =>
            maskWeight y = a + r ∧ ∀ i ∈ S, y i = true)).card : ℂ) := by
    have hpart :
        (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y) =
        (Finset.range (m - a + 1)).biUnion (fun r =>
          Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = a + r)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro h
        have hle : maskWeight y ≤ m := by
          simpa [maskWeight] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => y i = true))
        exact ⟨maskWeight y - a, by omega, by omega⟩
      · rintro ⟨r, _, hr⟩; omega
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = a + r),
          (-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ) *
            (if ∀ i ∈ S, y i = true then 1 else 0) =
          if ∀ i ∈ S, y i = true then
            (-1 : ℂ) ^ r * (Nat.choose (r + a - 1) (a - 1) : ℂ)
          else 0 := by
        intro y hy
        have hw : maskWeight y = a + r := (Finset.mem_filter.mp hy).2
        rw [hw, Nat.add_sub_cancel_left, show a + r - 1 = r + a - 1 by omega]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hf_eq :
          (Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = a + r)).filter
            (fun y => ∀ i ∈ S, y i = true) =
          Finset.univ.filter (fun y : Fin m → Bool => maskWeight y = a + r ∧ ∀ i ∈ S, y i = true) := by
        ext y; simp
      rw [hf_eq]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
  have hcount : ∀ r ∈ Finset.range (m - a + 1),
      (Finset.univ.filter (fun y : Fin m → Bool =>
        maskWeight y = a + r ∧ ∀ i ∈ S, y i = true)).card =
      Nat.choose (m - S.card) (m - a - r) := by
    intro r hr
    have hr_le : r ≤ m - a := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    let Z : Finset (Finset (Fin m)) := (Sᶜ).powersetCard (m - a - r)
    have hcardZ : Z.card = Nat.choose (m - S.card) (m - a - r) := by
      simp [Z, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    rw [← hcardZ]
    refine Finset.card_bij (fun y _ => Finset.univ.filter (fun i : Fin m => y i = false)) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hw, hStrue⟩ := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hfalse : y i = false := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_compl]
        intro hiS
        have htrue := hStrue i hiS
        rw [htrue] at hfalse; cases hfalse
      · have hsplit := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (p := fun i => y i = true)
        have heq_f : Finset.univ.filter (fun i : Fin m => ¬ y i = true) =
            Finset.univ.filter (fun i : Fin m => y i = false) := by
          ext i; simp [Bool.not_eq_true]
        rw [heq_f, Finset.card_univ, Fintype.card_fin] at hsplit
        change maskWeight y + (Finset.univ.filter (fun i : Fin m => y i = false)).card = m at hsplit
        dsimp only
        omega
    · intro y₁ _ y₂ _ heq
      funext i
      have hiff : y₁ i = false ↔ y₂ i = false := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      let y : Fin m → Bool := fun i => decide (i ∉ T)
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · have htrue_eq : Finset.univ.filter (fun i : Fin m => y i = true) = Tᶜ := by
          ext i; simp [y]
        have hTle : T.card ≤ m := by
          have := Finset.card_le_univ T; simpa using this
        have hTcard : T.card = m - a - r := hT.2
        rw [maskWeight, htrue_eq, Finset.card_compl, Fintype.card_fin, hTcard]
        omega
      · intro i hiS
        have hi_notT : i ∉ T := fun hiT => (Finset.mem_compl.mp (hT.1 hiT)) hiS
        simp [y, hi_notT]
      · ext i; simp [y]
  rw [hgroup]
  have hcast :
      ∑ r ∈ Finset.range (m - a + 1),
        (-1 : ℂ) ^ r * (Nat.choose (r + a - 1) (a - 1) : ℂ) *
          ((Finset.univ.filter (fun y : Fin m → Bool =>
            maskWeight y = a + r ∧ ∀ i ∈ S, y i = true)).card : ℂ) =
      ((∑ r ∈ Finset.range (m - a + 1),
        (-1 : ℤ) ^ r * (Nat.choose (r + a - 1) (a - 1) : ℤ) *
          (Nat.choose (m - S.card) (m - a - r) : ℤ) : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hcount r hr]
  rw [hcast, hbinom_int S.card hS]
  by_cases hSe : S = ∅
  · subst hSe; simp
  · have hSc : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
    simp [hSe, hSc]

/-- **Lemma 3.1 (Boolean-Layer Identity — general polynomial-in-`y` form):** -/
theorem boolean_layer_of_monomial_sum {m a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m)
    {ι : Type*} (I : Finset ι) (c : ι → ℂ) (S : ι → Finset (Fin m))
    (hS : ∀ k ∈ I, (S k).card ≤ m - a) :
    ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y),
      ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ) *
        ∑ k ∈ I, c k * if ∀ i ∈ S k, y i = true then 1 else 0) =
      ∑ k ∈ I, c k * if S k = ∅ then 1 else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 :
      ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y),
        (-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ) *
          (c k * if ∀ i ∈ S k, y i = true then 1 else 0) =
      c k * ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y),
        (-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ) *
          (if ∀ i ∈ S k, y i = true then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, boolean_layer_monomial ha ham (S k) (hS k hk)]

/-! ### 6. Section 3.2–3.3: Fiberwise Common `D_N`-List & Deterministic Rank Bound -/

/-- Fiberwise tensor product along a partition bijection `e : Fin N ≃ Σ c : ι, Fin (sz c)`. -/
noncomputable def fiberProd {N : ℕ} {ι : Type*} [Fintype ι] {sz : ι → ℕ}
    (e : Fin N ≃ Σ c : ι, Fin (sz c))
    (f : ∀ c : ι, Fin (3 ^ sz c) → ℂ) : Fin (3 ^ N) → ℂ :=
  fun idx => ∏ c : ι, f c ((digitsP 3 (sz c)).symm (fun k => digitsP 3 N idx (e.symm ⟨c, k⟩)))

theorem fiberProd_isD4Prod {N : ℕ} {ι : Type*} [Fintype ι] {sz : ι → ℕ}
    (e : Fin N ≃ Σ c : ι, Fin (sz c))
    (f : ∀ c : ι, Fin (3 ^ sz c) → ℂ)
    (hf : ∀ c : ι, IsD4Prod (f c)) :
    IsD4Prod (fiberProd e f) := by
  choose d hd using hf
  refine ⟨fun p => d (e p).1 (e p).2, ?_⟩
  funext idx
  simp only [fiberProd, d4Vec]
  simp_rw [hd, d4Vec, Equiv.apply_symm_apply]
  rw [← Fintype.prod_sigma (f := fun s : Σ c : ι, Fin (sz c) => d1Vec (d s.1 s.2) (digitsP 3 N idx (e.symm s)))]
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun p _ => by simp

theorem fiberProd_mem_span {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {sz : ι → ℕ}
    (e : Fin N ≃ Σ c : ι, Fin (sz c))
    (L : ∀ c : ι, Finset (Fin (3 ^ sz c) → ℂ))
    (v : ∀ c : ι, Fin (3 ^ sz c) → ℂ)
    (hv : ∀ c : ι, v c ∈ Submodule.span ℂ (↑(L c) : Set (Fin (3 ^ sz c) → ℂ))) :
    fiberProd e v ∈ Submodule.span ℂ
      (↑((Fintype.piFinset L).image (fiberProd e)) : Set (Fin (3 ^ N) → ℂ)) := by
  classical
  have hex : ∀ c : ι, ∃ α : (Fin (3 ^ sz c) → ℂ) → ℂ,
      v c = ∑ σ ∈ L c, α σ • σ := by
    intro c
    have hvc := hv c
    rw [Finsupp.mem_span_iff_linearCombination] at hvc
    obtain ⟨lc, hlc⟩ := hvc
    refine ⟨fun σ => if h : σ ∈ L c then lc ⟨σ, h⟩ else 0, ?_⟩
    rw [← hlc, Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : lc.support ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.sum_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])]
    rw [← Finset.sum_coe_sort (L c)]
    refine Finset.sum_congr rfl fun ⟨σ, hσ⟩ _ => by
      simp [Finset.mem_coe.mp hσ]
  choose α hα using hex
  have hexp : fiberProd e v =
      ∑ g ∈ Fintype.piFinset L, (∏ c : ι, α c (g c)) • fiberProd e g := by
    funext idx
    simp only [fiberProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hprod : ∏ c : ι, v c ((digitsP 3 (sz c)).symm (fun k => digitsP 3 N idx (e.symm ⟨c, k⟩))) =
        ∏ c : ι, ∑ σ ∈ L c, α c σ * σ ((digitsP 3 (sz c)).symm (fun k => digitsP 3 N idx (e.symm ⟨c, k⟩))) := by
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [hα c, Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul]
    rw [hprod, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hexp]
  exact Submodule.sum_mem _ fun g hg =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg)))

/-- Deterministic slot assignment at both nodes `t₀ ∈ {0, 1}` (representing `t = 1, 2`)
    and both registers `r ∈ {0, 1}` across `M = 4 U` sites per register, with arity capped
    at `K_max`. -/
structure SlotAssign (m U K_max : ℕ) where
  slots : Fin 2 → Fin 2 → Fin (4 * U) → List (Fin m)
  arity_le : ∀ t₀ r i, (slots t₀ r i).length ≤ K_max

/-- Number of bits in slot list `L` set to `true` by mask `y`. -/
def slotHits {m : ℕ} (L : List (Fin m)) (y : Fin m → Bool) : ℕ :=
  L.countP (fun b => y b)

theorem slotHits_le_length {m : ℕ} (L : List (Fin m)) (y : Fin m → Bool) :
    slotHits L y ≤ L.length := List.countP_le_length

/-- Stabilizer register index at node `t₀` (`t₀ = 0` → reg `0`; `t₀ = 1` → reg `1`). -/
def stabReg (t₀ : Fin 2) : Fin 2 := t₀

/-- Norrell register index at node `t₀` (`t₀ = 0` → reg `1`; `t₀ = 1` → reg `0`). -/
def norReg (t₀ : Fin 2) : Fin 2 := 1 - t₀

/-- Pinned Stabilizer count `f_S(t₀, y)` (sites with exact hit count `1`). -/
def SlotAssign.fS {m U K_max : ℕ} (sa : SlotAssign m U K_max)
    (t₀ : Fin 2) (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin (4 * U) => slotHits (sa.slots t₀ (stabReg t₀) i) y = 1)).card

/-- Pinned Norrell count `f_N(t₀, y)` (sites with exact hit count `1`). -/
def SlotAssign.fN {m U K_max : ℕ} (sa : SlotAssign m U K_max)
    (t₀ : Fin 2) (y : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin (4 * U) => slotHits (sa.slots t₀ (norReg t₀) i) y = 1)).card

/-- Moving-group size `n_{r, h}(t₀, y)` for register `r` and hit count `h : Fin (K_max + 1)`. -/
def SlotAssign.nGroup {m U K_max : ℕ} (sa : SlotAssign m U K_max)
    (t₀ : Fin 2) (y : Fin m → Bool) (r : Fin 2) (h : Fin (K_max + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin (4 * U) => slotHits (sa.slots t₀ r i) y = h.val)).card

theorem SlotAssign.sum_groups {m U K_max : ℕ} (sa : SlotAssign m U K_max)
    (t₀ : Fin 2) (y : Fin m → Bool) :
    ∑ r : Fin 2, ∑ h : Fin (K_max + 1), sa.nGroup t₀ y r h = 8 * U := by
  classical
  have hreg : ∀ r : Fin 2, ∑ h : Fin (K_max + 1), sa.nGroup t₀ y r h = 4 * U := by
    intro r
    unfold SlotAssign.nGroup
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ : Finset (Fin (K_max + 1))).biUnion
          (fun h => Finset.univ.filter (fun i : Fin (4 * U) => slotHits (sa.slots t₀ r i) y = h.val)) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        have hlt : slotHits (sa.slots t₀ r i) y < K_max + 1 :=
          Nat.lt_succ_of_le (le_trans (slotHits_le_length _ _) (sa.arity_le t₀ r i))
        exact ⟨⟨slotHits (sa.slots t₀ r i) y, hlt⟩, rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have e1 := (Finset.mem_filter.mp hi1).2
      have e2 := (Finset.mem_filter.mp hi2).2
      exact hne (Fin.ext (e1.symm.trans e2))
  rw [Fin.sum_univ_two, hreg 0, hreg 1]
  omega

/-- Every Taylor coefficient `[u^q]` of a parity-even power-series tensor power lies in `SymVPlus d`. -/
theorem coeff_vPlus_powerSeries_pow_mem_SymVPlus {d : ℕ}
    (D_ps E_ps : PowerSeries ℂ) (q : ℕ) :
    (fun idx : Fin (3 ^ d) =>
      PowerSeries.coeff q
        (∏ i : Fin d, if digitsP 3 d idx i = 0 then D_ps else E_ps)) ∈ SymVPlus d := by
  classical
  have heq : (fun idx : Fin (3 ^ d) =>
      PowerSeries.coeff q (∏ i : Fin d, if digitsP 3 d idx i = 0 then D_ps else E_ps)) =
      fun idx : Fin (3 ^ d) =>
        PowerSeries.coeff q (D_ps ^ countZeros (digitsP 3 d idx) * E_ps ^ (d - countZeros (digitsP 3 d idx))) := by
    funext idx
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (p := fun i => digitsP 3 d idx i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hcomp
    unfold countZeros
    congr 2
    omega
  rw [heq]
  exact mem_SymVPlus_of_countZeros (fun a => PowerSeries.coeff q (D_ps ^ a * E_ps ^ (d - a)))

/-- Cauchy product expansion of `coeff q (w * ∏ c : ι, F c)`. -/
theorem coeff_mul_prod_powerSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PowerSeries ℂ) (F : ι → PowerSeries ℂ) (q : ℕ) :
    PowerSeries.coeff q (w * ∏ c : ι, F c) =
      ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × (ι → Fin (q + 1)))).filter
        (fun p => p.1.val + ∑ c : ι, (p.2 c).val = q),
        PowerSeries.coeff p.1.val w * ∏ c : ι, PowerSeries.coeff (p.2 c).val (F c) := by
  have hprod : ∀ (s : Finset ι) (n : ℕ),
      PowerSeries.coeff n (∏ c ∈ s, F c) =
        ∑ f ∈ (Finset.univ : Finset (ι → Fin (n + 1))).filter
          (fun f => (∀ c ∉ s, (f c).val = 0) ∧ ∑ c ∈ s, (f c).val = n),
          ∏ c ∈ s, PowerSeries.coeff (f c).val (F c) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n
      simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
      by_cases hn : n = 0
      · subst hn
        rw [if_pos rfl]
        have hsing : (Finset.univ : Finset (ι → Fin 1)).filter
            (fun f => (∀ c ∉ (∅ : Finset ι), (f c).val = 0) ∧ (0 : ℕ) = 0) =
            {fun _ => ⟨0, by omega⟩} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
            forall_const, and_true, true_and, Finset.mem_singleton]
          constructor
          · intro h; funext c; exact Fin.ext (h c)
          · intro h c; rw [h]
        change (1 : ℂ) = ∑ _f ∈ (Finset.univ : Finset (ι → Fin 1)).filter
          (fun f => (∀ c ∉ (∅ : Finset ι), (f c).val = 0) ∧ (0 : ℕ) = 0), 1
        rw [hsing]; simp
      · rw [if_neg hn]
        have hempty : (Finset.univ : Finset (ι → Fin (n + 1))).filter
            (fun f => (∀ c ∉ (∅ : Finset ι), (f c).val = 0) ∧ (0 : ℕ) = n) = ∅ := by
          ext f; simp [Ne.symm hn]
        change (0 : ℂ) = ∑ _f ∈ (Finset.univ : Finset (ι → Fin (n + 1))).filter
          (fun f => (∀ c ∉ (∅ : Finset ι), (f c).val = 0) ∧ (0 : ℕ) = n), 1
        rw [hempty]; simp
    | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (F a) * PowerSeries.coeff (n - k) (∏ c ∈ s, F c) =
          ∑ f ∈ (Finset.univ : Finset (ι → Fin (n + 1))).filter
            (fun f => (f a).val = k ∧ (∀ c ∉ insert a s, (f c).val = 0) ∧
              ∑ c ∈ insert a s, (f c).val = n),
            ∏ c ∈ insert a s, PowerSeries.coeff (f c).val (F c) := by
        intro k hk
        have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [ih (n - k), Finset.mul_sum]
        refine Finset.sum_bij (fun g _ c => if c = a then ⟨k, by omega⟩ else ⟨(g c).val, by omega⟩)
          ?_ ?_ ?_ ?_
        · intro g hg
          obtain ⟨hzero, hsum⟩ := (Finset.mem_filter.mp hg).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · simp
          · intro c hc
            have hca : c ≠ a := fun h => hc (h ▸ Finset.mem_insert_self a s)
            have hcs : c ∉ s := fun h => hc (Finset.mem_insert_of_mem h)
            simp [hca, hzero c hcs]
          · rw [Finset.sum_insert ha]
            simp only [↓reduceIte]
            have hsum_s : ∑ c ∈ s, (if c = a then (⟨k, by omega⟩ : Fin (n + 1)) else ⟨(g c).val, by omega⟩).val =
                ∑ c ∈ s, (g c).val := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have hca : c ≠ a := fun h => ha (h ▸ hc)
              simp [hca]
            rw [hsum_s, hsum]; omega
        · intro g₁ hg₁ g₂ hg₂ heq
          have hz1 := (Finset.mem_filter.mp hg₁).2.1
          have hz2 := (Finset.mem_filter.mp hg₂).2.1
          funext c
          by_cases hca : c = a
          · subst hca; exact Fin.ext ((hz1 c ha).trans (hz2 c ha).symm)
          · have hc := congrArg Fin.val (congrFun heq c)
            simp only [hca, ↓reduceIte] at hc
            exact Fin.ext hc
        · intro f hf
          obtain ⟨hfa, hzero, hsum⟩ := (Finset.mem_filter.mp hf).2
          rw [Finset.sum_insert ha, hfa] at hsum
          have hle_s : ∀ c, (if c ∈ s then (f c).val else 0) ≤ n - k := by
            intro c
            by_cases hcs : c ∈ s
            · simp only [hcs, ↓reduceIte]
              have h1 : (f c).val ≤ ∑ x ∈ s, (f x).val :=
                Finset.single_le_sum (f := fun x => (f x).val) (fun _ _ => Nat.zero_le _) hcs
              omega
            · simp [hcs]
          let g : ι → Fin (n - k + 1) := fun c => ⟨if c ∈ s then (f c).val else 0, Nat.lt_succ_of_le (hle_s c)⟩
          refine ⟨g, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun c hc => by simp [g, hc], ?_⟩
            have hgs : ∑ c ∈ s, (g c).val = ∑ c ∈ s, (f c).val :=
              Finset.sum_congr rfl fun c hc => by simp [g, hc]
            rw [hgs]; omega
          · funext c
            by_cases hca : c = a
            · subst hca; simp [Fin.ext_iff, hfa]
            · by_cases hcs : c ∈ s
              · simp [g, hca, hcs]
              · have hc0 : (f c).val = 0 := hzero c (by simp [hca, hcs])
                simp [g, hca, hcs, Fin.ext_iff, hc0]
        · intro g _
          rw [Finset.prod_insert ha]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun c hc => ?_
          have hca : c ≠ a := fun h => ha (h ▸ hc)
          simp [hca]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, _, rfl, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨(f a).val, (f a).isLt, rfl, h1, h2⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        have e1 := (Finset.mem_filter.mp hf1).2.1
        have e2 := (Finset.mem_filter.mp hf2).2.1
        omega
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hstep : ∀ k ∈ Finset.range (q + 1),
      PowerSeries.coeff k w * PowerSeries.coeff (q - k) (∏ c : ι, F c) =
      ∑ p ∈ ((Finset.univ : Finset (Fin (q + 1) × (ι → Fin (q + 1)))).filter
        (fun p => p.1.val = k ∧ p.1.val + ∑ c : ι, (p.2 c).val = q)),
        PowerSeries.coeff p.1.val w * ∏ c : ι, PowerSeries.coeff (p.2 c).val (F c) := by
    intro k hk
    have hk_le : k ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [hprod Finset.univ (q - k), Finset.mul_sum]
    refine Finset.sum_bij (fun g _ => (⟨k, by omega⟩, fun c => ⟨(g c).val, by omega⟩)) ?_ ?_ ?_ ?_
    · intro g hg
      have hsum := (Finset.mem_filter.mp hg).2.2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, by dsimp only; rw [hsum]; omega⟩
    · intro g₁ _ g₂ _ heq
      have h2 := (Prod.mk.inj heq).2
      funext c
      exact Fin.ext (by simpa using congrArg Fin.val (congrFun h2 c))
    · intro p hp
      obtain ⟨hp1, hsum⟩ := (Finset.mem_filter.mp hp).2
      have hle : ∀ c : ι, (p.2 c).val ≤ q - k := fun c => by
        have h1 : (p.2 c).val ≤ ∑ x : ι, (p.2 x).val :=
          Finset.single_le_sum (f := fun x => (p.2 x).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        omega
      refine ⟨fun c => ⟨(p.2 c).val, Nat.lt_succ_of_le (hle c)⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, not_true_eq_false,
          IsEmpty.forall_iff, implies_true, true_and]
        omega
      · exact Prod.ext (Fin.ext hp1.symm) rfl
    · intro g _; rfl
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, _, _, h⟩; exact h
    · intro h; exact ⟨p.1.val, p.1.isLt, rfl, h⟩
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have e1 := (Finset.mem_filter.mp hp1).2.1
    have e2 := (Finset.mem_filter.mp hp2).2.1
    omega

/-- Auxiliary: degree bound for masked site power series (Lemma 3.2). -/
theorem masked_prod_coeff_degree_le {m n : ℕ}
    (slots : Fin n → List (Fin m))
    (w : PowerSeries ℂ) (v₀ : Fin n → ℂ) (d : Fin n → PowerSeries ℂ)
    (hd0 : ∀ i, PowerSeries.coeff 0 (d i) = 0)
    (q : ℕ) :
    ∃ (I : Finset ℕ) (c : ℕ → ℂ) (S : ℕ → Finset (Fin m)),
      (∀ k ∈ I, (S k).card ≤ q) ∧
      ∀ y : Fin m → Bool,
        PowerSeries.coeff q
          (w * ∏ i : Fin n, (PowerSeries.C (v₀ i) +
            PowerSeries.C (1 - (slotHits (slots i) y : ℂ)) * d i)) =
          ∑ k ∈ I, c k * if ∀ b ∈ S k, y b = true then 1 else 0 := by
  classical
  have hcomb : ∀ (T : Finset (Fin n)) (r : ℕ),
      ∃ (I : Finset ℕ) (c : ℕ → ℂ) (S : ℕ → Finset (Fin m)),
        (∀ k ∈ I, (S k).card ≤ r) ∧
        ∀ y : Fin m → Bool,
          PowerSeries.coeff r
            (∏ i ∈ T, (PowerSeries.C (v₀ i) +
              PowerSeries.C (1 - (slotHits (slots i) y : ℂ)) * d i)) =
            ∑ k ∈ I, c k * if ∀ b ∈ S k, y b = true then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro r
      refine ⟨{0}, fun _ => if r = 0 then 1 else 0, fun _ => ∅, fun _ _ => by simp, fun y => ?_⟩
      simp [PowerSeries.coeff_one]
    | insert a T ha ih =>
      intro r
      choose I_sub c_sub S_sub hdeg_sub heq_sub using fun j : Fin (r + 1) => ih (r - j.val)
      let fA_len (j : Fin (r + 1)) : ℕ := if j.val = 0 then 1 else (slots a).length + 1
      let fA_c (j : Fin (r + 1)) (idx : ℕ) : ℂ :=
        if j.val = 0 then v₀ a
        else if idx = 0 then PowerSeries.coeff j.val (d a)
        else -PowerSeries.coeff j.val (d a)
      let fA_S (j : Fin (r + 1)) (idx : ℕ) : Finset (Fin m) :=
        if j.val = 0 then ∅
        else if idx = 0 then ∅
        else if hlt : idx - 1 < (slots a).length then {(slots a)[idx - 1]'hlt} else ∅
      have hfA_deg : ∀ j idx, (fA_S j idx).card ≤ if j.val = 0 then 0 else 1 := by
        intro j idx
        dsimp only [fA_S]
        split_ifs <;> simp
      have hfA_eq : ∀ (j : Fin (r + 1)) (y : Fin m → Bool),
          PowerSeries.coeff j.val
            (PowerSeries.C (v₀ a) + PowerSeries.C (1 - (slotHits (slots a) y : ℂ)) * d a) =
          ∑ idx ∈ Finset.range (fA_len j),
            fA_c j idx * if ∀ b ∈ fA_S j idx, y b = true then 1 else 0 := by
        intro j y
        by_cases hj0 : j.val = 0
        · rw [hj0, map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_C_mul, hd0 a, mul_zero, add_zero]
          have hlen : fA_len j = 1 := if_pos hj0
          have hc0 : fA_c j 0 = v₀ a := if_pos hj0
          have hS0 : fA_S j 0 = ∅ := if_pos hj0
          rw [hlen, Finset.range_one, Finset.sum_singleton, hc0, hS0]
          simp
        · rw [map_add, PowerSeries.coeff_C, if_neg hj0, zero_add, PowerSeries.coeff_C_mul]
          have hlen : fA_len j = (slots a).length + 1 := if_neg hj0
          rw [hlen, Finset.sum_range_succ']
          have h0 : fA_c j 0 * (if ∀ b ∈ fA_S j 0, y b = true then 1 else 0) =
              PowerSeries.coeff j.val (d a) := by
            have hc0 : fA_c j 0 = PowerSeries.coeff j.val (d a) := by
              dsimp only [fA_c]; rw [if_neg hj0, if_pos rfl]
            have hS0 : fA_S j 0 = ∅ := by
              dsimp only [fA_S]; rw [if_neg hj0, if_pos rfl]
            rw [hc0, hS0]; simp
          rw [h0]
          have hrest :
              ∑ idx ∈ Finset.range (slots a).length,
                fA_c j (idx + 1) * (if ∀ b ∈ fA_S j (idx + 1), y b = true then 1 else 0) =
              -(slotHits (slots a) y : ℂ) * PowerSeries.coeff j.val (d a) := by
            have hterm : ∀ idx ∈ Finset.range (slots a).length,
                fA_c j (idx + 1) * (if ∀ b ∈ fA_S j (idx + 1), y b = true then 1 else 0) =
                (if h : idx < (slots a).length then (if y ((slots a)[idx]'h) = true then (1 : ℂ) else 0) else 0) *
                  (-PowerSeries.coeff j.val (d a)) := by
              intro idx hidx
              have hlt := Finset.mem_range.mp hidx
              have hc1 : fA_c j (idx + 1) = -PowerSeries.coeff j.val (d a) := by
                dsimp only [fA_c]; rw [if_neg hj0, if_neg (Nat.succ_ne_zero idx)]
              have hS1 : fA_S j (idx + 1) = {(slots a)[idx]'hlt} := by
                dsimp only [fA_S]; rw [if_neg hj0, if_neg (Nat.succ_ne_zero idx),
                  Nat.add_sub_cancel, dif_pos hlt]
              rw [hc1, hS1, dif_pos hlt]
              simp only [Finset.mem_singleton, forall_eq]
              split_ifs <;> ring
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
            have hcnt : ∀ (L : List (Fin m)),
                (L.countP (fun b => y b) : ℂ) =
                ∑ idx ∈ Finset.range L.length,
                  if h : idx < L.length then (if y (L[idx]'h) = true then (1 : ℂ) else 0) else 0 := by
              intro L
              induction L with
              | nil => simp
              | cons b bs ihL =>
                rw [List.countP_cons]
                change _ = ∑ idx ∈ Finset.range (bs.length + 1),
                  if h : idx < (b :: bs).length then (if y ((b :: bs)[idx]'h) = true then (1 : ℂ) else 0) else 0
                rw [Finset.sum_range_succ']
                have htl : ∑ k ∈ Finset.range bs.length,
                    (if h : k + 1 < (b :: bs).length then (if y ((b :: bs)[k + 1]'h) = true then (1 : ℂ) else 0) else 0) =
                    (bs.countP (fun x => y x) : ℂ) := by
                  rw [ihL]
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hlt := Finset.mem_range.mp hk
                  simp [hlt]
                have h0' : (if h : 0 < (b :: bs).length then (if y ((b :: bs)[0]'h) = true then (1 : ℂ) else 0) else 0) =
                    if y b = true then 1 else 0 := by simp
                rw [htl, h0']
                cases y b <;> simp
            rw [← hcnt (slots a), slotHits]
            ring
          rw [hrest]; ring
      let P_set : Finset (Fin (r + 1) × ℕ × ℕ) :=
        Finset.univ.biUnion fun j : Fin (r + 1) =>
          (Finset.range (fA_len j)).biUnion fun idx =>
            (I_sub j).image fun k => (j, idx, k)
      let eP : P_set ≃ Fin P_set.card := Finset.equivFin P_set
      let I_out : Finset ℕ := Finset.range P_set.card
      let decode (n : ℕ) : Fin (r + 1) × ℕ × ℕ :=
        if h : n < P_set.card then (eP.symm ⟨n, h⟩).1 else (⟨0, Nat.zero_lt_succ r⟩, 0, 0)
      let c_out (n : ℕ) : ℂ :=
        let p := decode n
        fA_c p.1 p.2.1 * c_sub p.1 p.2.2
      let S_out (n : ℕ) : Finset (Fin m) :=
        let p := decode n
        fA_S p.1 p.2.1 ∪ S_sub p.1 p.2.2
      refine ⟨I_out, c_out, S_out, ?_, ?_⟩
      · intro n hn
        have hlt : n < P_set.card := Finset.mem_range.mp hn
        have hmem : (eP.symm ⟨n, hlt⟩).1 ∈ P_set := (eP.symm ⟨n, hlt⟩).2
        simp only [P_set, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
          Finset.mem_image] at hmem
        obtain ⟨j, idx, _, k, hk, hpeq⟩ := hmem
        have hdec : decode n = (j, idx, k) := by
          simp only [decode, dif_pos hlt]; exact hpeq.symm
        simp only [S_out, hdec]
        refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := hfA_deg j idx
        have h2 := hdeg_sub j k hk
        have hjlt : j.val ≤ r := Nat.le_of_lt_succ j.isLt
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0] at h1; omega
        · rw [if_neg hj0] at h1; omega
      · intro y
        rw [Finset.prod_insert ha, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
        have hexp :
            ∑ j : Fin (r + 1),
              PowerSeries.coeff j.val
                (PowerSeries.C (v₀ a) + PowerSeries.C (1 - (slotHits (slots a) y : ℂ)) * d a) *
              PowerSeries.coeff (r - j.val)
                (∏ i ∈ T, (PowerSeries.C (v₀ i) + PowerSeries.C (1 - (slotHits (slots i) y : ℂ)) * d i)) =
            ∑ p ∈ P_set,
              (fA_c p.1 p.2.1 * c_sub p.1 p.2.2) *
                if ∀ b ∈ fA_S p.1 p.2.1 ∪ S_sub p.1 p.2.2, y b = true then 1 else 0 := by
          simp_rw [hfA_eq, heq_sub]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.mul_sum, Finset.sum_image]
              · refine Finset.sum_congr rfl fun k _ => ?_
                have hite :
                    (if ∀ b ∈ fA_S j idx, y b = true then (1 : ℂ) else 0) *
                    (if ∀ b ∈ S_sub j k, y b = true then 1 else 0) =
                    if ∀ b ∈ fA_S j idx ∪ S_sub j k, y b = true then 1 else 0 := by
                  simp only [Finset.mem_union]
                  by_cases h1 : ∀ b ∈ fA_S j idx, y b = true <;>
                    by_cases h2 : ∀ b ∈ S_sub j k, y b = true
                  · rw [if_pos h1, if_pos h2, if_pos (fun b hb => hb.elim (h1 b) (h2 b)), mul_one]
                  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 fun b hb => h b (Or.inr hb)), mul_zero]
                  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 fun b hb => h b (Or.inl hb)), zero_mul]
                  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 fun b hb => h b (Or.inl hb)), zero_mul]
                calc fA_c j idx * (if ∀ b ∈ fA_S j idx, y b = true then 1 else 0) *
                      (c_sub j k * (if ∀ b ∈ S_sub j k, y b = true then 1 else 0))
                    = (fA_c j idx * c_sub j k) *
                      ((if ∀ b ∈ fA_S j idx, y b = true then 1 else 0) *
                       (if ∀ b ∈ S_sub j k, y b = true then 1 else 0)) := by ring
                  _ = _ := by rw [hite]
              · intro k₁ _ k₂ _ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
            · intro i₁ _ i₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
              obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
              exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
          · intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
            obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1'
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2'
            exact hne (Prod.mk.inj h2).1.symm
        rw [hexp]
        symm
        refine Finset.sum_bij (fun n hn => (eP.symm ⟨n, Finset.mem_range.mp hn⟩).1)
          (fun n hn => (eP.symm ⟨n, Finset.mem_range.mp hn⟩).2)
          (fun n₁ hn₁ n₂ hn₂ heq => congrArg Fin.val (eP.symm.injective (Subtype.ext heq)))
          (fun p hp => ⟨(eP ⟨p, hp⟩).val, Finset.mem_range.mpr (eP ⟨p, hp⟩).isLt, by simp⟩)
          (fun n hn => by
            have hlt := Finset.mem_range.mp hn
            simp [c_out, S_out, decode, dif_pos hlt])
  choose I_r c_r S_r hdeg_r heq_r using fun r : Fin (q + 1) => hcomb Finset.univ (q - r.val)
  let P_set : Finset (Fin (q + 1) × ℕ) :=
    Finset.univ.biUnion fun r : Fin (q + 1) => (I_r r).image fun k => (r, k)
  let eP : P_set ≃ Fin P_set.card := Finset.equivFin P_set
  let decode (n : ℕ) : Fin (q + 1) × ℕ :=
    if h : n < P_set.card then (eP.symm ⟨n, h⟩).1 else (⟨0, Nat.zero_lt_succ q⟩, 0)
  refine ⟨Finset.range P_set.card,
    fun n => PowerSeries.coeff (decode n).1.val w * c_r (decode n).1 (decode n).2,
    fun n => S_r (decode n).1 (decode n).2, ?_, ?_⟩
  · intro n hn
    dsimp only
    have hlt := Finset.mem_range.mp hn
    have hmem := (eP.symm ⟨n, hlt⟩).2
    simp only [P_set, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hmem
    obtain ⟨r, k, hk, heq⟩ := hmem
    have hdec : decode n = (r, k) := by simp only [decode, dif_pos hlt]; exact heq.symm
    rw [hdec]
    exact le_trans (hdeg_r r k hk) (Nat.sub_le q r.val)
  · intro y
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Fin.sum_univ_eq_sum_range]
    simp_rw [heq_r, Finset.mul_sum]
    have hbi :
        ∑ r : Fin (q + 1), ∑ k ∈ I_r r,
          PowerSeries.coeff r.val w * (c_r r k * if ∀ b ∈ S_r r k, y b = true then 1 else 0) =
        ∑ p ∈ P_set,
          (PowerSeries.coeff p.1.val w * c_r p.1 p.2) *
            if ∀ b ∈ S_r p.1 p.2, y b = true then 1 else 0 := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_image (fun k₁ _ k₂ _ h => (Prod.mk.inj h).2)]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hbi]
    symm
    refine Finset.sum_bij (fun n hn => (eP.symm ⟨n, Finset.mem_range.mp hn⟩).1)
      (fun n hn => (eP.symm ⟨n, Finset.mem_range.mp hn⟩).2)
      (fun n₁ hn₁ n₂ hn₂ heq => congrArg Fin.val (eP.symm.injective (Subtype.ext heq)))
      (fun p hp => ⟨(eP ⟨p, hp⟩).val, Finset.mem_range.mpr (eP ⟨p, hp⟩).isLt, by simp⟩)
      (fun n hn => by
        have hlt := Finset.mem_range.mp hn
        simp [decode, dif_pos hlt])

/-! ### 7. Helper Lemmas for Master Deterministic Rank Bound -/

/-- For any regular chart point `x_*`, `fibrePoly x_*` splits into 4 distinct roots with `xF 0 = x_*`. -/
private theorem regular_fibre_roots {xStar : ℂ} (hreg : IsRegularChartPt xStar) :
    ∃ xF : Fin 4 → ℂ,
      xF 0 = xStar ∧ Function.Injective xF ∧
      fibrePoly xStar = C ((-14 : ℂ) * pBPoly.eval xStar - 65 * pAPoly.eval xStar) *
        ∏ i : Fin 4, (X - C (xF i)) := by
  classical
  obtain ⟨_, _, hlead_ne, hsep⟩ := hreg
  have hF_deg : (fibrePoly xStar).natDegree = 4 := fibrePoly_natDegree hlead_ne
  have hF_splits : (fibrePoly xStar).Splits := IsAlgClosed.splits _
  have hF_card_roots : (fibrePoly xStar).roots.card = 4 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hF_splits] at hF_deg
    exact hF_deg
  have hF_ne0 : fibrePoly xStar ≠ 0 := fun h => by
    have := fibrePoly_coeff_four xStar; rw [h, coeff_zero] at this; exact hlead_ne this.symm
  have hF_nodup : (fibrePoly xStar).roots.Nodup := by
    refine Polynomial.nodup_roots ?_
    set g := EuclideanDomain.gcd (fibrePoly xStar) (fibrePoly xStar).derivative
    have hg0 : g.degree = 0 := by
      by_contra hdeg
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hdeg
      have hz1 : (fibrePoly xStar).eval z = 0 := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (fibrePoly xStar) (fibrePoly xStar).derivative
        rw [hq, eval_mul, hz, zero_mul]
      have hz2 : (fibrePoly xStar).derivative.eval z = 0 := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (fibrePoly xStar) (fibrePoly xStar).derivative
        rw [hq, eval_mul, hz, zero_mul]
      exact hsep z hz1 hz2
    obtain ⟨u, hu⟩ := (Polynomial.isUnit_iff_degree_eq_zero.mpr hg0).exists_left_inv
    refine ⟨u * EuclideanDomain.gcdA (fibrePoly xStar) (fibrePoly xStar).derivative,
            u * EuclideanDomain.gcdB (fibrePoly xStar) (fibrePoly xStar).derivative, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (fibrePoly xStar) (fibrePoly xStar).derivative
    linear_combination hu - u * hbez
  have hxStar_mem : xStar ∈ (fibrePoly xStar).roots := by
    rw [Polynomial.mem_roots hF_ne0, Polynomial.IsRoot.def]
    simp [fibrePoly]; ring
  let Rset : Finset ℂ := (fibrePoly xStar).roots.toFinset
  have hRset_card : Rset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hF_nodup, hF_card_roots]
  have hxStar_R : xStar ∈ Rset := Multiset.mem_toFinset.mpr hxStar_mem
  have herase_card : (Rset.erase xStar).card = 3 := by
    rw [Finset.card_erase_of_mem hxStar_R, hRset_card]
  let eOther : Fin 3 ≃ (Rset.erase xStar) :=
    (Finset.equivFinOfCardEq herase_card).symm
  let xF : Fin 4 → ℂ := fun i =>
    if h : i.val = 0 then xStar else (eOther ⟨i.val - 1, by omega⟩).1
  have hxF_inj : Function.Injective xF := by
    intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      simp only [xF, hi, hj, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (eOther ⟨j.val - 1, by omega⟩).2).1 hij.symm
    · exfalso
      simp only [xF, hi, hj, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (eOther ⟨i.val - 1, by omega⟩).2).1 hij
    · simp only [xF, hi, hj, ↓reduceDIte] at hij
      have heq := eOther.injective (Subtype.ext hij)
      have hv : i.val - 1 = j.val - 1 := congrArg Fin.val heq
      have hi' : 1 ≤ i.val := Nat.pos_of_ne_zero hi
      have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero hj
      exact Fin.ext (by omega)
  refine ⟨xF, rfl, hxF_inj, ?_⟩
  have hprod_roots := Polynomial.Splits.eq_prod_roots hF_splits
  have hlead : (fibrePoly xStar).leadingCoeff =
      (-14 : ℂ) * pBPoly.eval xStar - 65 * pAPoly.eval xStar := by
    rw [Polynomial.leadingCoeff, hF_deg, fibrePoly_coeff_four]
  rw [hlead] at hprod_roots
  rw [hprod_roots]
  congr 1
  have hms : (fibrePoly xStar).roots = (Finset.univ.image xF).val := by
    have hsub : (Finset.univ.image xF) = Rset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        by_cases hi : i.val = 0
        · simp only [xF, hi, ↓reduceDIte]; exact hxStar_R
        · simp only [xF, hi, ↓reduceDIte]; exact Finset.erase_subset _ _ (eOther _).2
      · rw [Finset.card_image_of_injective _ hxF_inj, Finset.card_fin, hRset_card]
    rw [hsub, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hF_nodup]
  rw [hms]
  change (Finset.univ.image xF).prod (fun r => X - C r) = _
  rw [Finset.prod_image (fun i _ j _ h => hxF_inj h)]

/-- Formal power-series lifting of a single register's 4 roots and trace formula at node `t₀`. -/
private theorem hensel_register_lift {U : ℕ} (hU : 1 ≤ U) {Astar Bstar : ℂ}
    (hA_ne : Astar ≠ 0) (hB_ne : Bstar ≠ 0)
    (Ssel : Polynomial ℂ) (Rcoord : Fin (3 ^ (4 * U)) → Fin (U + 1) → Polynomial ℂ)
    (hRcoord_deg : ∀ j s, (Rcoord j s).natDegree ≤ 3)
    (hPcoord_eq : ∀ j,
      Ssel * (∏ i : Fin (4 * U), if digitsP 3 (4 * U) j i = 0 then (1 - X) else (1 - C 2 * X)) =
      ∑ s : Fin (U + 1), Rcoord j s * pAPoly ^ s.val * pBPoly ^ (U - s.val))
    (t₀ r : Fin 2) :
    let Apoly : Fin 2 → Polynomial ℂ := fun r' =>
      if r' = 0 then C Astar * (1 - X) else C Astar * (1 - C (1 / 2) * X)
    let Bpoly : Fin 2 → Polynomial ℂ := fun r' =>
      if r' = 0 then C Bstar * (1 - C (1 / 2) * X) else C Bstar * (1 - X)
    let tval : ℂ := (t₀.val : ℂ) + 1
    ∃ (xps ups : Fin 4 → PowerSeries ℂ),
      (∀ i, PowerSeries.coeff 0 (xps i) = if r = stabReg t₀ then rootA i else rootB i) ∧
      (∀ j : Fin (3 ^ (4 * U)),
        (traceEval (U + 1) (Rcoord j) (Apoly r) (Bpoly r)).aeval (PowerSeries.C tval + PowerSeries.X) =
          ∑ i : Fin 4,
            ((Ssel.aeval (xps i) * ups i ^ (U + 1)) *
              ∏ pos : Fin (4 * U),
                if digitsP 3 (4 * U) j pos = 0 then (1 - xps i) else (1 - PowerSeries.C 2 * xps i))) := by
  intro Apoly Bpoly tval
  set Aps : PowerSeries ℂ := (Apoly r).aeval (PowerSeries.C tval + PowerSeries.X)
  set Bps : PowerSeries ℂ := (Bpoly r).aeval (PowerSeries.C tval + PowerSeries.X)
  -- Explicit scalar coefficients `a0, a1, b0, b1 : ℂ` (avoids unfolding `PowerSeries.coeff` in `isDefEq`!):
  let a0 : ℂ := if r = stabReg t₀ then 0 else if t₀ = 0 then (1 / 2) * Astar else -Astar
  let a1 : ℂ := if r = stabReg t₀ then (if t₀ = 0 then -Astar else -(1 / 2) * Astar)
                else (if t₀ = 0 then -(1 / 2) * Astar else -Astar)
  let b0 : ℂ := if r = norReg t₀ then 0 else if t₀ = 0 then (1 / 2) * Bstar else -Bstar
  let b1 : ℂ := if r = norReg t₀ then (if t₀ = 0 then -Bstar else -(1 / 2) * Bstar)
                else (if t₀ = 0 then -(1 / 2) * Bstar else -Bstar)
  have hAps_lin : Aps = PowerSeries.C a0 + PowerSeries.C a1 * PowerSeries.X := by
    have hlin_eval : ∀ (t c d : ℂ),
        (C c * (1 - C d * X)).aeval (PowerSeries.C t + PowerSeries.X) =
          PowerSeries.C (c * (1 - d * t)) + PowerSeries.C (-c * d) * PowerSeries.X := by
      intro t c d
      simp only [map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
      change PowerSeries.C c * (1 - PowerSeries.C d * (PowerSeries.C t + PowerSeries.X)) = _
      simp only [map_neg]
      ring
    have hlin1 : ∀ (t c : ℂ),
        (C c * (1 - X)).aeval (PowerSeries.C t + PowerSeries.X) =
          PowerSeries.C (c * (1 - t)) + PowerSeries.C (-c) * PowerSeries.X := by
      intro t c
      have h := hlin_eval t c 1
      simpa using h
    dsimp only [Aps, Apoly, a0, a1, tval]
    match t₀, r with
    | 0, 0 =>
      rw [if_pos rfl, hlin1]; simp only [stabReg, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      congr 1; congr 1; ring
    | 0, 1 =>
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), hlin_eval]
      simp only [stabReg, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      congr 1
      · congr 1; ring
      · congr 1; congr 1; ring
    | 1, 0 =>
      rw [if_pos rfl, hlin1]
      simp only [stabReg, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Fin.val_one, Nat.cast_one]
      congr 1; congr 1; ring
    | 1, 1 =>
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), hlin_eval]
      simp only [stabReg, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.val_one, Nat.cast_one]
      congr 1
      · congr 1; ring
      · congr 1; congr 1; ring
  have hBps_lin : Bps = PowerSeries.C b0 + PowerSeries.C b1 * PowerSeries.X := by
    have hlin_eval : ∀ (t c d : ℂ),
        (C c * (1 - C d * X)).aeval (PowerSeries.C t + PowerSeries.X) =
          PowerSeries.C (c * (1 - d * t)) + PowerSeries.C (-c * d) * PowerSeries.X := by
      intro t c d
      simp only [map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
      change PowerSeries.C c * (1 - PowerSeries.C d * (PowerSeries.C t + PowerSeries.X)) = _
      simp only [map_neg]
      ring
    have hlin1 : ∀ (t c : ℂ),
        (C c * (1 - X)).aeval (PowerSeries.C t + PowerSeries.X) =
          PowerSeries.C (c * (1 - t)) + PowerSeries.C (-c) * PowerSeries.X := by
      intro t c
      have h := hlin_eval t c 1
      simpa using h
    dsimp only [Bps, Bpoly, b0, b1, tval]
    match t₀, r with
    | 0, 0 =>
      rw [if_pos rfl, hlin_eval]
      simp only [norReg, show (1 : Fin 2) - 0 = 1 by decide, show (0 : Fin 2) ≠ 1 by decide,
        ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add]
      congr 1
      · congr 1; ring
      · congr 1; congr 1; ring
    | 0, 1 =>
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), hlin1]
      simp only [norReg, show (1 : Fin 2) - 0 = 1 by decide, ↓reduceIte, Fin.val_zero,
        Nat.cast_zero, zero_add]
      congr 1; congr 1; ring
    | 1, 0 =>
      rw [if_pos rfl, hlin_eval]
      simp only [norReg, show (1 : Fin 2) - 1 = 0 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Fin.val_one, Nat.cast_one]
      congr 1
      · congr 1; ring
      · congr 1; congr 1; ring
    | 1, 1 =>
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0), hlin1]
      simp only [norReg, show (1 : Fin 2) - 1 = 0 by decide, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, Fin.val_one, Nat.cast_one]
      congr 1; congr 1; ring
  have hBps_ne : Bps ≠ 0 := by
    intro h0
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    rw [hBps_lin, map_add, PowerSeries.coeff_C, if_neg one_ne_zero, zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_pos rfl, mul_one, map_zero] at hc1
    dsimp only [b1] at hc1
    match t₀, r with
    | 0, 0 => simp [norReg, hB_ne] at hc1
    | 0, 1 => simp [norReg, hB_ne] at hc1
    | 1, 0 => simp [norReg, hB_ne] at hc1
    | 1, 1 => simp [norReg, hB_ne] at hc1
  let P₀ : Polynomial ℂ := C b0 * pAPoly - C a0 * pBPoly
  let P₁ : Polynomial ℂ := C b1 * pAPoly - C a1 * pBPoly
  have hP₁_deg : P₁.natDegree ≤ 4 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [pAPoly_natDegree])
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [pBPoly_natDegree])
  have hP₁_c4 : P₁.coeff 4 = (-14 : ℂ) * b1 - 65 * a1 := by
    have hA4 : pAPoly.coeff 4 = -14 := by
      rw [← pAPoly_natDegree, ← Polynomial.leadingCoeff, pAPoly_leadingCoeff]
    have hB4 : pBPoly.coeff 4 = 65 := by
      rw [← pBPoly_natDegree, ← Polynomial.leadingCoeff, pBPoly_leadingCoeff]
    simp [P₁, hA4, hB4]; ring
  have hfac_eq :
      C Bps * pAPoly.map (PowerSeries.C (R := ℂ)) -
      C Aps * pBPoly.map (PowerSeries.C (R := ℂ)) =
      P₀.map (PowerSeries.C (R := ℂ)) + C PowerSeries.X * P₁.map (PowerSeries.C (R := ℂ)) := by
    rw [hBps_lin, hAps_lin]
    simp only [P₀, P₁, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul]
    ring
  have hfinish : ∀ (xps ups : Fin 4 → PowerSeries ℂ) (ℓ₀ ℓ₁ : ℂ),
      C Bps * pAPoly.map (PowerSeries.C (R := ℂ)) - C Aps * pBPoly.map (PowerSeries.C (R := ℂ)) =
        C (PowerSeries.C ℓ₀ + PowerSeries.C ℓ₁ * PowerSeries.X) * ∏ i : Fin 4, (X - C (xps i)) →
      (∀ i, (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) ≠ 0) →
      (∀ i, ups i * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) = Bps) →
      (∀ i, ups i * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) = Aps) →
      ∀ j : Fin (3 ^ (4 * U)),
        (traceEval (U + 1) (Rcoord j) (Apoly r) (Bpoly r)).aeval (PowerSeries.C tval + PowerSeries.X) =
          ∑ i : Fin 4,
            ((Ssel.aeval (xps i) * ups i ^ (U + 1)) *
              ∏ pos : Fin (4 * U),
                if digitsP 3 (4 * U) j pos = 0 then (1 - xps i) else (1 - PowerSeries.C 2 * xps i)) := by
    intro xps ups ℓ₀ ℓ₁ hfac hpB_ne huB huA j
    have hT_ps : (traceEval (U + 1) (Rcoord j) (Apoly r) (Bpoly r)).aeval (PowerSeries.C tval + PowerSeries.X) =
        traceEval (U + 1) (Rcoord j) Aps Bps := by
      have h_alg : ∀ c : ℂ,
          (algebraMap ℂ (Polynomial ℂ) c).aeval (PowerSeries.C tval + PowerSeries.X) =
            algebraMap ℂ (PowerSeries ℂ) c := fun c => by
        rw [Polynomial.algebraMap_eq, Polynomial.aeval_C]
      unfold traceEval
      simp only [map_sum, map_mul, map_pow, map_sub, h_alg]
      rfl
    rw [hT_ps]
    have htr := traceEval_eq_root_sum (K := PowerSeries ℂ) (hk := by omega)
      (hRdeg := hRcoord_deg j) (hP := hPcoord_eq j) (hb := hBps_ne) (x := xps) (u := ups)
      (hfac := hfac) (hpB_ne := hpB_ne) (huB := huB) (huA := huA)
    rw [htr]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hP_ev : ((Ssel * ∏ pos : Fin (4 * U),
        if digitsP 3 (4 * U) j pos = 0 then (1 - X) else (1 - C 2 * X)).map (algebraMap ℂ (PowerSeries ℂ))).eval (xps i) =
        Ssel.aeval (xps i) *
          ∏ pos : Fin (4 * U), if digitsP 3 (4 * U) j pos = 0 then (1 - xps i) else (1 - PowerSeries.C 2 * xps i) := by
      simp only [Polynomial.map_mul, Polynomial.map_prod, eval_mul, eval_prod]
      congr 1
      · rw [Polynomial.eval_map]; rfl
      · refine Finset.prod_congr rfl fun pos _ => ?_
        split_ifs <;> simp
    rw [hP_ev]; ring
  by_cases hst : r = stabReg t₀
  · have ha0 : a0 = 0 := if_pos hst
    have hb0_ne : b0 ≠ 0 := by
      dsimp only [b0]
      match t₀, r with
      | 0, 0 => simp [norReg, hB_ne]
      | 0, 1 => simp [stabReg] at hst
      | 1, 0 => simp [stabReg] at hst
      | 1, 1 => simp [norReg, hB_ne]
    have hP₀_fac : P₀ = C (b0 * (-14)) * ∏ i : Fin 4, (X - C (rootA i)) := by
      dsimp only [P₀]
      rw [ha0, map_zero, zero_mul, sub_zero, pAPoly_eq_prod, map_mul, mul_assoc]
    obtain ⟨xps, hx0, hfac⟩ := hensel_quartic_factor P₀ P₁ (b0 * (-14)) ((-14) * b1 - 65 * a1)
      rootA rootA_injective hP₀_fac (mul_ne_zero hb0_ne (by norm_num)) hP₁_deg hP₁_c4
    have hpB_unit : ∀ i : Fin 4, IsUnit ((pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by
      intro i
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        isUnit_iff_ne_zero]
      have hc0 : PowerSeries.coeff 0 ((pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) =
          pBPoly.eval (rootA i) := by
        rw [Polynomial.eval_map]; exact (coeff_zero_aeval_ps pBPoly (xps i)).trans (by rw [hx0 i])
      rw [hc0]; exact pBPoly_eval_rootA_ne_zero i
    choose uB huB_inv using fun i => (hpB_unit i).exists_left_inv
    let ups : Fin 4 → PowerSeries ℂ := fun i => Bps * uB i
    have huB_eq : ∀ i, ups i * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) = Bps := by
      intro i; dsimp [ups]; rw [mul_assoc, huB_inv i, mul_one]
    have huA_eq : ∀ i, ups i * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) = Aps := by
      intro i
      have hev := congrArg (Polynomial.eval (xps i)) (hfac_eq.trans hfac)
      simp only [eval_sub, eval_mul, eval_C, eval_prod, eval_X] at hev
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at hev
      have heq : Bps * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) =
          Aps * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) := sub_eq_zero.mp hev
      calc ups i * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)
          = uB i * (Bps * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by dsimp [ups]; ring
        _ = uB i * (Aps * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by rw [heq]
        _ = Aps * (uB i * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by ring
        _ = Aps := by rw [huB_inv i, mul_one]
    exact ⟨xps, ups, fun i => by simp [hst, hx0 i],
      hfinish xps ups _ _ (hfac_eq.trans hfac) (fun i => (hpB_unit i).ne_zero) huB_eq huA_eq⟩
  · have hnr : r = norReg t₀ := by
      match t₀, r with
      | 0, 0 => simp [stabReg] at hst
      | 0, 1 => rfl
      | 1, 0 => rfl
      | 1, 1 => simp [stabReg] at hst
    have hb0 : b0 = 0 := if_pos hnr
    have ha0_ne : a0 ≠ 0 := by
      dsimp only [a0]
      rw [if_neg hst]
      match t₀ with
      | 0 => simp [hA_ne]
      | 1 => simp [hA_ne]
    have hP₀_fac : P₀ = C (-a0 * 65) * ∏ i : Fin 4, (X - C (rootB i)) := by
      dsimp only [P₀]
      rw [hb0, map_zero, zero_mul, zero_sub, pBPoly_eq_prod, map_mul, map_neg]; ring
    obtain ⟨xps, hx0, hfac⟩ := hensel_quartic_factor P₀ P₁ (-a0 * 65) ((-14) * b1 - 65 * a1)
      rootB rootB_injective hP₀_fac (mul_ne_zero (neg_ne_zero.mpr ha0_ne) (by norm_num)) hP₁_deg hP₁_c4
    have hpA_unit : ∀ i : Fin 4, IsUnit ((pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by
      intro i
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        isUnit_iff_ne_zero]
      have hc0 : PowerSeries.coeff 0 ((pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) =
          pAPoly.eval (rootB i) := by
        rw [Polynomial.eval_map]; exact (coeff_zero_aeval_ps pAPoly (xps i)).trans (by rw [hx0 i])
      rw [hc0]; exact pAPoly_eval_rootB_ne_zero i
    choose uA huA_inv using fun i => (hpA_unit i).exists_left_inv
    let ups : Fin 4 → PowerSeries ℂ := fun i => Aps * uA i
    have huA_eq : ∀ i, ups i * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) = Aps := by
      intro i; dsimp [ups]; rw [mul_assoc, huA_inv i, mul_one]
    have hzero : ∀ i, Bps * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) =
        Aps * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) := by
      intro i
      have hev := congrArg (Polynomial.eval (xps i)) (hfac_eq.trans hfac)
      simp only [eval_sub, eval_mul, eval_C, eval_prod, eval_X] at hev
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero] at hev
      exact sub_eq_zero.mp hev
    have huB_eq : ∀ i, ups i * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) = Bps := by
      intro i
      calc ups i * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)
          = uA i * (Aps * (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by dsimp [ups]; ring
        _ = uA i * (Bps * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by rw [hzero i]
        _ = Bps * (uA i * (pAPoly.map (PowerSeries.C (R := ℂ))).eval (xps i)) := by ring
        _ = Bps := by rw [huA_inv i, mul_one]
    have hpB_ne : ∀ i, (pBPoly.map (PowerSeries.C (R := ℂ))).eval (xps i) ≠ 0 := by
      intro i h0
      have := huB_eq i; rw [h0, mul_zero] at this; exact hBps_ne this.symm
    exact ⟨xps, ups, fun i => by simp [hst, hx0 i],
      hfinish xps ups _ _ (hfac_eq.trans hfac) hpB_ne huB_eq huA_eq⟩

/-- **Master Deterministic Rank Bound (Sections 2 + 3 + 4 combined):**
    For ANY `m, a, U, K_max` with `1 ≤ a ≤ m`, `m - a = U + 1`, `1 ≤ U`, `1 ≤ K_max`, and ANY
    deterministic slot assignment `sa : SlotAssign m U K_max`, the pure-product common-list rank
    `symVPlusRank (8 * U)` satisfies:
      `symVPlusRank (8 * U) ≤ ∑_{t₀ ∈ {0, 1}} ∑_{y : |y| ≥ a}
          16 * d4Rank (norStdVec (sa.fN t₀ y)) *
            ∏_{r ∈ {0, 1}} ∏_{h ≠ 1} symVPlusRank (sa.nGroup t₀ y r h)`. -/
theorem symVPlusRank_le_of_slotAssign
    {m a U K_max : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hdeg : m - a = U + 1)
    (hU : 1 ≤ U) (hK : 1 ≤ K_max)
    (sa : SlotAssign m U K_max) :
    symVPlusRank (8 * U) ≤
      ∑ t₀ : Fin 2,
        ∑ y ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y),
          16 * d4Rank (norStdVec (sa.fN t₀ y)) *
            ∏ r : Fin 2,
              ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
                symVPlusRank (sa.nGroup t₀ y r h) := by
  classical
  set M := 4 * U
  set N := 8 * U
  set k := U + 1
  have hNM : N = M + M := by omega
  have h1lt : 1 < K_max + 1 := by omega
  let hOne : Fin (K_max + 1) := ⟨1, h1lt⟩
  let clsType := Fin 2 × Fin (K_max + 1)
  let ePos : Fin N ≃ Fin 2 × Fin M :=
    (finCongr hNM).trans (finSumFinEquiv.symm.trans
      { toFun := fun s => match s with | .inl i => (0, i) | .inr i => (1, i)
        invFun := fun p => if p.1 = 0 then .inl p.2 else .inr p.2
        left_inv := fun s => by cases s <;> simp
        right_inv := fun ⟨r, i⟩ => by match r with | 0 => simp | 1 => simp })
  let clsOf (t₀ : Fin 2) (y : Fin m → Bool) (p : Fin N) : clsType :=
    let ri := ePos p
    (ri.1, ⟨slotHits (sa.slots t₀ ri.1 ri.2) y,
      Nat.lt_succ_of_le (le_trans (slotHits_le_length _ _) (sa.arity_le t₀ ri.1 ri.2))⟩)
  let szOf (t₀ : Fin 2) (y : Fin m → Bool) (c : clsType) : ℕ :=
    (Finset.univ.filter (fun p : Fin N => clsOf t₀ y p = c)).card
  have hsz_eq : ∀ t₀ y r h, szOf t₀ y (r, h) = sa.nGroup t₀ y r h := by
    intro t₀ y r h
    unfold szOf SlotAssign.nGroup
    refine Finset.card_bij (fun p _ => (ePos p).2) ?_ ?_ ?_
    · intro p hp
      have hc := (Finset.mem_filter.mp hp).2
      have h1 : (ePos p).1 = r := (Prod.mk.inj hc).1
      have h2 : slotHits (sa.slots t₀ (ePos p).1 (ePos p).2) y = h.val :=
        congrArg Fin.val (Prod.mk.inj hc).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h1]
      exact h2
    · intro p₁ hp₁ p₂ hp₂ hi
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      apply ePos.injective
      exact Prod.ext ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) hi
    · intro i hi
      have hhit := (Finset.mem_filter.mp hi).2
      refine ⟨ePos.symm (r, i), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, clsOf, Equiv.apply_symm_apply]
      exact Prod.ext rfl (Fin.ext hhit)
  have hsz_fN : ∀ t₀ y, szOf t₀ y (norReg t₀, hOne) = sa.fN t₀ y := fun t₀ y => hsz_eq t₀ y _ _
  let ePart (t₀ : Fin 2) (y : Fin m → Bool) : Fin N ≃ Σ c : clsType, Fin (szOf t₀ y c) :=
    (Equiv.sigmaFiberEquiv (clsOf t₀ y)).symm.trans
      (Equiv.sigmaCongrRight fun c =>
        (Equiv.subtypeEquivRight fun p => by simp [Finset.mem_filter]).symm.trans
          (Finset.equivFin _))
  have hePart_cls : ∀ t₀ y c j, clsOf t₀ y ((ePart t₀ y).symm ⟨c, j⟩) = c := fun t₀ y c j =>
    congrArg Sigma.fst ((ePart t₀ y).apply_symm_apply ⟨c, j⟩)
  have hopt_sym : ∀ d : ℕ, ∃ S : Finset (Fin (3 ^ d) → ℂ),
      S.card = symVPlusRank d ∧ (∀ σ ∈ S, IsD4Prod σ) ∧
      SymVPlus d ≤ Submodule.span ℂ (↑S : Set (Fin (3 ^ d) → ℂ)) := fun d =>
    Nat.sInf_mem (symDecompCards_nonempty d)
  choose L_sym hL_sym_card hL_sym_d4 hL_sym_span using hopt_sym
  have hopt_nor : ∀ (β : Fin 4) (d : ℕ), ∃ S : Finset (Fin (3 ^ d) → ℂ),
      S.card ≤ d4Rank (norStdVec d) ∧ (∀ σ ∈ S, IsD4Prod σ) ∧
      (fun idx : Fin (3 ^ d) => ∏ i : Fin d, norRay β (digitsP 3 d idx i)) ∈
        Submodule.span ℂ (↑S : Set (Fin (3 ^ d) → ℂ)) := by
    intro β d
    have hne := vPlus_tensor_in_span_D4 (n := d) (fun _ => norRay β)
      (fun _ => cliffordG4_preserves_VPlus β (vPlusVec_isVPlus 0 1))
    obtain ⟨S, hcard, hs, hsp⟩ := Nat.sInf_mem hne
    refine ⟨S, ?_, hs, hsp⟩
    calc S.card = d4Rank (fun idx : Fin (3 ^ d) => ∏ i : Fin d, norRay β (digitsP 3 d idx i)) := hcard
      _ ≤ d4Rank (norStdVec d) := d4Rank_norRay_pow_le β d
  choose L_nor hL_nor_card hL_nor_d4 hL_nor_span using hopt_nor
  let L_cls (t₀ : Fin 2) (y : Fin m → Bool) (α β : Fin 4) (c : clsType) :
      Finset (Fin (3 ^ szOf t₀ y c) → ℂ) :=
    if c = (stabReg t₀, hOne) then {d4Vec (fun _ => rootAAtom α)}
    else if c = (norReg t₀, hOne) then L_nor β (szOf t₀ y c)
    else L_sym (szOf t₀ y c)
  have hL_cls_d4 : ∀ t₀ y α β c, ∀ σ ∈ L_cls t₀ y α β c, IsD4Prod σ := by
    intro t₀ y α β c σ hσ
    dsimp only [L_cls] at hσ
    split_ifs at hσ
    · rw [Finset.mem_singleton.mp hσ]; exact ⟨_, rfl⟩
    · exact hL_nor_d4 β _ σ hσ
    · exact hL_sym_d4 _ σ hσ
  let S_cell (t₀ : Fin 2) (y : Fin m → Bool) (α β : Fin 4) : Finset (Fin (3 ^ N) → ℂ) :=
    (Fintype.piFinset (L_cls t₀ y α β)).image (fiberProd (ePart t₀ y))
  have hS_cell_card : ∀ t₀ y α β,
      (S_cell t₀ y α β).card ≤
        d4Rank (norStdVec (sa.fN t₀ y)) *
          ∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
            symVPlusRank (sa.nGroup t₀ y r h) := by
    intro t₀ y α β
    refine le_trans Finset.card_image_le ?_
    rw [Fintype.card_piFinset, Fintype.prod_prod_type]
    have hstab_ne_nor : stabReg t₀ ≠ norReg t₀ := by match t₀ with | 0 => decide | 1 => decide
    have hsplit_r : ∀ r : Fin 2,
        ∏ h : Fin (K_max + 1), (L_cls t₀ y α β (r, h)).card =
        (L_cls t₀ y α β (r, hOne)).card *
        ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
          (L_cls t₀ y α β (r, h)).card := by
      intro r
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ hOne)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext h; simp [hOne, Fin.ext_iff]
    simp_rw [hsplit_r]
    rw [Finset.prod_mul_distrib]
    have h1s : ∏ r : Fin 2, (L_cls t₀ y α β (r, hOne)).card ≤ d4Rank (norStdVec (sa.fN t₀ y)) := by
      have hpair : ∏ r : Fin 2, (L_cls t₀ y α β (r, hOne)).card =
          (L_cls t₀ y α β (stabReg t₀, hOne)).card * (L_cls t₀ y α β (norReg t₀, hOne)).card := by
        rw [Fin.prod_univ_two]
        match t₀ with
        | 0 => rfl
        | 1 => exact mul_comm _ _
      rw [hpair]
      have hS1 : (L_cls t₀ y α β (stabReg t₀, hOne)).card = 1 := by
        have heq_S : L_cls t₀ y α β (stabReg t₀, hOne) = {d4Vec (fun _ => rootAAtom α)} := by
          dsimp only [L_cls]; rw [if_pos rfl]
        rw [heq_S]; simp
      have hN1 : (L_cls t₀ y α β (norReg t₀, hOne)).card ≤ d4Rank (norStdVec (sa.fN t₀ y)) := by
        have hne_pair : (norReg t₀, hOne) ≠ (stabReg t₀, hOne) := fun h =>
          hstab_ne_nor (Prod.mk.inj h).1.symm
        have heq_N : L_cls t₀ y α β (norReg t₀, hOne) = L_nor β (szOf t₀ y (norReg t₀, hOne)) := by
          dsimp only [L_cls]; rw [if_neg hne_pair, if_pos rfl]
        rw [heq_N, hsz_fN]
        exact hL_nor_card β _
      rw [hS1, one_mul]; exact hN1
    have h2s :
        ∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
          (L_cls t₀ y α β (r, h)).card =
        ∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
          symVPlusRank (sa.nGroup t₀ y r h) := by
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun h hh => ?_
      have hne1 : h ≠ hOne := fun heq => (Finset.mem_filter.mp hh).2 (congrArg Fin.val heq)
      have hneS : (r, h) ≠ (stabReg t₀, hOne) := fun heq => hne1 (Prod.mk.inj heq).2
      have hneN : (r, h) ≠ (norReg t₀, hOne) := fun heq => hne1 (Prod.mk.inj heq).2
      have heq_M : L_cls t₀ y α β (r, h) = L_sym (szOf t₀ y (r, h)) := by
        dsimp only [L_cls]; rw [if_neg hneS, if_neg hneN]
      rw [heq_M, hL_sym_card, hsz_eq]
    rw [h2s]
    exact Nat.mul_le_mul_right _ h1s
  let masks := (Finset.univ : Finset (Fin m → Bool)).filter (fun y => a ≤ maskWeight y)
  let S_all : Finset (Fin (3 ^ N) → ℂ) :=
    Finset.univ.biUnion fun t₀ : Fin 2 =>
      masks.biUnion fun y =>
        Finset.univ.biUnion fun ab : Fin 4 × Fin 4 =>
          S_cell t₀ y ab.1 ab.2
  have hS_all_d4 : ∀ σ ∈ S_all, IsD4Prod σ := by
    intro σ hσ
    simp only [S_all, Finset.mem_biUnion, Finset.mem_univ, true_and] at hσ
    obtain ⟨t₀, y, _, ab, hcell⟩ := hσ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hcell
    exact fiberProd_isD4Prod _ _ fun c => hL_cls_d4 t₀ y ab.1 ab.2 c _ (Fintype.mem_piFinset.mp hg c)
  have hS_all_card :
      S_all.card ≤
        ∑ t₀ : Fin 2, ∑ y ∈ masks,
          16 * d4Rank (norStdVec (sa.fN t₀ y)) *
            ∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
              symVPlusRank (sa.nGroup t₀ y r h) := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t₀ _ => ?_)
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun y _ => ?_)
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ ab : Fin 4 × Fin 4, (S_cell t₀ y ab.1 ab.2).card
        ≤ ∑ _ab : Fin 4 × Fin 4,
            (d4Rank (norStdVec (sa.fN t₀ y)) *
              ∏ r : Fin 2, ∏ h ∈ (Finset.univ : Finset (Fin (K_max + 1))).filter (fun h => h.val ≠ 1),
                symVPlusRank (sa.nGroup t₀ y r h)) :=
          Finset.sum_le_sum fun ab _ => hS_cell_card t₀ y ab.1 ab.2
      _ = 16 * d4Rank (norStdVec (sa.fN t₀ y)) * _ := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  refine le_trans (symVPlusRank_le_of_decomp hS_all_d4 ?_) hS_all_card
  refine symVPlus_le_of_regular_chart_mem _ fun xStar hreg => ?_
  obtain ⟨xF, hxF0, hxF_inj, hF_fac⟩ := regular_fibre_roots hreg
  obtain ⟨hA_ne, hB_ne, _, _⟩ := hreg
  set Astar := pAPoly.eval xStar
  set Bstar := pBPoly.eval xStar
  let Ssel : Polynomial ℂ := lagrangeBasis xF 0
  have hSsel_deg : Ssel.natDegree ≤ 3 := by simpa using lagrangeBasis_natDegree_le xF 0
  let Qcoord (j : Fin (3 ^ M)) : Polynomial ℂ :=
    ∏ i : Fin M, if digitsP 3 M j i = 0 then (1 - X) else (1 - C 2 * X)
  have hQcoord_eval : ∀ j x, (Qcoord j).eval x = vPlusPow M (1 - x) (1 - 2 * x) j := by
    intro j x
    simp only [Qcoord, vPlusPow, eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [vPlusVec_eq_ite]
    split_ifs <;> simp
  have hQcoord_deg : ∀ j, (Qcoord j).natDegree ≤ M := by
    intro j
    refine le_trans (natDegree_prod_le _ _) ?_
    calc ∑ i : Fin M, (if digitsP 3 M j i = 0 then (1 - X : Polynomial ℂ) else (1 - C 2 * X)).natDegree
        ≤ ∑ _i : Fin M, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
          · exact le_trans (natDegree_sub_le _ _)
              (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp)))
      _ = M := by simp
  let Pcoord (j : Fin (3 ^ M)) : Polynomial ℂ := Ssel * Qcoord j
  have hPcoord_deg : ∀ j, (Pcoord j).natDegree < 4 * k := by
    intro j
    have hmul : (Pcoord j).natDegree ≤ Ssel.natDegree + (Qcoord j).natDegree := natDegree_mul_le
    have hq := hQcoord_deg j
    omega
  choose Rcoord hRcoord_deg hPcoord_eq using fun j => poly_decomp_pA_pB k (by omega) (Pcoord j) (hPcoord_deg j)
  let Apoly : Fin 2 → Polynomial ℂ := fun r' =>
    if r' = 0 then C Astar * (1 - X) else C Astar * (1 - C (1 / 2) * X)
  let Bpoly : Fin 2 → Polynomial ℂ := fun r' =>
    if r' = 0 then C Bstar * (1 - C (1 / 2) * X) else C Bstar * (1 - X)
  have hAdeg : ∀ r, (Apoly r).natDegree ≤ 1 := by
    intro r; match r with
    | 0 =>
      simp only [Apoly, ↓reduceIte]
      exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp)))
    | 1 =>
      simp only [Apoly, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact le_trans (natDegree_C_mul_le _ _)
        (le_trans (natDegree_sub_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp))))
  have hBdeg : ∀ r, (Bpoly r).natDegree ≤ 1 := by
    intro r; match r with
    | 0 =>
      simp only [Bpoly, ↓reduceIte]
      exact le_trans (natDegree_C_mul_le _ _)
        (le_trans (natDegree_sub_le _ _) (max_le (by simp) (le_trans (natDegree_C_mul_le _ _) (by simp))))
    | 1 =>
      simp only [Bpoly, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp)))
  let Tpoly (r : Fin 2) (j : Fin (3 ^ M)) : Polynomial ℂ :=
    traceEval k (Rcoord j) (Apoly r) (Bpoly r)
  have hTdeg : ∀ r j, (Tpoly r j).natDegree ≤ U + 1 := fun r j =>
    traceEval_poly_natDegree_le (by omega) (Rcoord j) (hAdeg r) (hBdeg r)
  let splitIdx (idx : Fin (3 ^ N)) : Fin (3 ^ M) × Fin (3 ^ M) :=
    ((digitsP 3 M).symm (fun i => digitsP 3 N idx (ePos.symm (0, i))),
     (digitsP 3 M).symm (fun i => digitsP 3 N idx (ePos.symm (1, i))))
  let Wpoly (idx : Fin (3 ^ N)) : Polynomial ℂ :=
    Tpoly 0 (splitIdx idx).1 * Tpoly 1 (splitIdx idx).2
  have hWdeg : ∀ idx, (Wpoly idx).natDegree ≤ 2 * U + 2 := fun idx => by
    have h : (Wpoly idx).natDegree ≤ (Tpoly 0 (splitIdx idx).1).natDegree + (Tpoly 1 (splitIdx idx).2).natDegree :=
      natDegree_mul_le
    have h0 := hTdeg 0 (splitIdx idx).1
    have h1 := hTdeg 1 (splitIdx idx).2
    omega
  have hT_eval0 : ∀ r j, (Tpoly r j).eval 0 = vPlusPow M (1 - xStar) (1 - 2 * xStar) j := by
    intro r j
    have hev_eq : (Tpoly r j).eval 0 = traceEval k (Rcoord j) Astar Bstar := by
      have hA0 : (Apoly r).eval 0 = Astar := by match r with | 0 => simp [Apoly] | 1 => simp [Apoly]
      have hB0 : (Bpoly r).eval 0 = Bstar := by match r with | 0 => simp [Bpoly] | 1 => simp [Bpoly]
      simp only [Tpoly, traceEval, eval_finset_sum, eval_mul, eval_pow, eval_sub,
        Polynomial.algebraMap_eq, eval_C, hA0, hB0]
      rfl
    rw [hev_eq]
    have hpB_xF_ne : ∀ i : Fin 4, pBPoly.eval (xF i) ≠ 0 := by
      intro i h0
      have hFi : (fibrePoly xStar).eval (xF i) = 0 := by
        rw [hF_fac, eval_mul, eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
      simp only [fibrePoly, eval_sub, eval_mul, eval_C, h0, mul_zero, sub_zero] at hFi
      have hA0 : pAPoly.eval (xF i) = 0 := (mul_eq_zero.mp hFi).resolve_left hB_ne
      rw [pAPoly_eval] at hA0; rw [pBPoly_eval] at h0
      obtain ⟨hD, hE⟩ := polyA_polyB_no_common_zero hA0 h0
      have : (1 : ℂ) = 0 := by linear_combination 2 * hD - hE
      norm_num at this
    have huB : ∀ i : Fin 4, (Bstar / pBPoly.eval (xF i)) * pBPoly.eval (xF i) = Bstar :=
      fun i => div_mul_cancel₀ Bstar (hpB_xF_ne i)
    have huA : ∀ i : Fin 4, (Bstar / pBPoly.eval (xF i)) * pAPoly.eval (xF i) = Astar := by
      intro i
      have hFi : (fibrePoly xStar).eval (xF i) = 0 := by
        rw [hF_fac, eval_mul, eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
      simp only [fibrePoly, eval_sub, eval_mul, eval_C] at hFi
      have hEq : Bstar * pAPoly.eval (xF i) = Astar * pBPoly.eval (xF i) := sub_eq_zero.mp hFi
      rw [div_mul_eq_mul_div, hEq, mul_div_cancel_right₀ Astar (hpB_xF_ne i)]
    have htrace := traceEval_eq_root_sum (K := ℂ) (hk := by omega) (hRdeg := hRcoord_deg j)
      (hP := hPcoord_eq j) (hb := hB_ne) (x := xF) (u := fun i => Bstar / pBPoly.eval (xF i))
      (hfac := by
        change C Bstar * pAPoly.map (RingHom.id ℂ) - C Astar * pBPoly.map (RingHom.id ℂ) = _
        rw [Polynomial.map_id, Polynomial.map_id]; exact hF_fac)
      (hpB_ne := fun i => by change (pBPoly.map (RingHom.id ℂ)).eval (xF i) ≠ 0; rw [Polynomial.map_id]; exact hpB_xF_ne i)
      (huB := fun i => by change _ * (pBPoly.map (RingHom.id ℂ)).eval (xF i) = _; rw [Polynomial.map_id]; exact huB i)
      (huA := fun i => by change _ * (pAPoly.map (RingHom.id ℂ)).eval (xF i) = _; rw [Polynomial.map_id]; exact huA i)
    rw [htrace]
    have hmap_id : (Pcoord j).map (algebraMap ℂ ℂ) = Pcoord j := Polynomial.map_id
    rw [hmap_id]
    simp only [Pcoord, eval_mul]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · dsimp only [Ssel]
      rw [lagrangeBasis_eval_self hxF_inj 0, hxF0, one_mul, hQcoord_eval,
        div_self hB_ne, one_pow, mul_one]
    · intro i _ hi0; rw [lagrangeBasis_eval_ne hi0, zero_mul, zero_mul]
    · simp
  have hW_eval0 : ∀ idx, (Wpoly idx).eval 0 = vPlusPow N (1 - xStar) (1 - 2 * xStar) idx := by
    intro idx
    simp only [Wpoly, eval_mul, hT_eval0, vPlusPow, splitIdx, Equiv.apply_symm_apply]
    rw [← Equiv.prod_comp ePos.symm, Fintype.prod_prod_type, Fin.prod_univ_two]
  obtain ⟨h1, h2, hHermite⟩ := hermite_two_node U
  have hvec_hermite :
      vPlusPow N (1 - xStar) (1 - 2 * xStar) =
        (∑ j : Fin (U + 2), h1 j • fun idx => ((Wpoly idx).comp (X + C 1)).coeff j.val) +
        (∑ j : Fin (U + 1), h2 j • fun idx => ((Wpoly idx).comp (X + C 2)).coeff j.val) := by
    funext idx
    rw [← hW_eval0 idx, hHermite (Wpoly idx) (hWdeg idx)]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hvec_hermite]
  have hnode_mem : ∀ (t₀ : Fin 2) (q : ℕ), q ≤ U + 1 →
      (fun idx => ((Wpoly idx).comp (X + C ((t₀.val : ℂ) + 1))).coeff q) ∈
        Submodule.span ℂ (↑S_all : Set (Fin (3 ^ N) → ℂ)) := by
    intro t₀ q hq
    set tval : ℂ := (t₀.val : ℂ) + 1
    choose xps ups hxps0 hT_exp using fun r =>
      hensel_register_lift hU hA_ne hB_ne Ssel Rcoord hRcoord_deg
        (fun j => by simpa [Pcoord, Qcoord] using hPcoord_eq j) t₀ r
    let branchIdx (ab : Fin 4 × Fin 4) (r : Fin 2) : Fin 4 :=
      if r = stabReg t₀ then ab.1 else ab.2
    let wBranch (ab : Fin 4 × Fin 4) : PowerSeries ℂ :=
      (Ssel.aeval (xps 0 (branchIdx ab 0)) * ups 0 (branchIdx ab 0) ^ k) *
      (Ssel.aeval (xps 1 (branchIdx ab 1)) * ups 1 (branchIdx ab 1) ^ k)
    let xRoot0 (ab : Fin 4 × Fin 4) (r : Fin 2) : ℂ :=
      PowerSeries.coeff 0 (xps r (branchIdx ab r))
    let dxPs (ab : Fin 4 × Fin 4) (r : Fin 2) : PowerSeries ℂ :=
      xps r (branchIdx ab r) - PowerSeries.C (xRoot0 ab r)
    have hdx0 : ∀ ab r, PowerSeries.coeff 0 (dxPs ab r) = 0 := fun ab r => by
      simp [dxPs, xRoot0]
    let maskedBranch (ab : Fin 4 × Fin 4) (y : Fin m → Bool) : Fin (3 ^ N) → ℂ :=
      fun idx => PowerSeries.coeff q
        (wBranch ab * ∏ p : Fin N,
          let ri := ePos p
          let s : PowerSeries ℂ := PowerSeries.C (1 - (slotHits (sa.slots t₀ ri.1 ri.2) y : ℂ))
          if digitsP 3 N idx p = 0 then
            PowerSeries.C (1 - xRoot0 ab ri.1) + s * (-dxPs ab ri.1)
          else
            PowerSeries.C (1 - 2 * xRoot0 ab ri.1) + s * (-PowerSeries.C 2 * dxPs ab ri.1))
    have hunmasked :
        (fun idx => ((Wpoly idx).comp (X + C tval)).coeff q) =
        ∑ ab : Fin 4 × Fin 4, maskedBranch ab (fun _ => false) := by
      funext idx
      rw [Finset.sum_apply]
      have hcoeff_aeval : ((Wpoly idx).comp (X + C tval)).coeff q =
          PowerSeries.coeff q ((Wpoly idx).aeval (PowerSeries.C tval + PowerSeries.X)) := by
        have hcomp_eq : (Wpoly idx).aeval (PowerSeries.C tval + PowerSeries.X) =
            ((Wpoly idx).comp (X + C tval)).aeval PowerSeries.X := by
          rw [Polynomial.aeval_comp]; simp [add_comm]
        rw [hcomp_eq]
        generalize (Wpoly idx).comp (X + C tval) = P
        induction P using Polynomial.induction_on' with
        | add p₁ p₂ hp1 hp2 => simp [hp1, hp2]
        | monomial d c =>
          rw [Polynomial.aeval_monomial]
          change _ = PowerSeries.coeff q (PowerSeries.C c * PowerSeries.X ^ d)
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_monomial]
          by_cases h1 : d = q
          · subst h1; simp
          · simp [h1, Ne.symm h1]
      rw [hcoeff_aeval]
      dsimp only [Wpoly, Tpoly]
      rw [map_mul, hT_exp 0, hT_exp 1, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      have hterm_eq : ∀ ab : Fin 4 × Fin 4,
          maskedBranch ab (fun _ => false) idx =
          PowerSeries.coeff q
            (((Ssel.aeval (xps 0 (branchIdx ab 0)) * ups 0 (branchIdx ab 0) ^ k) *
              ∏ pos : Fin M, if digitsP 3 M (splitIdx idx).1 pos = 0 then 1 - xps 0 (branchIdx ab 0)
                             else 1 - PowerSeries.C 2 * xps 0 (branchIdx ab 0)) *
             ((Ssel.aeval (xps 1 (branchIdx ab 1)) * ups 1 (branchIdx ab 1) ^ k) *
              ∏ pos : Fin M, if digitsP 3 M (splitIdx idx).2 pos = 0 then 1 - xps 1 (branchIdx ab 1)
                             else 1 - PowerSeries.C 2 * xps 1 (branchIdx ab 1))) := by
        intro ab
        dsimp only [maskedBranch, wBranch]
        congr 1
        have hslot0 : ∀ L : List (Fin m), (slotHits L (fun _ => false) : ℂ) = 0 := fun L => by
          simp [slotHits]
        have hsimp_p : ∀ p : Fin N,
            (let ri := ePos p
             let s : PowerSeries ℂ := PowerSeries.C (1 - (slotHits (sa.slots t₀ ri.1 ri.2) (fun _ => false) : ℂ))
             if digitsP 3 N idx p = 0 then
               PowerSeries.C (1 - xRoot0 ab ri.1) + s * (-dxPs ab ri.1)
             else
               PowerSeries.C (1 - 2 * xRoot0 ab ri.1) + s * (-PowerSeries.C 2 * dxPs ab ri.1)) =
            if digitsP 3 N idx p = 0 then 1 - xps (ePos p).1 (branchIdx ab (ePos p).1)
            else 1 - PowerSeries.C 2 * xps (ePos p).1 (branchIdx ab (ePos p).1) := by
          intro p
          dsimp only
          rw [hslot0, sub_zero, map_one, one_mul]
          split_ifs <;> (simp [dxPs, map_sub, map_mul, map_one, map_ofNat]; try ring)
        simp_rw [hsimp_p]
        rw [← Equiv.prod_comp ePos.symm, Fintype.prod_prod_type, Fin.prod_univ_two]
        simp only [splitIdx, Equiv.apply_symm_apply]
        ring
      have hreindex :
          ∑ i0 : Fin 4, ∑ i1 : Fin 4,
            PowerSeries.coeff q
              (((Ssel.aeval (xps 0 i0) * ups 0 i0 ^ k) *
                ∏ pos : Fin M, if digitsP 3 M (splitIdx idx).1 pos = 0 then 1 - xps 0 i0
                               else 1 - PowerSeries.C 2 * xps 0 i0) *
               ((Ssel.aeval (xps 1 i1) * ups 1 i1 ^ k) *
                ∏ pos : Fin M, if digitsP 3 M (splitIdx idx).2 pos = 0 then 1 - xps 1 i1
                               else 1 - PowerSeries.C 2 * xps 1 i1)) =
          ∑ α : Fin 4, ∑ β : Fin 4, maskedBranch (α, β) (fun _ => false) idx := by
        simp_rw [hterm_eq]
        have ht0 : t₀ = 0 ∨ t₀ = 1 := by omega
        rcases ht0 with rfl | rfl
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          simp [branchIdx, stabReg]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          simp [branchIdx, stabReg]
      rw [← hreindex, map_sum]
      refine Finset.sum_congr rfl fun i0 _ => by rw [map_sum]
    rw [hunmasked]
    refine Submodule.sum_mem _ fun ab _ => ?_
    have hbool : maskedBranch ab (fun _ => false) =
        ∑ y ∈ masks,
          ((-1 : ℂ) ^ (maskWeight y - a) * (Nat.choose (maskWeight y - 1) (a - 1) : ℂ)) •
            maskedBranch ab y := by
      funext idx
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      let slotsN : Fin N → List (Fin m) := fun p => sa.slots t₀ (ePos p).1 (ePos p).2
      let v₀N : Fin N → ℂ := fun p =>
        if digitsP 3 N idx p = 0 then 1 - xRoot0 ab (ePos p).1 else 1 - 2 * xRoot0 ab (ePos p).1
      let dN : Fin N → PowerSeries ℂ := fun p =>
        if digitsP 3 N idx p = 0 then -dxPs ab (ePos p).1 else -PowerSeries.C 2 * dxPs ab (ePos p).1
      have hdN0 : ∀ p, PowerSeries.coeff 0 (dN p) = 0 := fun p => by
        dsimp only [dN]
        split_ifs
        · rw [map_neg, hdx0, neg_zero]
        · rw [neg_mul, map_neg, PowerSeries.coeff_C_mul, hdx0, mul_zero, neg_zero]
      obtain ⟨I, c, S, hdegS, hmon⟩ := masked_prod_coeff_degree_le slotsN (wBranch ab) v₀N dN hdN0 q
      have hmb_eq : ∀ y : Fin m → Bool,
          maskedBranch ab y idx = ∑ j ∈ I, c j * if ∀ b ∈ S j, y b = true then 1 else 0 := by
        intro y
        rw [← hmon y]
        dsimp only [maskedBranch, slotsN, v₀N, dN]
        congr 2
        refine Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl
      simp_rw [hmb_eq]
      have hS_le : ∀ j ∈ I, (S j).card ≤ m - a := fun j hj => le_trans (hdegS j hj) (by omega)
      rw [boolean_layer_of_monomial_sum ha ham I c S hS_le]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      by_cases hSe : S j = ∅
      · simp [hSe]
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        rw [if_neg hSe, if_neg (fun h => by simpa using h b hb)]
    rw [hbool]
    refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
    have hcell_sub : S_cell t₀ y ab.1 ab.2 ⊆ S_all := by
      intro σ hσ
      simp only [S_all, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨t₀, y, hy, ab, hσ⟩
    refine Submodule.span_mono (Finset.coe_subset.mpr hcell_sub) ?_
    let D_cls (c : clsType) : PowerSeries ℂ :=
      PowerSeries.C (1 - xRoot0 ab c.1) + PowerSeries.C (1 - (c.2.val : ℂ)) * (-dxPs ab c.1)
    let E_cls (c : clsType) : PowerSeries ℂ :=
      PowerSeries.C (1 - 2 * xRoot0 ab c.1) + PowerSeries.C (1 - (c.2.val : ℂ)) * (-PowerSeries.C 2 * dxPs ab c.1)
    let V_cls (c : clsType) (idx_c : Fin (3 ^ szOf t₀ y c)) : PowerSeries ℂ :=
      ∏ j : Fin (szOf t₀ y c), if digitsP 3 (szOf t₀ y c) idx_c j = 0 then D_cls c else E_cls c
    have hmb_cauchy : maskedBranch ab y =
        ∑ p ∈ (Finset.univ : Finset (Fin (q + 1) × (clsType → Fin (q + 1)))).filter
          (fun p => p.1.val + ∑ c : clsType, (p.2 c).val = q),
          PowerSeries.coeff p.1.val (wBranch ab) •
            fiberProd (ePart t₀ y) (fun c idx_c => PowerSeries.coeff (p.2 c).val (V_cls c idx_c)) := by
      funext idx
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, fiberProd]
      rw [← coeff_mul_prod_powerSeries]
      dsimp only [maskedBranch]
      congr 2
      rw [← Equiv.prod_comp (ePart t₀ y).symm, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun c _ => ?_
      dsimp only [V_cls]
      simp only [Equiv.apply_symm_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hcls := hePart_cls t₀ y c j
      have hri1 : (ePos ((ePart t₀ y).symm ⟨c, j⟩)).1 = c.1 := (Prod.mk.inj hcls).1
      have hhit : slotHits (sa.slots t₀ (ePos ((ePart t₀ y).symm ⟨c, j⟩)).1
          (ePos ((ePart t₀ y).symm ⟨c, j⟩)).2) y = c.2.val := congrArg Fin.val (Prod.mk.inj hcls).2
      dsimp only [D_cls, E_cls]
      rw [hhit, hri1]
    rw [hmb_cauchy]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    refine fiberProd_mem_span (ePart t₀ y) (L_cls t₀ y ab.1 ab.2) _ fun c => ?_
    by_cases hcS : c = (stabReg t₀, hOne)
    · have hV_const : ∀ idx_c, V_cls c idx_c =
          PowerSeries.C ((rootAScale ab.1) ^ szOf t₀ y c *
            d4Vec (fun _ : Fin (szOf t₀ y c) => rootAAtom ab.1) idx_c) := by
        intro idx_c
        have h1 : (1 - (c.2.val : ℂ)) = 0 := by rw [hcS]; simp [hOne]
        have hx0_eq : xRoot0 ab c.1 = rootA ab.1 := by
          dsimp [xRoot0, branchIdx]; rw [hcS]; simp [hxps0]
        have hD : D_cls c = PowerSeries.C (1 - rootA ab.1) := by
          dsimp only [D_cls]; rw [h1, hx0_eq, map_zero, zero_mul, add_zero]
        have hE : E_cls c = PowerSeries.C (1 - 2 * rootA ab.1) := by
          dsimp only [E_cls]; rw [h1, hx0_eq, map_zero, zero_mul, add_zero]
        simp only [V_cls, hD, hE, d4Vec, map_mul, map_pow, map_prod]
        have hpow_const : PowerSeries.C (rootAScale ab.1) ^ szOf t₀ y c =
            ∏ _j : Fin (szOf t₀ y c), PowerSeries.C (rootAScale ab.1) := by
          simp [Finset.prod_const]
        rw [hpow_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hch := congrFun (chartR_rootA ab.1) (digitsP 3 (szOf t₀ y c) idx_c j)
        simp only [chartR, vPlusVec_eq_ite, Pi.smul_apply, smul_eq_mul] at hch
        split_ifs with hz
        · rw [if_pos hz] at hch; rw [hch, map_mul]
        · rw [if_neg hz] at hch; rw [hch, map_mul]
      have hvec : (fun idx_c => PowerSeries.coeff (p.2 c).val (V_cls c idx_c)) =
          (if (p.2 c).val = 0 then (rootAScale ab.1) ^ szOf t₀ y c else 0) •
            d4Vec (fun _ : Fin (szOf t₀ y c) => rootAAtom ab.1) := by
        funext idx_c
        rw [hV_const idx_c, PowerSeries.coeff_C]
        split_ifs <;> simp
      rw [hvec]
      have heq_S : L_cls t₀ y ab.1 ab.2 c = {d4Vec (fun _ => rootAAtom ab.1)} := by
        dsimp only [L_cls]; rw [if_pos hcS]
      rw [heq_S]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · by_cases hcN : c = (norReg t₀, hOne)
      · have hstab_ne_nor : stabReg t₀ ≠ norReg t₀ := by match t₀ with | 0 => decide | 1 => decide
        have hV_const : ∀ idx_c, V_cls c idx_c =
            PowerSeries.C ((rootBScale ab.2) ^ szOf t₀ y c *
              ∏ j : Fin (szOf t₀ y c), norRay ab.2 (digitsP 3 (szOf t₀ y c) idx_c j)) := by
          intro idx_c
          have h1 : (1 - (c.2.val : ℂ)) = 0 := by rw [hcN]; simp [hOne]
          have hx0_eq : xRoot0 ab c.1 = rootB ab.2 := by
            dsimp [xRoot0, branchIdx]; rw [hcN]
            simp [hstab_ne_nor.symm, hxps0]
          have hD : D_cls c = PowerSeries.C (1 - rootB ab.2) := by
            dsimp only [D_cls]; rw [h1, hx0_eq, map_zero, zero_mul, add_zero]
          have hE : E_cls c = PowerSeries.C (1 - 2 * rootB ab.2) := by
            dsimp only [E_cls]; rw [h1, hx0_eq, map_zero, zero_mul, add_zero]
          simp only [V_cls, hD, hE, map_mul, map_pow, map_prod]
          have hpow_const : PowerSeries.C (rootBScale ab.2) ^ szOf t₀ y c =
              ∏ _j : Fin (szOf t₀ y c), PowerSeries.C (rootBScale ab.2) := by
            simp [Finset.prod_const]
          rw [hpow_const, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hch := congrFun (chartR_rootB ab.2) (digitsP 3 (szOf t₀ y c) idx_c j)
          simp only [chartR, vPlusVec_eq_ite, Pi.smul_apply, smul_eq_mul] at hch
          split_ifs with hz
          · rw [if_pos hz] at hch; rw [hch, map_mul]
          · rw [if_neg hz] at hch; rw [hch, map_mul]
        have hvec : (fun idx_c => PowerSeries.coeff (p.2 c).val (V_cls c idx_c)) =
            (if (p.2 c).val = 0 then (rootBScale ab.2) ^ szOf t₀ y c else 0) •
              (fun idx_c => ∏ j : Fin (szOf t₀ y c), norRay ab.2 (digitsP 3 (szOf t₀ y c) idx_c j)) := by
          funext idx_c
          rw [hV_const idx_c, PowerSeries.coeff_C]
          split_ifs <;> simp
        rw [hvec]
        have heq_N : L_cls t₀ y ab.1 ab.2 c = L_nor ab.2 (szOf t₀ y c) := by
          dsimp only [L_cls]; rw [if_neg hcS, if_pos hcN]
        rw [heq_N]
        exact Submodule.smul_mem _ _ (hL_nor_span ab.2 (szOf t₀ y c))
      · have heq_M : L_cls t₀ y ab.1 ab.2 c = L_sym (szOf t₀ y c) := by
          dsimp only [L_cls]; rw [if_neg hcS, if_neg hcN]
        rw [heq_M]
        exact hL_sym_span (szOf t₀ y c)
          (coeff_vPlus_powerSeries_pow_mem_SymVPlus (D_cls c) (E_cls c) (p.2 c).val)
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have h01 : (((0 : Fin 2).val : ℂ) + 1) = 1 := by norm_num
    rw [← h01]; exact hnode_mem 0 j.val (Nat.le_of_lt_succ j.isLt)
  · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have h12 : (((1 : Fin 2).val : ℂ) + 1) = 2 := by norm_num
    rw [← h12]; exact hnode_mem 1 j.val (Nat.le_of_lt j.isLt)

end VPlusTetra
