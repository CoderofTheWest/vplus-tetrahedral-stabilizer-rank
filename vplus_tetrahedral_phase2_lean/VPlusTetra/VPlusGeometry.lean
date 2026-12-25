/-
VPlusTetra.VPlusGeometry
========================
Track C — Section 1 Tetrahedral Geometry of `V_+`, Symmetric Power Common-List Rank
`R(n) = symVPlusRank n`, Clifford Group `G_4` preserving `V_+` and permuting `D_1`,
Degree-4 Tetrahedral Map `(A, B)`, Exact Wronskian `W(A, B)`, `|H_3⟩` at `J = 1/4`,
and the `SL_2(ℤ)` Affine Chart `r(x)` with Explicit Simple Roots of `p_A` and `p_B`.

Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.Core
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Complex.Basic

namespace VPlusTetra

open scoped BigOperators Matrix
open Polynomial

/-! ### 1. Symmetric power subspace `Sym^n(V_+)` and pure-product common-list rank `R(n)` -/

/-- Number of `0` coordinates in a qutrit computational basis string `x : Fin n → ZMod 3`. -/
def countZeros {n : ℕ} (x : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = 0)).card

theorem countZeros_le {n : ℕ} (x : Fin n → ZMod 3) : countZeros x ≤ n := by
  simpa [countZeros] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => x i = 0))

/-- Standard symmetric parity-even basis vector `e_{n, a}` (`0 ≤ a ≤ n`):
    entry is `1` if `countZeros (digitsP 3 n idx) = a`, else `0`. -/
noncomputable def symBasis (n : ℕ) (a : Fin (n + 1)) : Fin (3 ^ n) → ℂ :=
  fun idx => if countZeros (digitsP 3 n idx) = a.val then 1 else 0

/-- The `(n + 1)`-dimensional symmetric tensor power `Sym^n(V_+) ⊂ (ℂ³)^{⊗ n}`. -/
noncomputable def SymVPlus (n : ℕ) : Submodule ℂ (Fin (3 ^ n) → ℂ) :=
  Submodule.span ℂ (Set.range (symBasis n))

/-- Pure symmetric tensor power `(D, E, E)^{⊗ n} ∈ Sym^n(V_+)`. -/
noncomputable def vPlusPow (n : ℕ) (D E : ℂ) : Fin (3 ^ n) → ℂ :=
  fun idx => ∏ i : Fin n, vPlusVec D E (digitsP 3 n idx i)

theorem vPlusVec_eq_ite (D E : ℂ) (z : ZMod 3) :
    vPlusVec D E z = if z = 0 then D else E := by
  rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp [vPlusVec, show (2 : ZMod 3) ≠ 0 by decide]

theorem vPlusPow_apply (n : ℕ) (D E : ℂ) (idx : Fin (3 ^ n)) :
    vPlusPow n D E idx =
      D ^ countZeros (digitsP 3 n idx) * E ^ (n - countZeros (digitsP 3 n idx)) := by
  classical
  unfold vPlusPow countZeros
  simp_rw [vPlusVec_eq_ite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have hcomp :
      (Finset.univ.filter (fun i : Fin n => digitsP 3 n idx i = 0)).card +
      (Finset.univ.filter (fun i : Fin n => ¬ digitsP 3 n idx i = 0)).card = n := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n => digitsP 3 n idx i = 0)
  omega

theorem vPlusPow_eq_sum_symBasis (n : ℕ) (D E : ℂ) :
    vPlusPow n D E = ∑ a : Fin (n + 1), (D ^ a.val * E ^ (n - a.val)) • symBasis n a := by
  funext idx
  rw [vPlusPow_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, symBasis, mul_ite, mul_one, mul_zero]
  let a₀ : Fin (n + 1) := ⟨countZeros (digitsP 3 n idx), Nat.lt_succ_of_le (countZeros_le _)⟩
  rw [Finset.sum_eq_single a₀]
  · simp [a₀]
  · intro b _ hb
    have hne : countZeros (digitsP 3 n idx) ≠ b.val := fun h => hb (Fin.ext h.symm)
    rw [if_neg hne]
  · simp

theorem vPlusPow_mem_SymVPlus (n : ℕ) (D E : ℂ) : vPlusPow n D E ∈ SymVPlus n := by
  rw [vPlusPow_eq_sum_symBasis]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem h3Vec_eq_vPlusPow (n : ℕ) : h3Vec n = vPlusPow n (1 + (Real.sqrt 3 : ℂ)) 1 := rfl

theorem h3Vec_mem_SymVPlus (n : ℕ) : h3Vec n ∈ SymVPlus n :=
  vPlusPow_mem_SymVPlus n _ _

theorem norStdVec_eq_vPlusPow (n : ℕ) : norStdVec n = vPlusPow n 0 1 := rfl

theorem norStdVec_mem_SymVPlus (n : ℕ) : norStdVec n ∈ SymVPlus n :=
  vPlusPow_mem_SymVPlus n _ _

/-- Any vector `v : Fin (3^n) → ℂ` depending only on `countZeros (digitsP 3 n idx)` lies in `SymVPlus n`. -/
theorem mem_SymVPlus_of_countZeros {n : ℕ} (f : ℕ → ℂ) :
    (fun idx : Fin (3 ^ n) => f (countZeros (digitsP 3 n idx))) ∈ SymVPlus n := by
  have heq : (fun idx : Fin (3 ^ n) => f (countZeros (digitsP 3 n idx))) =
      ∑ a : Fin (n + 1), f a.val • symBasis n a := by
    funext idx
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, symBasis, mul_ite, mul_one, mul_zero]
    let a₀ : Fin (n + 1) := ⟨countZeros (digitsP 3 n idx), Nat.lt_succ_of_le (countZeros_le _)⟩
    rw [Finset.sum_eq_single a₀]
    · simp [a₀]
    · intro b _ hb
      have hne : countZeros (digitsP 3 n idx) ≠ b.val := fun h => hb (Fin.ext h.symm)
      rw [if_neg hne]
    · simp
  rw [heq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Common-list decomposition cardinalities for `Sym^n(V_+)` strictly inside `D_n`. -/
def SymDecompCards (n : ℕ) : Set ℕ :=
  { k | ∃ S : Finset (Fin (3 ^ n) → ℂ),
          S.card = k ∧ (∀ σ ∈ S, IsD4Prod σ) ∧
          SymVPlus n ≤ Submodule.span ℂ (↑S : Set (Fin (3 ^ n) → ℂ)) }

/-- Pure-product common-list rank `R(n) = χ_prod(Sym^n(V_+))` strictly over the 4-atom
    dictionary `D_n`. -/
noncomputable def symVPlusRank (n : ℕ) : ℕ :=
  sInf (SymDecompCards n)

theorem symVPlusRank_le_of_decomp {n : ℕ} {S : Finset (Fin (3 ^ n) → ℂ)}
    (hstab : ∀ σ ∈ S, IsD4Prod σ)
    (hspan : SymVPlus n ≤ Submodule.span ℂ (↑S : Set (Fin (3 ^ n) → ℂ))) :
    symVPlusRank n ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hstab, hspan⟩

/-- Elementary indicator expansion proving `{u_0, u_1}^{⊗ n}` spans `Sym^n(V_+)`,
    so `R(n) ≤ 2^n` and `SymDecompCards n` is always nonempty. -/
theorem symDecompCards_two_pow_bound (n : ℕ) :
    ∃ S : Finset (Fin (3 ^ n) → ℂ),
      S.card ≤ 2 ^ n ∧ (∀ σ ∈ S, IsD4Prod σ) ∧
      SymVPlus n ≤ Submodule.span ℂ (↑S : Set (Fin (3 ^ n) → ℂ)) := by
  classical
  let atomOf : Bool → D1Atom := fun b => if b then .uPhase 0 else .u0
  let σ : (Fin n → Bool) → (Fin (3 ^ n) → ℂ) := fun s => d4Vec (fun i => atomOf (s i))
  let S : Finset (Fin (3 ^ n) → ℂ) := Finset.univ.image σ
  refine ⟨S, ?_, ?_, ?_⟩
  · refine le_trans Finset.card_image_le ?_
    simp [Fintype.card_pi]
  · intro τ hτ
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hτ
    exact ⟨fun i => atomOf (s i), rfl⟩
  · rw [SymVPlus, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    -- Express `symBasis n a` as a sum over subsets `T ⊆ Fin n` of size `a`, where each subset
    -- indicator `∏ i, (if i ∈ T then u_0 else u_1 - u_0)` expands in `{u_0, u_1}^{⊗ n}`.
    let indT (T : Finset (Fin n)) : Fin (3 ^ n) → ℂ :=
      fun idx => ∏ i : Fin n,
        if i ∈ T then d1Vec .u0 (digitsP 3 n idx i)
        else (d1Vec (.uPhase 0) (digitsP 3 n idx i) - d1Vec .u0 (digitsP 3 n idx i))
    have hindT_val : ∀ T idx,
        indT T idx = if Finset.univ.filter (fun i : Fin n => digitsP 3 n idx i = 0) = T
                     then 1 else 0 := by
      intro T idx
      have hfactor : ∀ i : Fin n,
          (if i ∈ T then d1Vec .u0 (digitsP 3 n idx i)
           else (d1Vec (.uPhase 0) (digitsP 3 n idx i) - d1Vec .u0 (digitsP 3 n idx i))) =
          if (digitsP 3 n idx i = 0 ↔ i ∈ T) then 1 else 0 := by
        intro i
        generalize digitsP 3 n idx i = z
        by_cases hi : i ∈ T <;> rcases zmod3_cases z with rfl | rfl | rfl <;>
          simp [hi, d1Vec, show (2 : ZMod 3) ≠ 0 by decide]
      simp_rw [indT, hfactor]
      by_cases hEq : Finset.univ.filter (fun i : Fin n => digitsP 3 n idx i = 0) = T
      · rw [if_pos hEq]
        refine Finset.prod_eq_one fun i _ => ?_
        have hiff : digitsP 3 n idx i = 0 ↔ i ∈ T := by
          rw [← hEq, Finset.mem_filter]; simp
        rw [if_pos hiff]
      · rw [if_neg hEq]
        have hex : ∃ i : Fin n, ¬ (digitsP 3 n idx i = 0 ↔ i ∈ T) := by
          by_contra hall; push Not at hall
          apply hEq; ext i; simp [hall i]
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
    have hsym_eq : symBasis n a =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = a.val), indT T := by
      funext idx
      rw [Finset.sum_apply]
      simp_rw [hindT_val]
      let T₀ := Finset.univ.filter (fun i : Fin n => digitsP 3 n idx i = 0)
      by_cases hcard : T₀.card = a.val
      · simp only [symBasis, countZeros, T₀] at hcard ⊢
        rw [if_pos hcard, Finset.sum_eq_single T₀]
        · simp [T₀]
        · intro T _ hT; exact if_neg (Ne.symm hT)
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hcard⟩) hnot
      · simp only [symBasis, countZeros, T₀] at hcard ⊢
        rw [if_neg hcard]
        symm
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [if_neg]
        intro hEq
        have hTc := (Finset.mem_filter.mp hT).2
        exact hcard (hEq.symm ▸ hTc)
    rw [hsym_eq]
    refine Submodule.sum_mem _ fun T _ => ?_
    have hind_mem : indT T ∈ Submodule.span ℂ (↑S : Set (Fin (3 ^ n) → ℂ)) := by
      let coeff (i : Fin n) (b : Bool) : ℂ :=
        if i ∈ T then (if b then 0 else 1) else (if b then 1 else -1)
      have hexp : indT T = ∑ s : Fin n → Bool, (∏ i, coeff i (s i)) • σ s := by
        funext idx
        simp only [indT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, σ, d4Vec]
        have hstep : ∀ i : Fin n,
            (if i ∈ T then d1Vec .u0 (digitsP 3 n idx i)
             else d1Vec (.uPhase 0) (digitsP 3 n idx i) - d1Vec .u0 (digitsP 3 n idx i)) =
            ∑ b : Bool, coeff i b * d1Vec (atomOf b) (digitsP 3 n idx i) := by
          intro i
          rw [Fintype.sum_bool]
          by_cases hi : i ∈ T
          · simp [coeff, atomOf, hi]
          · simp [coeff, atomOf, hi]; ring
        simp_rw [hstep]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.prod_mul_distrib]
      rw [hexp]
      exact Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem σ (Finset.mem_univ s))))
    exact hind_mem

theorem symDecompCards_nonempty (n : ℕ) : (SymDecompCards n).Nonempty := by
  obtain ⟨S, _, hs, hsp⟩ := symDecompCards_two_pow_bound n
  exact ⟨S.card, S, rfl, hs, hsp⟩

theorem symVPlusRank_le_two_pow (n : ℕ) : symVPlusRank n ≤ 2 ^ n := by
  obtain ⟨S, hcard, hs, hsp⟩ := symDecompCards_two_pow_bound n
  exact le_trans (symVPlusRank_le_of_decomp hs hsp) hcard

theorem symVPlusRank_pos (n : ℕ) : 1 ≤ symVPlusRank n := by
  obtain ⟨S, hcard, _, hsp⟩ := Nat.sInf_mem (symDecompCards_nonempty n)
  change 1 ≤ sInf (SymDecompCards n)
  rw [← hcard]
  by_contra hlt
  push Not at hlt
  have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [hS, Finset.coe_empty, Submodule.span_empty] at hsp
  have h0 : symBasis n ⟨0, Nat.zero_lt_succ n⟩ ∈ SymVPlus n :=
    Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
  have hzero : symBasis n ⟨0, Nat.zero_lt_succ n⟩ = 0 := hsp h0
  let idx1 : Fin (3 ^ n) := (digitsP 3 n).symm (fun _ => 1)
  have hval := congrFun hzero idx1
  have hcz : countZeros (digitsP 3 n idx1) = 0 := by
    simp [idx1, countZeros]
  simp [symBasis, hcz] at hval

theorem symVPlusRank_zero : symVPlusRank 0 = 1 := by
  have hle : symVPlusRank 0 ≤ 1 := by simpa using symVPlusRank_le_two_pow 0
  have hge : 1 ≤ symVPlusRank 0 := symVPlusRank_pos 0
  omega

/-- Every vector in `Sym^n(V_+)` has `d4Rank ≤ R(n)`. -/
theorem d4Rank_le_symVPlusRank {n : ℕ} {ψ : Fin (3 ^ n) → ℂ} (hψ : ψ ∈ SymVPlus n) :
    d4Rank ψ ≤ symVPlusRank n := by
  obtain ⟨S, hcard, hs, hsp⟩ := Nat.sInf_mem (symDecompCards_nonempty n)
  change d4Rank ψ ≤ sInf (SymDecompCards n)
  rw [← hcard]
  exact stabRank_le_of_decomp hs (hsp hψ)

theorem d4Decomp_of_mem_SymVPlus {n : ℕ} {ψ : Fin (3 ^ n) → ℂ} (hψ : ψ ∈ SymVPlus n) :
    (DecompCards (IsD4Prod (n := n)) ψ).Nonempty := by
  obtain ⟨S, _, hs, hsp⟩ := Nat.sInf_mem (symDecompCards_nonempty n)
  exact ⟨S.card, S, rfl, hs, hsp hψ⟩

theorem d4Rank_h3Vec_le_symVPlusRank (n : ℕ) : d4Rank (h3Vec n) ≤ symVPlusRank n :=
  d4Rank_le_symVPlusRank (h3Vec_mem_SymVPlus n)

theorem prodStabRank_h3Vec_le_symVPlusRank (n : ℕ) : prodStabRank (h3Vec n) ≤ symVPlusRank n :=
  le_trans (prodStabRank_le_d4Rank (d4Decomp_of_mem_SymVPlus (h3Vec_mem_SymVPlus n)))
    (d4Rank_h3Vec_le_symVPlusRank n)

theorem stabRankP_h3Vec_le_symVPlusRank (n : ℕ) : stabRankP 3 (h3Vec n) ≤ symVPlusRank n :=
  le_trans (stabRankP_le_d4Rank (d4Decomp_of_mem_SymVPlus (h3Vec_mem_SymVPlus n)))
    (d4Rank_h3Vec_le_symVPlusRank n)

/-- **Submultiplicativity of `R(n)`:** `R(n₁ + n₂) ≤ R(n₁) * R(n₂)`. -/
theorem symVPlusRank_add_le (n₁ n₂ : ℕ) :
    symVPlusRank (n₁ + n₂) ≤ symVPlusRank n₁ * symVPlusRank n₂ := by
  classical
  obtain ⟨S₁, hc₁, hs₁, hsp₁⟩ := Nat.sInf_mem (symDecompCards_nonempty n₁)
  obtain ⟨S₂, hc₂, hs₂, hsp₂⟩ := Nat.sInf_mem (symDecompCards_nonempty n₂)
  change symVPlusRank (n₁ + n₂) ≤ sInf (SymDecompCards n₁) * sInf (SymDecompCards n₂)
  rw [← hc₁, ← hc₂]
  let S := (S₁ ×ˢ S₂).image (fun p => prodVecAppend p.1 p.2)
  refine le_trans (symVPlusRank_le_of_decomp (S := S) ?_ ?_)
    (le_trans Finset.card_image_le (by simp))
  · intro τ hτ
    obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.mp hτ
    exact (hs₁ σ₁ (Finset.mem_product.mp hp).1).append (hs₂ σ₂ (Finset.mem_product.mp hp).2)
  · rw [SymVPlus, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hsplit : symBasis (n₁ + n₂) a =
        ∑ a₁ : Fin (n₁ + 1), ∑ a₂ : Fin (n₂ + 1),
          if a₁.val + a₂.val = a.val then prodVecAppend (symBasis n₁ a₁) (symBasis n₂ a₂) else 0 := by
      funext idx
      simp only [Finset.sum_apply]
      let xL : Fin n₁ → ZMod 3 := fun i => digitsP 3 (n₁ + n₂) idx (Fin.castAdd n₂ i)
      let xR : Fin n₂ → ZMod 3 := fun j => digitsP 3 (n₁ + n₂) idx (Fin.natAdd n₁ j)
      have hcz : countZeros (digitsP 3 (n₁ + n₂) idx) = countZeros xL + countZeros xR := by
        unfold countZeros
        let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
        have hcard :
            (Finset.univ.filter (fun i : Fin (n₁ + n₂) => digitsP 3 (n₁ + n₂) idx i = 0)).card =
            (Finset.univ.filter (fun s : Fin n₁ ⊕ Fin n₂ => digitsP 3 (n₁ + n₂) idx (e s) = 0)).card := by
          refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simpa using hi
          · intro i₁ _ i₂ _ h; exact e.symm.injective h
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact ⟨e s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, e.symm_apply_apply s⟩
        rw [hcard]
        have hdisj :
            Finset.univ.filter (fun s : Fin n₁ ⊕ Fin n₂ => digitsP 3 (n₁ + n₂) idx (e s) = 0) =
            (Finset.univ.filter (fun i : Fin n₁ => xL i = 0)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter (fun j : Fin n₂ => xR j = 0)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext s; cases s with
          | inl i => simp [e, xL]
          | inr j => simp [e, xR]
        rw [hdisj, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp at hs1 hs2
        rcases hs1 with ⟨_, _, rfl⟩
        rcases hs2 with ⟨_, _, h⟩
        cases h
      let a₁₀ : Fin (n₁ + 1) := ⟨countZeros xL, Nat.lt_succ_of_le (countZeros_le _)⟩
      let a₂₀ : Fin (n₂ + 1) := ⟨countZeros xR, Nat.lt_succ_of_le (countZeros_le _)⟩
      have hterm : ∀ a₁ a₂,
          (if a₁.val + a₂.val = a.val then prodVecAppend (symBasis n₁ a₁) (symBasis n₂ a₂) else 0) idx =
          if a₁ = a₁₀ ∧ a₂ = a₂₀ ∧ a₁.val + a₂.val = a.val then 1 else 0 := by
        intro a₁ a₂
        by_cases hsum : a₁.val + a₂.val = a.val
        · rw [if_pos hsum]
          simp only [prodVecAppend, symBasis, Equiv.apply_symm_apply]
          change (if countZeros xL = a₁.val then (1 : ℂ) else 0) *
                 (if countZeros xR = a₂.val then 1 else 0) =
                 if a₁ = a₁₀ ∧ a₂ = a₂₀ ∧ a₁.val + a₂.val = a.val then 1 else 0
          by_cases h1 : a₁ = a₁₀ <;> by_cases h2 : a₂ = a₂₀
          · subst h1; subst h2; simp [a₁₀, a₂₀, hsum]
          · have h2' : countZeros xR ≠ a₂.val := fun h => h2 (Fin.ext h.symm)
            simp [h1, h2, h2']
          · have h1' : countZeros xL ≠ a₁.val := fun h => h1 (Fin.ext h.symm)
            simp [h1, h1']
          · have h1' : countZeros xL ≠ a₁.val := fun h => h1 (Fin.ext h.symm)
            simp [h1, h1']
        · rw [if_neg hsum]; simp [hsum]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a₁₀]
      · rw [Finset.sum_eq_single a₂₀]
        · simp [symBasis, hcz, a₁₀, a₂₀]
        · intro a₂ _ ha₂; simp [ha₂]
        · simp
      · intro a₁ _ ha₁
        refine Finset.sum_eq_zero fun a₂ _ => by simp [ha₁]
      · simp
    rw [hsplit]
    refine Submodule.sum_mem _ fun a₁ _ => Submodule.sum_mem _ fun a₂ _ => ?_
    split_ifs
    · have h1 : symBasis n₁ a₁ ∈ Submodule.span ℂ (↑S₁ : Set (Fin (3 ^ n₁) → ℂ)) :=
        hsp₁ (Submodule.subset_span ⟨a₁, rfl⟩)
      have h2 : symBasis n₂ a₂ ∈ Submodule.span ℂ (↑S₂ : Set (Fin (3 ^ n₂) → ℂ)) :=
        hsp₂ (Submodule.subset_span ⟨a₂, rfl⟩)
      rw [Finsupp.mem_span_iff_linearCombination] at h1 h2
      obtain ⟨c₁, hc₁'⟩ := h1
      obtain ⟨c₂, hc₂'⟩ := h2
      rw [← hc₁', ← hc₂']
      have heq : prodVecAppend
          (Finsupp.linearCombination ℂ (fun x : (↑S₁ : Set (Fin (3 ^ n₁) → ℂ)) => (x : Fin (3 ^ n₁) → ℂ)) c₁)
          (Finsupp.linearCombination ℂ (fun y : (↑S₂ : Set (Fin (3 ^ n₂) → ℂ)) => (y : Fin (3 ^ n₂) → ℂ)) c₂) =
          ∑ x ∈ c₁.support, ∑ y ∈ c₂.support, (c₁ x * c₂ y) • prodVecAppend x.1 y.1 := by
        funext idx
        simp only [prodVecAppend, Finsupp.linearCombination_apply, Finsupp.sum,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [heq]
      refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x.1, y.1), Finset.mem_product.mpr ⟨x.2, y.2⟩, rfl⟩)
    · exact Submodule.zero_mem _

/-! ### 2. Single-qutrit Clifford group `G_4` preserving `V_+` and permuting `D_1` -/

/-- Qutrit Fourier gate `F₃ = (1/√3) (ω^{ij})`. -/
noncomputable def qutritF3 : Matrix (ZMod 3) (ZMod 3) ℂ :=
  fun i j => (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (i * j).val

/-- Symmetric qutrit Clifford phase gate `P = diag(1, ω, ω)` (`P |z⟩ = ω^{z^2} |z⟩`). -/
noncomputable def qutritP : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.diagonal (fun z : ZMod 3 => omega3 ^ (z ^ 2).val)

/-- The 4 single-qutrit Clifford gates `G_4 = {I, F₃, P F₃, P² F₃}` from Lemma 1.1. -/
noncomputable def cliffordG4 : Fin 4 → Matrix (ZMod 3) (ZMod 3) ℂ
  | 0 => 1
  | 1 => qutritF3
  | 2 => qutritP * qutritF3
  | 3 => qutritP * qutritP * qutritF3

theorem qutritF3_mulVec_vPlusVec (D E : ℂ) :
    qutritF3 *ᵥ vPlusVec D E =
      vPlusVec ((Real.sqrt 3 : ℂ)⁻¹ * (D + 2 * E)) ((Real.sqrt 3 : ℂ)⁻¹ * (D - E)) := by
  funext z
  simp only [Matrix.mulVec, dotProduct, qutritF3, sum_zmod3]
  have h12 : ((1 : ZMod 3) * 2).val = 2 := rfl
  have h21 : ((2 : ZMod 3) * 1).val = 2 := rfl
  have h22 : ((2 : ZMod 3) * 2).val = 1 := rfl
  rcases zmod3_cases z with rfl | rfl | rfl
  · simp [vPlusVec]; ring
  · simp only [vPlusVec, mul_zero, ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one, h12]
    linear_combination (Real.sqrt 3 : ℂ)⁻¹ * E * omega3_sq_add_omega3_add_one
  · simp only [vPlusVec, mul_zero, ZMod.val_zero, pow_zero, h21, h22, pow_one]
    linear_combination (Real.sqrt 3 : ℂ)⁻¹ * E * omega3_sq_add_omega3_add_one

theorem qutritP_mulVec_vPlusVec (D E : ℂ) :
    qutritP *ᵥ vPlusVec D E = vPlusVec D (omega3 * E) := by
  funext z
  rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp [qutritP, Matrix.mulVec_diagonal, vPlusVec, show (2 : ZMod 3) ^ 2 = 1 by decide,
      ZMod.val_one]

/-- **Lemma 1.1(1):** Every `U_β ∈ G_4` preserves the parity-even subspace `V_+`. -/
theorem cliffordG4_preserves_VPlus (β : Fin 4) {v : ZMod 3 → ℂ} (hv : IsVPlus v) :
    IsVPlus (cliffordG4 β *ᵥ v) := by
  rw [← vPlusVec_eq_self hv]
  match β with
  | 0 => simp [cliffordG4, vPlusVec_isVPlus]
  | 1 => rw [cliffordG4, qutritF3_mulVec_vPlusVec]; exact vPlusVec_isVPlus _ _
  | 2 =>
    rw [cliffordG4, ← Matrix.mulVec_mulVec, qutritF3_mulVec_vPlusVec, qutritP_mulVec_vPlusVec]
    exact vPlusVec_isVPlus _ _
  | 3 =>
    rw [cliffordG4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qutritF3_mulVec_vPlusVec,
      qutritP_mulVec_vPlusVec, qutritP_mulVec_vPlusVec]
    exact vPlusVec_isVPlus _ _

/-- Induced permutation of `G_4` on the 4 stabilizer atoms `D_1`. -/
def cliffordG4Perm : Fin 4 → D1Atom → D1Atom
  | 0, a => a
  | 1, .u0 => .uPhase 0
  | 1, .uPhase c =>
      if c = 0 then .u0 else if c = 1 then .uPhase 2 else .uPhase 1
  | 2, .u0 => .uPhase 1
  | 2, .uPhase c =>
      if c = 0 then .u0 else if c = 1 then .uPhase 0 else .uPhase 2
  | 3, .u0 => .uPhase 2
  | 3, .uPhase c =>
      if c = 0 then .u0 else if c = 1 then .uPhase 1 else .uPhase 0

/-- Exact nonzero scalar factor in `U_β (d1Vec a) = c • d1Vec (cliffordG4Perm β a)`. -/
noncomputable def cliffordG4Scale : Fin 4 → D1Atom → ℂ
  | 0, _ => 1
  | 1, .u0 => (Real.sqrt 3 : ℂ)⁻¹
  | 1, .uPhase c =>
      if c = 0 then (Real.sqrt 3 : ℂ)⁻¹ * 3
      else if c = 1 then (Real.sqrt 3 : ℂ)⁻¹ * (1 + 2 * omega3)
      else (Real.sqrt 3 : ℂ)⁻¹ * (1 + 2 * omega3 ^ 2)
  | 2, a => cliffordG4Scale 1 a
  | 3, a => cliffordG4Scale 1 a

private theorem inv_sqrt3_ne_zero : (Real.sqrt 3 : ℂ)⁻¹ ≠ 0 := by
  have h : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr h)

private theorem one_add_two_omega3_ne_zero : (1 : ℂ) + 2 * omega3 ≠ 0 := by
  intro h
  have h1 : 1 + 2 * omega3 = omega3 - omega3 ^ 2 := by
    linear_combination omega3_sq_add_omega3_add_one
  rw [h1] at h
  have h2 : omega3 * (1 - omega3) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact omega3_ne_zero h0
  · exact one_sub_omega3_ne_zero h0

private theorem one_add_two_omega3_sq_ne_zero : (1 : ℂ) + 2 * omega3 ^ 2 ≠ 0 := by
  intro h
  have h1 : 1 + 2 * omega3 ^ 2 = omega3 ^ 2 - omega3 := by
    linear_combination omega3_sq_add_omega3_add_one
  rw [h1] at h
  have h2 : omega3 * (omega3 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact omega3_ne_zero h0
  · exact omega3_ne_one (sub_eq_zero.mp h0)

theorem cliffordG4Scale_ne_zero (β : Fin 4) (a : D1Atom) : cliffordG4Scale β a ≠ 0 := by
  have h1 : ∀ x : D1Atom, cliffordG4Scale 1 x ≠ 0 := fun x => by
    cases x with
    | u0 => simp [cliffordG4Scale]
    | uPhase c =>
      rcases zmod3_cases c with rfl | rfl | rfl
      · simp [cliffordG4Scale]
      · simpa [cliffordG4Scale] using mul_ne_zero inv_sqrt3_ne_zero one_add_two_omega3_ne_zero
      · simpa [cliffordG4Scale, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide] using
          mul_ne_zero inv_sqrt3_ne_zero one_add_two_omega3_sq_ne_zero
  match β with
  | 0 => simp [cliffordG4Scale]
  | 1 => exact h1 a
  | 2 => simpa [cliffordG4Scale] using h1 a
  | 3 => simpa [cliffordG4Scale] using h1 a

/-- **Lemma 1.1(2):** Every `U_β ∈ G_4` permutes the 4 stabilizer rays `D_1` up to nonzero scalars. -/
theorem cliffordG4_mulVec_d1Vec (β : Fin 4) (a : D1Atom) :
    cliffordG4 β *ᵥ d1Vec a = cliffordG4Scale β a • d1Vec (cliffordG4Perm β a) := by
  have hF3 : ∀ a : D1Atom,
      qutritF3 *ᵥ d1Vec a = cliffordG4Scale 1 a • d1Vec (cliffordG4Perm 1 a) := by
    intro a
    cases a with
    | u0 =>
      rw [d1Vec_u0_eq, qutritF3_mulVec_vPlusVec]
      simp only [cliffordG4Scale, cliffordG4Perm, d1Vec_uPhase_eq]
      funext z; rcases zmod3_cases z with rfl | rfl | rfl <;> simp [vPlusVec]
    | uPhase c =>
      rcases zmod3_cases c with rfl | rfl | rfl
      · rw [d1Vec_uPhase_eq, qutritF3_mulVec_vPlusVec]
        simp only [cliffordG4Scale, cliffordG4Perm, ↓reduceIte, d1Vec_u0_eq]
        funext z; rcases zmod3_cases z with rfl | rfl | rfl <;> simp [vPlusVec]; ring
      · rw [d1Vec_uPhase_eq, qutritF3_mulVec_vPlusVec]
        simp only [cliffordG4Scale, cliffordG4Perm, show (1 : ZMod 3) ≠ 0 by decide, ↓reduceIte,
          d1Vec_uPhase_eq]
        have hv1 : (1 : ZMod 3).val = 1 := rfl
        have hv2 : (2 : ZMod 3).val = 2 := rfl
        funext z; rcases zmod3_cases z with rfl | rfl | rfl
        · simp [vPlusVec, hv1]
        · simp only [Pi.smul_apply, smul_eq_mul, vPlusVec, hv1, hv2, pow_one]
          linear_combination -(Real.sqrt 3 : ℂ)⁻¹ * (2 * omega3_pow_three + omega3_sq_add_omega3_add_one)
        · simp only [Pi.smul_apply, smul_eq_mul, vPlusVec, hv1, hv2, pow_one]
          linear_combination -(Real.sqrt 3 : ℂ)⁻¹ * (2 * omega3_pow_three + omega3_sq_add_omega3_add_one)
      · rw [d1Vec_uPhase_eq, qutritF3_mulVec_vPlusVec]
        simp only [cliffordG4Scale, cliffordG4Perm, show (2 : ZMod 3) ≠ 0 by decide,
          show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte, d1Vec_uPhase_eq]
        have hv1 : (1 : ZMod 3).val = 1 := rfl
        have hv2 : (2 : ZMod 3).val = 2 := rfl
        funext z; rcases zmod3_cases z with rfl | rfl | rfl
        · simp [vPlusVec, hv2]
        · simp only [Pi.smul_apply, smul_eq_mul, vPlusVec, hv1, hv2, pow_one]
          linear_combination -(Real.sqrt 3 : ℂ)⁻¹ * (2 * omega3_pow_three + omega3_sq_add_omega3_add_one)
        · simp only [Pi.smul_apply, smul_eq_mul, vPlusVec, hv1, hv2, pow_one]
          linear_combination -(Real.sqrt 3 : ℂ)⁻¹ * (2 * omega3_pow_three + omega3_sq_add_omega3_add_one)
  have hP : ∀ a : D1Atom, qutritP *ᵥ d1Vec a = d1Vec (match a with
      | .u0 => .u0 | .uPhase c => .uPhase (c + 1)) := by
    intro a
    cases a with
    | u0 =>
      rw [d1Vec_u0_eq, qutritP_mulVec_vPlusVec]
      funext z; rcases zmod3_cases z with rfl | rfl | rfl <;> simp [vPlusVec]
    | uPhase c =>
      rw [d1Vec_uPhase_eq, qutritP_mulVec_vPlusVec, d1Vec_uPhase_eq]
      have hpow : omega3 * omega3 ^ c.val = omega3 ^ (c + 1).val := by
        rw [omega3_pow_zmod_add, ZMod.val_one, pow_one, mul_comm]
      rw [hpow]
  match β with
  | 0 => simp [cliffordG4, cliffordG4Perm, cliffordG4Scale]
  | 1 => exact hF3 a
  | 2 =>
    rw [cliffordG4, ← Matrix.mulVec_mulVec, hF3, Matrix.mulVec_smul, hP]
    cases a with
    | u0 => simp [cliffordG4Perm, cliffordG4Scale]
    | uPhase c =>
      rcases zmod3_cases c with rfl | rfl | rfl <;>
        simp [cliffordG4Perm, cliffordG4Scale, show (2 : ZMod 3) ≠ 0 by decide,
          show (2 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
          show (1 : ZMod 3) + 1 = 2 by decide]
  | 3 =>
    rw [cliffordG4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hF3,
      Matrix.mulVec_smul, hP, Matrix.mulVec_smul, hP]
    cases a with
    | u0 => simp [cliffordG4Perm, cliffordG4Scale, show (1 : ZMod 3) + 1 = 2 by decide]
    | uPhase c =>
      rcases zmod3_cases c with rfl | rfl | rfl <;>
        simp [cliffordG4Perm, cliffordG4Scale, show (2 : ZMod 3) ≠ 0 by decide,
          show (2 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
          show (1 : ZMod 3) + 1 = 2 by decide]

/-- Tensor action of `U_β^{⊗ n}` on `(ℂ³)^{⊗ n}`: `(U_β^{⊗ n} v)(x) = ∑_y (∏_i U_β(x_i, y_i)) v(y)`. -/
noncomputable def cliffordG4Tensor {n : ℕ} (β : Fin 4) (v : Fin (3 ^ n) → ℂ) : Fin (3 ^ n) → ℂ :=
  fun idx => ∑ jdx : Fin (3 ^ n),
    (∏ i : Fin n, cliffordG4 β (digitsP 3 n idx i) (digitsP 3 n jdx i)) * v jdx

theorem cliffordG4Tensor_add {n : ℕ} (β : Fin 4) (v w : Fin (3 ^ n) → ℂ) :
    cliffordG4Tensor β (v + w) = cliffordG4Tensor β v + cliffordG4Tensor β w := by
  funext idx
  simp only [cliffordG4Tensor, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cliffordG4Tensor_smul {n : ℕ} (β : Fin 4) (c : ℂ) (v : Fin (3 ^ n) → ℂ) :
    cliffordG4Tensor β (c • v) = c • cliffordG4Tensor β v := by
  funext idx
  simp only [cliffordG4Tensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jdx _ => by ring

theorem cliffordG4Tensor_prod {n : ℕ} (β : Fin 4) (f : Fin n → ZMod 3 → ℂ) :
    cliffordG4Tensor β (fun idx => ∏ i, f i (digitsP 3 n idx i)) =
      fun idx => ∏ i, (cliffordG4 β *ᵥ f i) (digitsP 3 n idx i) := by
  funext idx
  simp only [cliffordG4Tensor, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (digitsP 3 n).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Applying `U_β^{⊗ n}` preserves `d4Rank` (for any `v` spanned by `D_n`). -/
theorem d4Rank_cliffordG4Tensor_le {n : ℕ} (β : Fin 4) {v : Fin (3 ^ n) → ℂ}
    (hne : (DecompCards (IsD4Prod (n := n)) v).Nonempty) :
    d4Rank (cliffordG4Tensor β v) ≤ d4Rank v := by
  classical
  let L : (Fin (3 ^ n) → ℂ) →ₗ[ℂ] (Fin (3 ^ n) → ℂ) :=
    { toFun := cliffordG4Tensor β
      map_add' := cliffordG4Tensor_add β
      map_smul' := fun c x => cliffordG4Tensor_smul β c x }
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem hne
  -- Map each `d4Vec d ∈ S` to `d4Vec (cliffordG4Perm β ∘ d)` (dropping nonzero global scalar).
  let mapAtom (σ : Fin (3 ^ n) → ℂ) : Fin (3 ^ n) → ℂ :=
    if h : IsD4Prod σ then d4Vec (fun i => cliffordG4Perm β (Classical.choose h i)) else σ
  refine le_trans (stabRank_le_of_decomp (S := S.image mapAtom) ?_ ?_) (by
    change (S.image mapAtom).card ≤ sInf _; rw [← hcard]; exact Finset.card_image_le)
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    have h := hstab σ hσ
    simp only [mapAtom, dif_pos h]
    exact ⟨_, rfl⟩
  · have hmem := Submodule.apply_mem_span_image_of_mem_span L hspan
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨σ, hσ, rfl⟩
    have h := hstab σ (Finset.mem_coe.mp hσ)
    let d := Classical.choose h
    have hd : σ = d4Vec d := Classical.choose_spec h
    have hL : L σ = (∏ i : Fin n, cliffordG4Scale β (d i)) • d4Vec (fun i => cliffordG4Perm β (d i)) := by
      change cliffordG4Tensor β σ = _
      rw [hd]
      unfold d4Vec
      rw [cliffordG4Tensor_prod]
      funext idx
      simp only [cliffordG4_mulVec_d1Vec, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    rw [hL]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ, Finset.mem_coe.mp hσ, ?_⟩)
    simp [mapAtom, dif_pos h, d]

/-- The 4 Clifford-equivalent Norrell rays `U_β |N_std⟩` (up to global `1/√2`). -/
noncomputable def norRay (β : Fin 4) : ZMod 3 → ℂ := cliffordG4 β *ᵥ norStd1

theorem norRay_0 : norRay 0 = vPlusVec 0 1 := by
  simp [norRay, cliffordG4, norStd1]

theorem norRay_1 : norRay 1 = vPlusVec ((Real.sqrt 3 : ℂ)⁻¹ * 2) ((Real.sqrt 3 : ℂ)⁻¹ * (-1)) := by
  rw [norRay, cliffordG4, norStd1, qutritF3_mulVec_vPlusVec]
  congr 1 <;> ring

theorem norRay_2 : norRay 2 = vPlusVec ((Real.sqrt 3 : ℂ)⁻¹ * 2) (omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * (-1))) := by
  rw [norRay, cliffordG4, ← Matrix.mulVec_mulVec, norStd1, qutritF3_mulVec_vPlusVec, qutritP_mulVec_vPlusVec]
  congr 1 <;> ring

theorem norRay_3 : norRay 3 = vPlusVec ((Real.sqrt 3 : ℂ)⁻¹ * 2) (omega3 * (omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * (-1)))) := by
  rw [norRay, cliffordG4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, norStd1,
    qutritF3_mulVec_vPlusVec, qutritP_mulVec_vPlusVec, qutritP_mulVec_vPlusVec]
  congr 1 <;> ring

theorem d4Rank_norRay_pow_le (β : Fin 4) (n : ℕ) :
    d4Rank (fun idx : Fin (3 ^ n) => ∏ i : Fin n, norRay β (digitsP 3 n idx i)) ≤
      d4Rank (norStdVec n) := by
  have heq : (fun idx : Fin (3 ^ n) => ∏ i : Fin n, norRay β (digitsP 3 n idx i)) =
      cliffordG4Tensor β (norStdVec n) :=
    (cliffordG4Tensor_prod β (fun _ => norStd1)).symm
  rw [heq]
  exact d4Rank_cliffordG4Tensor_le β (d4Decomp_of_mem_SymVPlus (norStdVec_mem_SymVPlus n))

/-! ### 3. Degree-4 tetrahedral quartics `A(D, E)`, `B(D, E)`, Wronskian `W(A, B)`, and `|H_3⟩` -/

/-- Homogeneous Stabilizer quartic `A(D, E) = E (D³ - E³)`. -/
def polyA (D E : ℂ) : ℂ := E * (D ^ 3 - E ^ 3)

/-- Homogeneous Norrell quartic `B(D, E) = D (D³ + 8 E³)`. -/
def polyB (D E : ℂ) : ℂ := D * (D ^ 3 + 8 * E ^ 3)

theorem polyA_eq_zero_iff (D E : ℂ) :
    polyA D E = 0 ↔ E = 0 ∨ D = E ∨ D = omega3 * E ∨ D = omega3 ^ 2 * E := by
  have hfact : polyA D E = E * (D - E) * (D - omega3 * E) * (D - omega3 ^ 2 * E) := by
    unfold polyA
    linear_combination E * D ^ 2 * E * omega3_sq_add_omega3_add_one
      - E * D * E ^ 2 * omega3_sq_add_omega3_add_one
      - E * D * E ^ 2 * omega3_pow_three + E ^ 4 * omega3_pow_three
  rw [hfact]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

theorem polyB_eq_zero_iff (D E : ℂ) :
    polyB D E = 0 ↔ D = 0 ∨ D = -2 * E ∨ D = -2 * omega3 * E ∨ D = -2 * omega3 ^ 2 * E := by
  have hfact : polyB D E = D * (D + 2 * E) * (D + 2 * omega3 * E) * (D + 2 * omega3 ^ 2 * E) := by
    unfold polyB
    linear_combination -2 * D ^ 3 * E * omega3_sq_add_omega3_add_one
      - 4 * D ^ 2 * E ^ 2 * omega3_sq_add_omega3_add_one
      - 4 * D ^ 2 * E ^ 2 * omega3_pow_three - 8 * D * E ^ 3 * omega3_pow_three
  rw [hfact]
  simp only [mul_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (by linear_combination h)))
    · exact Or.inl (Or.inr (by linear_combination h))
    · exact Or.inr (by linear_combination h)

/-- `V(A) ∩ V(B) = ∅` in `ℙ(V_+)`: the only common zero of `A` and `B` is `(0, 0)`. -/
theorem polyA_polyB_no_common_zero {D E : ℂ} (hA : polyA D E = 0) (hB : polyB D E = 0) :
    D = 0 ∧ E = 0 := by
  unfold polyA at hA
  unfold polyB at hB
  rcases mul_eq_zero.mp hA with rfl | hDE
  · simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at hB
    exact ⟨eq_zero_of_pow_eq_zero (by linear_combination hB : D ^ 4 = 0), rfl⟩
  · have hD3 : D ^ 3 = E ^ 3 := sub_eq_zero.mp hDE
    have hB' : 9 * D * E ^ 3 = 0 := by linear_combination hB - D * hD3
    rcases mul_eq_zero.mp hB' with h9D | hE3
    · have hD0 : D = 0 := (mul_eq_zero.mp h9D).resolve_left (by norm_num)
      subst hD0
      exact ⟨rfl, eq_zero_of_pow_eq_zero (by linear_combination -hD3 : E ^ 3 = 0)⟩
    · have hE0 : E = 0 := eq_zero_of_pow_eq_zero hE3
      subst hE0
      exact ⟨eq_zero_of_pow_eq_zero (by linear_combination hD3 : D ^ 3 = 0), rfl⟩

/-- **Lemma 1.1(3):** All 4 Clifford images `U_β |N_std⟩` are exact zeros of `B(D, E)`. -/
theorem polyB_norRay_eq_zero (β : Fin 4) : polyB (norRay β 0) (norRay β 1) = 0 := by
  match β with
  | 0 => simp [norRay_0, vPlusVec, polyB]
  | 1 => simp only [norRay_1, vPlusVec, polyB]; ring
  | 2 =>
    simp only [norRay_2, vPlusVec, polyB]
    linear_combination -16 * (Real.sqrt 3 : ℂ)⁻¹ ^ 4 * omega3_pow_three
  | 3 =>
    simp only [norRay_3, vPlusVec, polyB]
    linear_combination -16 * (Real.sqrt 3 : ℂ)⁻¹ ^ 4 * (omega3 ^ 3 + 1) * omega3_pow_three

/-- **Lemma 1.2 (Exact Wronskian of `(A, B)`):**
    `W(A, B) = (∂_D A)(∂_E B) - (∂_E A)(∂_D B) = -4 (D⁶ - 20 D³ E³ - 8 E⁶)`
    `= -4 (D³ - (1 + √3)³ E³) (D³ - (1 - √3)³ E³)`. -/
theorem wronskian_AB (D E : ℂ) :
    (3 * D ^ 2 * E) * (24 * D * E ^ 2) - (D ^ 3 - 4 * E ^ 3) * (4 * D ^ 3 + 8 * E ^ 3) =
      -4 * (D ^ 6 - 20 * D ^ 3 * E ^ 3 - 8 * E ^ 6) ∧
    -4 * (D ^ 6 - 20 * D ^ 3 * E ^ 3 - 8 * E ^ 6) =
      -4 * (D ^ 3 - (1 + (Real.sqrt 3 : ℂ)) ^ 3 * E ^ 3) *
           (D ^ 3 - (1 - (Real.sqrt 3 : ℂ)) ^ 3 * E ^ 3) := by
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · ring
  · have hsum : (1 + (Real.sqrt 3 : ℂ)) ^ 3 + (1 - (Real.sqrt 3 : ℂ)) ^ 3 = 20 := by
      linear_combination 6 * hsq
    have hprod : (1 + (Real.sqrt 3 : ℂ)) ^ 3 * (1 - (Real.sqrt 3 : ℂ)) ^ 3 = -8 := by
      have h1 : (1 + (Real.sqrt 3 : ℂ)) * (1 - (Real.sqrt 3 : ℂ)) = -2 := by
        linear_combination -hsq
      calc (1 + (Real.sqrt 3 : ℂ)) ^ 3 * (1 - (Real.sqrt 3 : ℂ)) ^ 3
          = ((1 + (Real.sqrt 3 : ℂ)) * (1 - (Real.sqrt 3 : ℂ))) ^ 3 := by ring
        _ = (-2) ^ 3 := by rw [h1]
        _ = -8 := by norm_num
    linear_combination -4 * D ^ 3 * E ^ 3 * hsum + 4 * E ^ 6 * hprod

/-- **Corollary 1.3 (`|H_3⟩` at `J = 1/4`):**
    `4 A(D, E) - B(D, E) = -(D² - 2 D E - 2 E²)²`, so `|H_3⟩ = (1 + √3, 1, 1)ᵀ` satisfies
    `4 A = B` (exact double root at `J = 1/4`). -/
theorem four_polyA_sub_polyB (D E : ℂ) :
    4 * polyA D E - polyB D E = -(D ^ 2 - 2 * D * E - 2 * E ^ 2) ^ 2 := by
  unfold polyA polyB; ring

theorem h3_at_J_quarter :
    4 * polyA (h3Vec1 0) (h3Vec1 1) = polyB (h3Vec1 0) (h3Vec1 1) := by
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsub := four_polyA_sub_polyB (h3Vec1 0) (h3Vec1 1)
  have hroot : (h3Vec1 0) ^ 2 - 2 * (h3Vec1 0) * (h3Vec1 1) - 2 * (h3Vec1 1) ^ 2 = 0 := by
    simp only [h3Vec1, vPlusVec]
    linear_combination hsq
  rw [hroot] at hsub
  linear_combination hsub

/-! ### 4. The `SL_2(ℤ)` affine chart `r(x)` and exact simple roots of `p_A(x)`, `p_B(x)` -/

/-- The `SL_2(ℤ)` affine chart `r(x) = (1 - x, 1 - 2x, 1 - 2x)ᵀ ∈ V_+`. -/
def chartR (x : ℂ) : ZMod 3 → ℂ := vPlusVec (1 - x) (1 - 2 * x)

/-- Exact chart inverse whenever `2 D - E ≠ 0`. -/
theorem vPlusVec_eq_smul_chartR {D E : ℂ} (h : 2 * D - E ≠ 0) :
    vPlusVec D E = (2 * D - E) • chartR ((D - E) / (2 * D - E)) := by
  funext z
  rcases zmod3_cases z with rfl | rfl | rfl
  · simp only [Pi.smul_apply, smul_eq_mul, chartR, vPlusVec]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ h]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, chartR, vPlusVec]
    rw [mul_sub, mul_one, mul_left_comm, mul_div_cancel₀ _ h]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, chartR, vPlusVec]
    rw [mul_sub, mul_one, mul_left_comm, mul_div_cancel₀ _ h]; ring

/-- Finite interior real coordinate of `|H_3⟩` on the affine chart: `x_{H_3} = √3 / (1 + 2√3)`. -/
noncomputable def xH3 : ℂ := (Real.sqrt 3 : ℂ) / (1 + 2 * (Real.sqrt 3 : ℂ))

theorem chartR_xH3 : (1 + 2 * (Real.sqrt 3 : ℂ)) • chartR xH3 = h3Vec1 := by
  have hne : (1 : ℂ) + 2 * (Real.sqrt 3 : ℂ) ≠ 0 := by
    have hr : (0 : ℝ) < 1 + 2 * Real.sqrt 3 := by positivity
    exact_mod_cast hr.ne'
  funext z
  rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp only [Pi.smul_apply, smul_eq_mul, chartR, xH3, h3Vec1, vPlusVec] <;>
    field_simp [hne] <;> ring

/-- Univariate Stabilizer quartic `p_A(x) = A(1 - x, 1 - 2x) = -14 x⁴ + 25 x³ - 15 x² + 3 x`. -/
noncomputable def pAPoly : Polynomial ℂ :=
  C (-14) * X ^ 4 + C 25 * X ^ 3 + C (-15) * X ^ 2 + C 3 * X

/-- Univariate Norrell quartic `p_B(x) = B(1 - x, 1 - 2x) = 65 x⁴ - 164 x³ + 150 x² - 60 x + 9`. -/
noncomputable def pBPoly : Polynomial ℂ :=
  C 65 * X ^ 4 + C (-164) * X ^ 3 + C 150 * X ^ 2 + C (-60) * X + C 9

theorem pAPoly_eval (x : ℂ) : pAPoly.eval x = polyA (1 - x) (1 - 2 * x) := by
  simp only [pAPoly, polyA, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem pBPoly_eval (x : ℂ) : pBPoly.eval x = polyB (1 - x) (1 - 2 * x) := by
  simp only [pBPoly, polyB, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem pAPoly_natDegree : pAPoly.natDegree = 4 := by
  unfold pAPoly
  compute_degree!

theorem pBPoly_natDegree : pBPoly.natDegree = 4 := by
  unfold pBPoly
  compute_degree!

theorem pAPoly_leadingCoeff : pAPoly.leadingCoeff = -14 := by
  rw [Polynomial.leadingCoeff, pAPoly_natDegree]
  simp [pAPoly, Polynomial.coeff_X_pow]

theorem pBPoly_leadingCoeff : pBPoly.leadingCoeff = 65 := by
  rw [Polynomial.leadingCoeff, pBPoly_natDegree]
  simp [pBPoly, Polynomial.coeff_X_pow]

/-- The 4 explicit simple roots of `p_A(x)`: `1/2, 0, (1 - ω)/(2 - ω), (1 - ω²)/(2 - ω²)`. -/
noncomputable def rootA : Fin 4 → ℂ
  | 0 => 1 / 2
  | 1 => 0
  | 2 => (1 - omega3) / (2 - omega3)
  | 3 => (1 - omega3 ^ 2) / (2 - omega3 ^ 2)

/-- The 4 explicit simple roots of `p_B(x)`: `1, 3/5, (1 + 2ω²)/(1 + 4ω²), (1 + 2ω)/(1 + 4ω)`. -/
noncomputable def rootB : Fin 4 → ℂ
  | 0 => 1
  | 1 => 3 / 5
  | 2 => (1 + 2 * omega3 ^ 2) / (1 + 4 * omega3 ^ 2)
  | 3 => (1 + 2 * omega3) / (1 + 4 * omega3)

private theorem two_sub_omega3_ne_zero : (2 : ℂ) - omega3 ≠ 0 := by
  intro h
  have h1 : omega3 = 2 := by linear_combination -h
  have h3 : (2 : ℂ) ^ 3 = 1 := h1 ▸ omega3_pow_three
  norm_num at h3

private theorem two_sub_omega3_sq_ne_zero : (2 : ℂ) - omega3 ^ 2 ≠ 0 := by
  intro h
  have h1 : omega3 ^ 2 = 2 := by linear_combination -h
  have h3 : (2 : ℂ) ^ 3 = 1 := by
    calc (2 : ℂ) ^ 3 = (omega3 ^ 2) ^ 3 := by rw [h1]
      _ = (omega3 ^ 3) ^ 2 := by ring
      _ = 1 := by rw [omega3_pow_three]; ring
  norm_num at h3

private theorem one_add_four_omega3_ne_zero : (1 : ℂ) + 4 * omega3 ≠ 0 := by
  intro h
  have h1 : 4 * omega3 = -1 := by linear_combination h
  have h3 : (-1 : ℂ) ^ 3 = 64 := by
    calc (-1 : ℂ) ^ 3 = (4 * omega3) ^ 3 := by rw [h1]
      _ = 64 * omega3 ^ 3 := by ring
      _ = 64 := by rw [omega3_pow_three]; ring
  norm_num at h3

private theorem one_add_four_omega3_sq_ne_zero : (1 : ℂ) + 4 * omega3 ^ 2 ≠ 0 := by
  intro h
  have h1 : 4 * omega3 ^ 2 = -1 := by linear_combination h
  have h3 : (-1 : ℂ) ^ 3 = 64 := by
    calc (-1 : ℂ) ^ 3 = (4 * omega3 ^ 2) ^ 3 := by rw [h1]
      _ = 64 * (omega3 ^ 3) ^ 2 := by ring
      _ = 64 := by rw [omega3_pow_three]; ring
  norm_num at h3

theorem pAPoly_eq_prod :
    pAPoly = C (-14) * ∏ i : Fin 4, (X - C (rootA i)) := by
  rw [Fin.prod_univ_four]
  have h2w := two_sub_omega3_ne_zero
  have h2w2 := two_sub_omega3_sq_ne_zero
  have hsum23 : rootA 2 + rootA 3 = 9 / 7 := by
    simp only [rootA]
    rw [div_add_div _ _ h2w h2w2, div_eq_div_iff (mul_ne_zero h2w h2w2) (by norm_num)]
    linear_combination -3 * omega3_sq_add_omega3_add_one + 5 * omega3_pow_three
  have hprod23 : rootA 2 * rootA 3 = 3 / 7 := by
    simp only [rootA]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h2w h2w2) (by norm_num)]
    linear_combination -omega3_sq_add_omega3_add_one + 4 * omega3_pow_three
  have hq : (X - C (rootA 2)) * (X - C (rootA 3)) =
      X ^ 2 - C (9 / 7 : ℂ) * X + C (3 / 7 : ℂ) := by
    rw [← hsum23, ← hprod23]
    simp only [map_add, map_mul]
    ring
  rw [mul_assoc, mul_assoc, hq]
  simp only [rootA, pAPoly]
  have hexp :
      C (-14 : ℂ) * ((X - C (1 / 2)) * ((X - C 0) * (X ^ 2 - C (9 / 7) * X + C (3 / 7)))) =
      C (-14) * X ^ 4 +
      C ((-14 : ℂ) * (-(9 / 7) - 1 / 2)) * X ^ 3 +
      C ((-14 : ℂ) * (3 / 7 + (1 / 2) * (9 / 7))) * X ^ 2 +
      C ((-14 : ℂ) * (-(1 / 2) * (3 / 7))) * X := by
    simp only [map_add, map_sub, map_mul, map_neg, map_zero]
    ring
  rw [hexp]
  norm_num

theorem pBPoly_eq_prod :
    pBPoly = C 65 * ∏ i : Fin 4, (X - C (rootB i)) := by
  rw [Fin.prod_univ_four]
  have h1 := one_add_four_omega3_ne_zero
  have h2 := one_add_four_omega3_sq_ne_zero
  have hsum23 : rootB 2 + rootB 3 = 12 / 13 := by
    simp only [rootB]
    rw [div_add_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) (by norm_num)]
    linear_combination 30 * omega3_sq_add_omega3_add_one + 16 * omega3_pow_three
  have hprod23 : rootB 2 * rootB 3 = 3 / 13 := by
    simp only [rootB]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h2 h1) (by norm_num)]
    linear_combination 14 * omega3_sq_add_omega3_add_one + 4 * omega3_pow_three
  have hq : (X - C (rootB 2)) * (X - C (rootB 3)) =
      X ^ 2 - C (12 / 13 : ℂ) * X + C (3 / 13 : ℂ) := by
    rw [← hsum23, ← hprod23]
    simp only [map_add, map_mul]
    ring
  rw [mul_assoc, mul_assoc, hq]
  simp only [rootB, pBPoly]
  have hexp :
      C (65 : ℂ) * ((X - C 1) * ((X - C (3 / 5)) * (X ^ 2 - C (12 / 13) * X + C (3 / 13)))) =
      C 65 * X ^ 4 +
      C ((65 : ℂ) * (-1 - 3 / 5 - 12 / 13)) * X ^ 3 +
      C ((65 : ℂ) * (3 / 5 + 12 / 13 + (3 / 5) * (12 / 13) + 3 / 13)) * X ^ 2 +
      C ((65 : ℂ) * (-(3 / 5) * (12 / 13) - 3 / 13 - (3 / 5) * (3 / 13))) * X +
      C ((65 : ℂ) * ((3 / 5) * (3 / 13))) := by
    simp only [map_add, map_sub, map_mul, map_neg, map_one]
    ring
  rw [hexp]
  norm_num

theorem pAPoly_eval_rootA (i : Fin 4) : pAPoly.eval (rootA i) = 0 := by
  rw [pAPoly_eq_prod, eval_mul, eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

theorem pBPoly_eval_rootB (i : Fin 4) : pBPoly.eval (rootB i) = 0 := by
  rw [pBPoly_eq_prod, eval_mul, eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

/-- The 4 roots `rootA` of `p_A` are pairwise distinct. -/
theorem rootA_injective : Function.Injective rootA := by
  have h2w := two_sub_omega3_ne_zero
  have h2w2 := two_sub_omega3_sq_ne_zero
  have h1w := one_sub_omega3_ne_zero
  have h1w2 := one_sub_omega3_sq_ne_zero
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals dsimp only at hij; simp only [rootA] at hij
  · norm_num at hij
  · exfalso
    have h' := (div_eq_div_iff (by norm_num) h2w).mp hij
    exact omega3_ne_zero (by linear_combination h')
  · exfalso
    have h' := (div_eq_div_iff (by norm_num) h2w2).mp hij
    exact omega3_ne_zero (eq_zero_of_pow_eq_zero (by linear_combination h' : omega3 ^ 2 = 0))
  · norm_num at hij
  · exfalso; exact h1w ((div_eq_zero_iff.mp hij.symm).resolve_right h2w)
  · exfalso; exact h1w2 ((div_eq_zero_iff.mp hij.symm).resolve_right h2w2)
  · exfalso
    have h' := (div_eq_div_iff h2w (by norm_num)).mp hij
    exact omega3_ne_zero (by linear_combination -h')
  · exfalso; exact h1w ((div_eq_zero_iff.mp hij).resolve_right h2w)
  · exfalso
    have h' := (div_eq_div_iff h2w h2w2).mp hij
    have hdiff : omega3 * (omega3 - 1) = 0 := by linear_combination h'
    exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left omega3_ne_zero))
  · exfalso
    have h' := (div_eq_div_iff h2w2 (by norm_num)).mp hij
    exact omega3_ne_zero (eq_zero_of_pow_eq_zero (by linear_combination -h' : omega3 ^ 2 = 0))
  · exfalso; exact h1w2 ((div_eq_zero_iff.mp hij).resolve_right h2w2)
  · exfalso
    have h' := (div_eq_div_iff h2w2 h2w).mp hij
    have hdiff : omega3 * (omega3 - 1) = 0 := by linear_combination -h'
    exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left omega3_ne_zero))

/-- The 4 roots `rootB` of `p_B` are pairwise distinct. -/
theorem rootB_injective : Function.Injective rootB := by
  have h1 := one_add_four_omega3_ne_zero
  have h2 := one_add_four_omega3_sq_ne_zero
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals dsimp only at hij; simp only [rootB] at hij
  · norm_num at hij
  · exfalso
    have h' := (eq_div_iff h2).mp hij
    exact omega3_ne_zero (eq_zero_of_pow_eq_zero (by linear_combination (1 / 2 : ℂ) * h' : omega3 ^ 2 = 0))
  · exfalso
    have h' := (eq_div_iff h1).mp hij
    exact omega3_ne_zero (by linear_combination (1 / 2 : ℂ) * h')
  · norm_num at hij
  · exfalso
    have h' := (div_eq_div_iff (by norm_num) h2).mp hij
    have hsq : omega3 ^ 2 = 1 := by linear_combination (1 / 2 : ℂ) * h'
    exact one_sub_omega3_sq_ne_zero (by linear_combination -hsq)
  · exfalso
    have h' := (div_eq_div_iff (by norm_num) h1).mp hij
    exact omega3_ne_one (by linear_combination (1 / 2 : ℂ) * h')
  · exfalso
    have h' := (div_eq_iff h2).mp hij
    exact omega3_ne_zero (eq_zero_of_pow_eq_zero (by linear_combination -(1 / 2 : ℂ) * h' : omega3 ^ 2 = 0))
  · exfalso
    have h' := (div_eq_div_iff h2 (by norm_num)).mp hij
    have hsq : omega3 ^ 2 = 1 := by linear_combination -(1 / 2 : ℂ) * h'
    exact one_sub_omega3_sq_ne_zero (by linear_combination -hsq)
  · exfalso
    have h' := (div_eq_div_iff h2 h1).mp hij
    have hdiff : omega3 * (omega3 - 1) = 0 := by linear_combination -(1 / 2 : ℂ) * h'
    exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left omega3_ne_zero))
  · exfalso
    have h' := (div_eq_iff h1).mp hij
    exact omega3_ne_zero (by linear_combination -(1 / 2 : ℂ) * h')
  · exfalso
    have h' := (div_eq_div_iff h1 (by norm_num)).mp hij
    exact omega3_ne_one (by linear_combination -(1 / 2 : ℂ) * h')
  · exfalso
    have h' := (div_eq_div_iff h1 h2).mp hij
    have hdiff : omega3 * (omega3 - 1) = 0 := by linear_combination (1 / 2 : ℂ) * h'
    exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left omega3_ne_zero))

theorem pBPoly_eval_rootA_ne_zero (i : Fin 4) : pBPoly.eval (rootA i) ≠ 0 := by
  intro hB
  have hA := pAPoly_eval_rootA i
  rw [pAPoly_eval] at hA
  rw [pBPoly_eval] at hB
  obtain ⟨hD, hE⟩ := polyA_polyB_no_common_zero hA hB
  have : (1 : ℂ) = 0 := by linear_combination 2 * hD - hE
  norm_num at this

theorem pAPoly_eval_rootB_ne_zero (i : Fin 4) : pAPoly.eval (rootB i) ≠ 0 := by
  intro hA
  have hB := pBPoly_eval_rootB i
  rw [pAPoly_eval] at hA
  rw [pBPoly_eval] at hB
  obtain ⟨hD, hE⟩ := polyA_polyB_no_common_zero hA hB
  have : (1 : ℂ) = 0 := by linear_combination 2 * hD - hE
  norm_num at this

private theorem deriv_prod_eval_root4 (c : ℂ) (r : Fin 4 → ℂ) (i : Fin 4) :
    (C c * ∏ j : Fin 4, (X - C (r j))).derivative.eval (r i) =
      c * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  rw [Fin.prod_univ_four]
  match i with
  | 0 =>
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]
    simp [derivative_mul, derivative_sub]; left; ring
  | 1 =>
    rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide]
    simp [derivative_mul, derivative_sub]; left; ring
  | 2 =>
    rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide]
    simp [derivative_mul, derivative_sub]; left; ring
  | 3 =>
    rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]
    simp [derivative_mul, derivative_sub]; left; ring

theorem pAPoly_deriv_rootA_ne_zero (i : Fin 4) : pAPoly.derivative.eval (rootA i) ≠ 0 := by
  rw [pAPoly_eq_prod, deriv_prod_eval_root4]
  refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (rootA_injective heq).symm

theorem pBPoly_deriv_rootB_ne_zero (i : Fin 4) : pBPoly.derivative.eval (rootB i) ≠ 0 := by
  rw [pBPoly_eq_prod, deriv_prod_eval_root4]
  refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (rootB_injective heq).symm

/-- Mapping from `rootA` index to its `D_1` stabilizer atom. -/
def rootAAtom : Fin 4 → D1Atom
  | 0 => .u0
  | 1 => .uPhase 0
  | 2 => .uPhase 1
  | 3 => .uPhase 2

/-- Nonzero scalar factor relating `chartR (rootA i)` to `d1Vec (rootAAtom i)`. -/
noncomputable def rootAScale : Fin 4 → ℂ
  | 0 => 1 / 2
  | 1 => 1
  | 2 => 1 / (2 - omega3)
  | 3 => 1 / (2 - omega3 ^ 2)

theorem chartR_rootA (i : Fin 4) : chartR (rootA i) = rootAScale i • d1Vec (rootAAtom i) := by
  have h2w := two_sub_omega3_ne_zero
  have h2w2 := two_sub_omega3_sq_ne_zero
  fin_cases i <;> dsimp only
  · change chartR (rootA 0) = rootAScale 0 • d1Vec .u0
    rw [d1Vec_u0_eq]; funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp [chartR, rootA, rootAScale, vPlusVec]; ring
  · change chartR (rootA 1) = rootAScale 1 • d1Vec (.uPhase 0)
    rw [d1Vec_uPhase_eq]; funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp [chartR, rootA, rootAScale, vPlusVec]
  · change chartR (rootA 2) = rootAScale 2 • d1Vec (.uPhase 1)
    rw [d1Vec_uPhase_eq]; funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp only [chartR, rootA, rootAScale, Pi.smul_apply, smul_eq_mul, vPlusVec,
        ZMod.val_one, pow_one] <;> field_simp [h2w] <;> ring
  · change chartR (rootA 3) = rootAScale 3 • d1Vec (.uPhase 2)
    rw [d1Vec_uPhase_eq]; funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp only [chartR, rootA, rootAScale, Pi.smul_apply, smul_eq_mul, vPlusVec,
        show (2 : ZMod 3).val = 2 from rfl] <;> field_simp [h2w2] <;> ring

/-- Nonzero scalar factor relating `chartR (rootB β)` to `norRay β = U_β |N_std⟩`. -/
noncomputable def rootBScale : Fin 4 → ℂ
  | 0 => -1
  | 1 => (Real.sqrt 3 : ℂ) / 5
  | 2 => (Real.sqrt 3 : ℂ) * omega3 ^ 2 / (1 + 4 * omega3 ^ 2)
  | 3 => (Real.sqrt 3 : ℂ) * omega3 / (1 + 4 * omega3)

theorem chartR_rootB (β : Fin 4) : chartR (rootB β) = rootBScale β • norRay β := by
  have h1 := one_add_four_omega3_ne_zero
  have h2 := one_add_four_omega3_sq_ne_zero
  have hsq : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  match β with
  | 0 =>
    rw [norRay_0]; funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp [chartR, rootB, rootBScale, vPlusVec] <;> norm_num
  | 1 =>
    rw [norRay_1]; funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec] <;>
      field_simp [hsq] <;> ring
  | 2 =>
    rw [norRay_2]; funext z; rcases zmod3_cases z with rfl | rfl | rfl
    · simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec]
      apply mul_right_cancel₀ h2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ h2, mul_right_comm _ _ (1 + 4 * omega3 ^ 2),
        div_mul_cancel₀ _ h2]
      have hcancel : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsq
      linear_combination -2 * omega3 ^ 2 * hcancel
    · simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec]
      apply mul_right_cancel₀ h2
      have hLHS : (1 - 2 * ((1 + 2 * omega3 ^ 2) / (1 + 4 * omega3 ^ 2))) * (1 + 4 * omega3 ^ 2) =
          -1 := by
        rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h2]; ring
      have hRHS : (Real.sqrt 3 : ℂ) * omega3 ^ 2 / (1 + 4 * omega3 ^ 2) *
          (omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * -1)) * (1 + 4 * omega3 ^ 2) = -omega3 ^ 3 := by
        rw [mul_right_comm _ (omega3 * _), div_mul_cancel₀ _ h2]
        have hcancel : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsq
        linear_combination -omega3 ^ 3 * hcancel
      rw [hLHS, hRHS, omega3_pow_three]
    · simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec]
      apply mul_right_cancel₀ h2
      have hLHS : (1 - 2 * ((1 + 2 * omega3 ^ 2) / (1 + 4 * omega3 ^ 2))) * (1 + 4 * omega3 ^ 2) =
          -1 := by
        rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h2]; ring
      have hRHS : (Real.sqrt 3 : ℂ) * omega3 ^ 2 / (1 + 4 * omega3 ^ 2) *
          (omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * -1)) * (1 + 4 * omega3 ^ 2) = -omega3 ^ 3 := by
        rw [mul_right_comm _ (omega3 * _), div_mul_cancel₀ _ h2]
        have hcancel : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsq
        linear_combination -omega3 ^ 3 * hcancel
      rw [hLHS, hRHS, omega3_pow_three]
  | 3 =>
    rw [norRay_3]; funext z; rcases zmod3_cases z with rfl | rfl | rfl
    · simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec]
      apply mul_right_cancel₀ h1
      rw [sub_mul, one_mul, div_mul_cancel₀ _ h1, mul_right_comm _ _ (1 + 4 * omega3),
        div_mul_cancel₀ _ h1]
      have hcancel : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsq
      linear_combination -2 * omega3 * hcancel
    · simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec]
      apply mul_right_cancel₀ h1
      have hLHS : (1 - 2 * ((1 + 2 * omega3) / (1 + 4 * omega3))) * (1 + 4 * omega3) = -1 := by
        rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
      have hRHS : (Real.sqrt 3 : ℂ) * omega3 / (1 + 4 * omega3) *
          (omega3 * (omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * -1))) * (1 + 4 * omega3) = -omega3 ^ 3 := by
        rw [mul_right_comm _ (omega3 * _), div_mul_cancel₀ _ h1]
        have hcancel : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsq
        linear_combination -omega3 ^ 3 * hcancel
      rw [hLHS, hRHS, omega3_pow_three]
    · simp only [chartR, rootB, rootBScale, Pi.smul_apply, smul_eq_mul, vPlusVec]
      apply mul_right_cancel₀ h1
      have hLHS : (1 - 2 * ((1 + 2 * omega3) / (1 + 4 * omega3))) * (1 + 4 * omega3) = -1 := by
        rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
      have hRHS : (Real.sqrt 3 : ℂ) * omega3 / (1 + 4 * omega3) *
          (omega3 * (omega3 * ((Real.sqrt 3 : ℂ)⁻¹ * -1))) * (1 + 4 * omega3) = -omega3 ^ 3 := by
        rw [mul_right_comm _ (omega3 * _), div_mul_cancel₀ _ h1]
        have hcancel : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsq
        linear_combination -omega3 ^ 3 * hcancel
      rw [hLHS, hRHS, omega3_pow_three]

/-! ### 5. Regular chart points `x_* ∈ ℂ \ Σ` -/

/-- The univariate polynomial `F_{x_*}(X) = B_* p_A(X) - A_* p_B(X)` for a target `x_*`. -/
noncomputable def fibrePoly (xStar : ℂ) : Polynomial ℂ :=
  C (pBPoly.eval xStar) * pAPoly - C (pAPoly.eval xStar) * pBPoly

/-- Regular chart point predicate:
    1. `A_* = p_A(x_*) ≠ 0`, `B_* = p_B(x_*) ≠ 0`
    2. Leading coefficient `-14 B_* - 65 A_* ≠ 0` (so `deg F_{x_*} = 4`)
    3. `F_{x_*}` is separable (`IsCoprime F_{x_*} F_{x_*}'`), hence splits into 4 distinct
       simple roots in `ℂ`. -/
def IsRegularChartPt (xStar : ℂ) : Prop :=
  pAPoly.eval xStar ≠ 0 ∧
  pBPoly.eval xStar ≠ 0 ∧
  (-14 : ℂ) * pBPoly.eval xStar - 65 * pAPoly.eval xStar ≠ 0 ∧
  (∀ x : ℂ, (fibrePoly xStar).eval x = 0 → (fibrePoly xStar).derivative.eval x ≠ 0)

/-- The leading coefficient of `fibrePoly xStar` is `-14 B_* - 65 A_*`. -/
theorem fibrePoly_coeff_four (xStar : ℂ) :
    (fibrePoly xStar).coeff 4 = (-14 : ℂ) * pBPoly.eval xStar - 65 * pAPoly.eval xStar := by
  have hA4 : pAPoly.coeff 4 = -14 := by
    rw [← pAPoly_natDegree, ← Polynomial.leadingCoeff, pAPoly_leadingCoeff]
  have hB4 : pBPoly.coeff 4 = 65 := by
    rw [← pBPoly_natDegree, ← Polynomial.leadingCoeff, pBPoly_leadingCoeff]
  simp only [fibrePoly, coeff_sub, coeff_C_mul, hA4, hB4]
  ring

theorem fibrePoly_natDegree {xStar : ℂ}
    (hlead : (-14 : ℂ) * pBPoly.eval xStar - 65 * pAPoly.eval xStar ≠ 0) :
    (fibrePoly xStar).natDegree = 4 := by
  have hle : (fibrePoly xStar).natDegree ≤ 4 := by
    unfold fibrePoly
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [pAPoly_natDegree])
    · exact le_trans (natDegree_C_mul_le _ _) (by rw [pBPoly_natDegree])
  have hge : 4 ≤ (fibrePoly xStar).natDegree :=
    le_natDegree_of_ne_zero (by rwa [fibrePoly_coeff_four])
  omega

/-- Wronskian identity in chart coordinates: if `F_{x_*}(x) = 0` and `F_{x_*}'(x) = 0`
    for `B_* ≠ 0`, then `p_A(x) p_B'(x) - p_A'(x) p_B(x) = 0`, which holds at only finitely
    many `x ∈ ℂ` (in fact at the 6 ramification points). -/
noncomputable def chartWronskianPoly : Polynomial ℂ :=
  pAPoly * pBPoly.derivative - pAPoly.derivative * pBPoly

theorem chartWronskianPoly_ne_zero : chartWronskianPoly ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
  simp only [chartWronskianPoly, pAPoly, pBPoly, eval_sub, eval_mul, eval_add, eval_pow,
    eval_X, eval_C, derivative_add, derivative_mul, derivative_C, derivative_pow,
    derivative_X, eval_zero] at hev
  norm_num at hev

/-- The set of non-regular points `Σ ⊂ ℂ` is finite! Hence for every `N : ℕ`, there exist
    `N + 1` distinct regular points `x : Fin (N + 1) → ℂ` (used by Lemma 4.1). -/
theorem nonRegular_finite : {x : ℂ | ¬ IsRegularChartPt x}.Finite := by
  -- Every non-regular point is a root of `pA`, `pB`, `-14 pB - 65 pA`, or shares a `J`-fibre
  -- with one of the finitely many roots of `chartWronskianPoly`.
  let qLead : Polynomial ℂ := C (-14 : ℂ) * pBPoly - C 65 * pAPoly
  have hqLead_ne : qLead ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [qLead, pAPoly, pBPoly] at hev
  have hA_ne : pAPoly ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval (1 : ℂ)) h
    simp [pAPoly] at this
    norm_num at this
  have hB_ne : pBPoly ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval (0 : ℂ)) h; simp [pBPoly] at this
  let S_ram : Finset ℂ := chartWronskianPoly.roots.toFinset
  let S_bad : Set ℂ :=
    {x | pAPoly.eval x = 0} ∪
    {x | pBPoly.eval x = 0} ∪
    {x | qLead.eval x = 0} ∪
    ⋃ r ∈ (S_ram : Set ℂ), {x | (C (pBPoly.eval r) * pAPoly - C (pAPoly.eval r) * pBPoly).eval x = 0}
  have hbad_fin : S_bad.Finite := by
    refine Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_
    · exact (pAPoly.roots.toFinset.finite_toSet).subset fun x hx =>
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA_ne).mpr hx))
    · exact (pBPoly.roots.toFinset.finite_toSet).subset fun x hx =>
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_ne).mpr hx))
    · exact (qLead.roots.toFinset.finite_toSet).subset fun x hx =>
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqLead_ne).mpr hx))
    · refine S_ram.finite_toSet.biUnion fun r _ => ?_
      let g := C (pBPoly.eval r) * pAPoly - C (pAPoly.eval r) * pBPoly
      have hg_ne : g ≠ 0 := by
        intro hg0
        have h1 := congrArg (Polynomial.eval (rootA 0)) hg0
        have h2 := congrArg (Polynomial.eval (rootB 0)) hg0
        simp only [g, eval_sub, eval_mul, eval_C, eval_zero,
          pAPoly_eval_rootA, pBPoly_eval_rootB, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
        have hAr0 : pAPoly.eval r = 0 :=
          (mul_eq_zero.mp h1).resolve_right (pBPoly_eval_rootA_ne_zero 0)
        have hBr0 : pBPoly.eval r = 0 :=
          (mul_eq_zero.mp h2).resolve_right (pAPoly_eval_rootB_ne_zero 0)
        rw [pAPoly_eval] at hAr0; rw [pBPoly_eval] at hBr0
        obtain ⟨hD, hE⟩ := polyA_polyB_no_common_zero hAr0 hBr0
        have : (1 : ℂ) = 0 := by linear_combination 2 * hD - hE
        norm_num at this
      exact (g.roots.toFinset.finite_toSet).subset fun x hx =>
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr hx))
  refine hbad_fin.subset fun xStar hx => ?_
  unfold IsRegularChartPt at hx
  by_cases hA : pAPoly.eval xStar = 0
  · exact Or.inl (Or.inl (Or.inl hA))
  by_cases hB : pBPoly.eval xStar = 0
  · exact Or.inl (Or.inl (Or.inr hB))
  by_cases hL : (-14 : ℂ) * pBPoly.eval xStar - 65 * pAPoly.eval xStar = 0
  · refine Or.inl (Or.inr ?_)
    simpa [qLead] using hL
  have hnot_sep : ¬ (∀ x : ℂ, (fibrePoly xStar).eval x = 0 → (fibrePoly xStar).derivative.eval x ≠ 0) :=
    fun h => hx ⟨hA, hB, hL, h⟩
  push Not at hnot_sep
  obtain ⟨r, hr0, hr'⟩ := hnot_sep
  have hr_eq : pBPoly.eval xStar * pAPoly.eval r = pAPoly.eval xStar * pBPoly.eval r := by
    simp only [fibrePoly, eval_sub, eval_mul, eval_C] at hr0
    linear_combination hr0
  have hr'_eq : pBPoly.eval xStar * pAPoly.derivative.eval r =
      pAPoly.eval xStar * pBPoly.derivative.eval r := by
    simp only [fibrePoly, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_sub, eval_mul, eval_C] at hr'
    linear_combination hr'
  have hW : chartWronskianPoly.eval r = 0 := by
    simp only [chartWronskianPoly, eval_sub, eval_mul]
    have hmul : pBPoly.eval xStar *
        (pAPoly.eval r * pBPoly.derivative.eval r - pAPoly.derivative.eval r * pBPoly.eval r) = 0 := by
      linear_combination pBPoly.derivative.eval r * hr_eq - pBPoly.eval r * hr'_eq
    exact (mul_eq_zero.mp hmul).resolve_left hB
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨r, ?_, ?_⟩)
  · simp [S_ram, Polynomial.mem_roots chartWronskianPoly_ne_zero, hW]
  · simp only [Set.mem_setOf_eq, eval_sub, eval_mul, eval_C]
    linear_combination -hr_eq

/-- For every `n : ℕ`, there exist `n` pairwise distinct regular chart points in `ℂ`. -/
theorem exists_distinct_regular_pts (n : ℕ) :
    ∃ x : Fin n → ℂ, Function.Injective x ∧ ∀ i, IsRegularChartPt (x i) := by
  have hinf : {x : ℂ | IsRegularChartPt x}.Infinite := by
    have huniv : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    have hcompl : ({x : ℂ | IsRegularChartPt x})ᶜ = {x : ℂ | ¬ IsRegularChartPt x} := rfl
    exact huniv.diff nonRegular_finite |>.mono fun z hz => by
      simpa [Set.mem_diff] using hz
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq n
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  refine ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), fun i => hs_sub (e i).2⟩

end VPlusTetra
