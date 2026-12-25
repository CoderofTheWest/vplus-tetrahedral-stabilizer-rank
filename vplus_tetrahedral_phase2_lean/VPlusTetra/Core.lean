/-
VPlusTetra.Core
===============
Pure-kernel (zero `sorry`, zero custom axioms, zero `native_decide`) shared foundation for:
- Track A: Tang et al. Proposition 6 pure-product closure strictly over the 4-atom dictionary `D_n`
- Track B: Ternary pair-code seeding obstruction (Theorems 4A, 4B, 4C)
- Track C: Qutrit `V_+` tetrahedral stabilizer-rank upper bounds (`< 0.3993`, `< 0.4061`,
           and zero-Lemma-12 `< 0.3998`, `< 0.4062`)

Stabilizer definitions (`digitsP`, `affinePtP`, `quadPhaseP`, `stabVecP`, `IsStabP`, `DecompCards`,
`stabRank`, `stabRankP`, `IsProdStab3`, `prodStabRank`) match `NorrellR2` / `unitaryfoundation/stabrank`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

namespace VPlusTetra

open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Primitive cube root of unity `ω₃ = exp(2πi / 3)` -/

/-- The primitive third root of unity `ω = exp(2πi / 3) ∈ ℂ`. -/
noncomputable def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  decide +revert

theorem omega3_pow_three : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega3_ne_one : omega3 ≠ 1 := by
  unfold omega3
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨n, hn⟩ := hexp
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : (1 : ℂ) = 3 * (n : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI)
    linear_combination (3 : ℂ) * hn
  have h2 : (1 : ℤ) = 3 * n := by exact_mod_cast h1
  omega

theorem omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hfact : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    linear_combination omega3_pow_three
  exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr omega3_ne_one)

theorem omega3_ne_zero : omega3 ≠ 0 := Complex.exp_ne_zero _

theorem one_sub_omega3_ne_zero : (1 : ℂ) - omega3 ≠ 0 :=
  sub_ne_zero.mpr omega3_ne_one.symm

theorem one_sub_omega3_sq_ne_zero : (1 : ℂ) - omega3 ^ 2 ≠ 0 := by
  intro h
  have hsq : omega3 ^ 2 = 1 := by linear_combination -h
  have h1 : omega3 = 1 := by linear_combination omega3_pow_three - omega3 * hsq
  exact omega3_ne_one h1

theorem omega3_pow_eq_of_mod {a b : ℕ} (h : a % 3 = b % 3) : omega3 ^ a = omega3 ^ b := by
  rw [pow_eq_pow_mod a omega3_pow_three, pow_eq_pow_mod b omega3_pow_three, h]

theorem omega3_pow_mod (a : ℕ) : omega3 ^ a = omega3 ^ (a % 3) :=
  pow_eq_pow_mod a omega3_pow_three

theorem omega3_pow_zmod_add (a b : ZMod 3) :
    omega3 ^ (a + b).val = omega3 ^ a.val * omega3 ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  exact (omega3_pow_mod _).symm

theorem omega3_pow_zmod_mul (a b : ZMod 3) :
    omega3 ^ (a * b).val = (omega3 ^ a.val) ^ b.val := by
  rw [← pow_mul, ZMod.val_mul]
  exact (omega3_pow_mod _).symm

theorem omega3_pow_zmod_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    omega3 ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, omega3 ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, omega3_pow_zmod_add, ih]

theorem star_omega3 : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  unfold omega3
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  have h : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I / 3) =
      (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) - 2 * Real.pi * Complex.I := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem omega3_pow_zmod_ne_one {a : ZMod 3} (ha : a ≠ 0) : omega3 ^ a.val ≠ 1 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · exact absurd rfl ha
  · simpa [ZMod.val_one] using omega3_ne_one
  · intro h
    rw [show (2 : ZMod 3).val = 2 from rfl] at h
    exact one_sub_omega3_sq_ne_zero (by linear_combination -h)

theorem omega3_pow_zmod_inj : Function.Injective (fun a : ZMod 3 => omega3 ^ a.val) := by
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  intro a b hab
  dsimp only at hab
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp only [hv0, hv1, hv2, pow_zero, pow_one] at hab
  · rfl
  · exact absurd hab.symm omega3_ne_one
  · exact absurd (by linear_combination hab) one_sub_omega3_sq_ne_zero
  · exact absurd hab omega3_ne_one
  · rfl
  · have h2 : omega3 * (omega3 - 1) = 0 := by linear_combination -hab
    exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left omega3_ne_zero)) omega3_ne_one
  · exact absurd (by linear_combination -hab) one_sub_omega3_sq_ne_zero
  · have h2 : omega3 * (omega3 - 1) = 0 := by linear_combination hab
    exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left omega3_ne_zero)) omega3_ne_one
  · rfl

theorem sum_zmod3 {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ u : ZMod 3, f u = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

theorem third_sum_omega3_zmod (v : ZMod 3) :
    (1 / 3 : ℂ) * ∑ u : ZMod 3, omega3 ^ (u * v).val = if v = 0 then 1 else 0 := by
  rw [sum_zmod3]
  rcases zmod3_cases v with rfl | rfl | rfl
  · simp; norm_num
  · rw [if_neg (by decide)]
    have h1 : ((1 : ZMod 3) * 1).val = 1 := rfl
    have h2 : ((2 : ZMod 3) * 1).val = 2 := rfl
    simp only [zero_mul, ZMod.val_zero, pow_zero, h1, pow_one, h2]
    linear_combination (1 / 3 : ℂ) * omega3_sq_add_omega3_add_one
  · rw [if_neg (by decide)]
    have h1 : ((1 : ZMod 3) * 2).val = 2 := rfl
    have h2 : ((2 : ZMod 3) * 2).val = 1 := rfl
    simp only [zero_mul, ZMod.val_zero, pow_zero, h1, h2, pow_one]
    linear_combination (1 / 3 : ℂ) * omega3_sq_add_omega3_add_one

theorem sum_omega3_zmod_vec {h : ℕ} (v : Fin h → ZMod 3) :
    ∑ u : Fin h → ZMod 3, omega3 ^ (∑ r : Fin h, u r * v r).val =
      if v = 0 then (3 : ℂ) ^ h else 0 := by
  simp_rw [omega3_pow_zmod_sum]
  rw [← Fintype.prod_sum (fun r u => omega3 ^ (u * v r).val)]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [if_neg hv]
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, v r₀ ≠ 0 := Function.ne_iff.mp hv
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    have h := third_sum_omega3_zmod (v r₀)
    rw [if_neg hr₀] at h
    linear_combination 3 * h

theorem char_orthog_zmod3 {h : ℕ} (v : Fin h → ZMod 3) :
    (1 / 3 : ℂ) ^ h * ∑ u : Fin h → ZMod 3, omega3 ^ (∑ r : Fin h, u r * v r).val =
      if v = 0 then 1 else 0 := by
  rw [sum_omega3_zmod_vec]
  split_ifs
  · rw [← mul_pow]; norm_num
  · simp

/-! ### 2. Stabilizer predicates and rank (aligned with `StabRank` / `NorrellR2`) -/

def stabPeriod : ℕ → ℕ
  | 2 => 4
  | p => p

theorem stabPeriod_three : stabPeriod 3 = 3 := rfl

noncomputable def zeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (stabPeriod p : ℂ))

theorem zeta_three : zeta 3 = omega3 := by
  simp [zeta, omega3, stabPeriod]

def digitsP (p n : ℕ) [NeZero p] : Fin (p ^ n) ≃ (Fin n → ZMod p) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv)

def affinePtP {p n k : ℕ} (x0 : Fin n → ZMod p) (W : Fin k → Fin n → ZMod p)
    (y : Fin k → ZMod p) : Fin n → ZMod p :=
  fun i => x0 i + ∑ j, y j * W j i

def quadPhaseP {p k : ℕ} (Q : Fin k → Fin k → ZMod p) (l : Fin k → ZMod (stabPeriod p))
    (y : Fin k → ZMod p) : ℕ :=
  (stabPeriod p / p) * ∑ i, ∑ j, (Q i j).val * (y i).val * (y j).val
    + ∑ i, (l i).val * (y i).val

noncomputable def stabVecP (p : ℕ) [NeZero p] (n k : ℕ) (x0 : Fin n → ZMod p)
    (W : Fin k → Fin n → ZMod p) (Q : Fin k → Fin k → ZMod p)
    (l : Fin k → ZMod (stabPeriod p)) : (Fin n → ZMod p) → ℂ :=
  fun x => ∑ y : Fin k → ZMod p,
    if x = affinePtP x0 W y then zeta p ^ quadPhaseP Q l y else 0

def IsStabP (p : ℕ) [Fact p.Prime] {n : ℕ} (v : Fin (p ^ n) → ℂ) : Prop :=
  ∃ (c : ℂ) (k : ℕ) (x0 : Fin n → ZMod p) (W : Fin k → Fin n → ZMod p)
    (Q : Fin k → Fin k → ZMod p) (l : Fin k → ZMod (stabPeriod p)),
    c ≠ 0 ∧ Function.Injective (affinePtP x0 W) ∧
    v = fun idx => c * stabVecP p n k x0 W Q l (digitsP p n idx)

def DecompCards {ι : Type*} (IsStab : (ι → ℂ) → Prop) (ψ : ι → ℂ) : Set ℕ :=
  { k | ∃ S : Finset (ι → ℂ),
          S.card = k ∧ (∀ σ ∈ S, IsStab σ) ∧
          ψ ∈ Submodule.span ℂ (↑S : Set (ι → ℂ)) }

noncomputable def stabRank {ι : Type*} (IsStab : (ι → ℂ) → Prop) (ψ : ι → ℂ) : ℕ :=
  sInf (DecompCards IsStab ψ)

noncomputable def stabRankP (p : ℕ) [Fact p.Prime] {n : ℕ} (v : Fin (p ^ n) → ℂ) : ℕ :=
  stabRank (IsStabP p) v

def IsProdStab3 {n : ℕ} (v : Fin (3 ^ n) → ℂ) : Prop :=
  ∃ f : Fin n → (ZMod 3 → ℂ),
    (∀ i, IsStabP 3 (fun idx : Fin (3 ^ 1) => f i (digitsP 3 1 idx 0))) ∧
    v = fun idx => ∏ i, f i (digitsP 3 n idx i)

noncomputable def prodStabRank {n : ℕ} (v : Fin (3 ^ n) → ℂ) : ℕ :=
  stabRank (IsProdStab3 (n := n)) v

theorem stabRank_le_of_decomp {ι : Type*} {IsStab : (ι → ℂ) → Prop} {ψ : ι → ℂ}
    {S : Finset (ι → ℂ)} (hstab : ∀ σ ∈ S, IsStab σ)
    (hspan : ψ ∈ Submodule.span ℂ (↑S : Set (ι → ℂ))) :
    stabRank IsStab ψ ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hstab, hspan⟩

theorem stabRank_le_of_family {ι κ : Type*} [Fintype κ]
    {IsStab : (ι → ℂ) → Prop}
    (σ : κ → (ι → ℂ)) (α : κ → ℂ) (hσ : ∀ j, IsStab (σ j))
    {ψ : ι → ℂ} (h : ψ = ∑ j, α j • σ j) :
    stabRank IsStab ψ ≤ Fintype.card κ := by
  classical
  refine le_trans (stabRank_le_of_decomp (S := Finset.univ.image σ) ?_ ?_)
    (le_trans Finset.card_image_le (by simp))
  · intro τ hτ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hτ
    exact hσ j
  · rw [h]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem stabRank_mono_pred {ι : Type*} {P Q : (ι → ℂ) → Prop}
    (hPQ : ∀ v, P v → Q v) {ψ : ι → ℂ} (hne : (DecompCards P ψ).Nonempty) :
    stabRank Q ψ ≤ stabRank P ψ := by
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem hne
  change stabRank Q ψ ≤ sInf (DecompCards P ψ)
  rw [← hcard]
  exact stabRank_le_of_decomp (fun σ hσ => hPQ σ (hstab σ hσ)) hspan

/-- Every pure-product qutrit stabilizer state is an `n`-qutrit stabilizer state (`IsStabP 3`). -/
theorem IsProdStab3.toIsStabP {n : ℕ} {v : Fin (3 ^ n) → ℂ} (hv : IsProdStab3 v) :
    IsStabP 3 v := by
  classical
  obtain ⟨f, hf, rfl⟩ := hv
  choose c k x0 W Q l hc hinj hfeq using hf
  let e : (Σ i : Fin n, Fin (k i)) ≃ Fin (∑ i : Fin n, k i) :=
    (Fintype.equivFin (Σ i : Fin n, Fin (k i))).trans (finCongr (by rw [Fintype.card_sigma]; simp))
  let cTot : ℂ := ∏ i : Fin n, c i
  let kTot : ℕ := ∑ i : Fin n, k i
  let x0Tot : Fin n → ZMod 3 := fun i => x0 i 0
  let WTot : Fin kTot → Fin n → ZMod 3 := fun j i =>
    let p := e.symm j
    if h : p.1 = i then W p.1 p.2 0 else 0
  let QTot : Fin kTot → Fin kTot → ZMod 3 := fun j₁ j₂ =>
    let p₁ := e.symm j₁
    let p₂ := e.symm j₂
    if h : p₁.1 = p₂.1 then Q p₁.1 p₁.2 (h.symm ▸ p₂.2) else 0
  let lTot : Fin kTot → ZMod (stabPeriod 3) := fun j =>
    let p := e.symm j
    l p.1 p.2
  have hcTot : cTot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  let splitY : (Fin kTot → ZMod 3) ≃ (∀ i : Fin n, Fin (k i) → ZMod 3) :=
    { toFun := fun y i j => y (e ⟨i, j⟩)
      invFun := fun g idx => g (e.symm idx).1 (e.symm idx).2
      left_inv := fun y => funext fun idx => by simp
      right_inv := fun g => funext fun i => funext fun j => by
        dsimp only; generalize h : e.symm (e ⟨i, j⟩) = p
        rw [e.symm_apply_apply] at h; subst h; rfl }
  have haff : ∀ (y : Fin kTot → ZMod 3) (i : Fin n),
      affinePtP x0Tot WTot y i = affinePtP (x0 i) (W i) (splitY y i) 0 := by
    intro y i
    simp only [affinePtP, x0Tot, WTot, splitY, Equiv.coe_fn_mk]
    congr 1
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only; generalize h : e.symm (e ⟨i, j⟩) = p
      rw [e.symm_apply_apply] at h; subst h; simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi']
    · simp
  have hinjTot : Function.Injective (affinePtP x0Tot WTot) := by
    intro y₁ y₂ heq
    apply splitY.injective
    funext i
    apply hinj i
    funext z; fin_cases z
    have hi := congrFun heq i
    rwa [haff, haff] at hi
  have hphase : ∀ y : Fin kTot → ZMod 3,
      quadPhaseP QTot lTot y = ∑ i : Fin n, quadPhaseP (Q i) (l i) (splitY y i) := by
    intro y
    simp only [quadPhaseP, stabPeriod_three, Nat.div_self (by decide : 0 < 3), one_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [← Equiv.sum_comp e, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j₂ _ => ?_
        dsimp only [QTot, splitY, Equiv.coe_fn_mk]
        generalize h1 : e.symm (e ⟨i, j₁⟩) = p₁
        generalize h2 : e.symm (e ⟨i, j₂⟩) = p₂
        rw [e.symm_apply_apply] at h1 h2; subst h1; subst h2
        simp
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j₂ _ => ?_
        simp [QTot, hi'.symm]
      · simp
    · rw [← Equiv.sum_comp e, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [lTot, splitY, Equiv.coe_fn_mk]
      generalize h : e.symm (e ⟨i, j⟩) = p
      rw [e.symm_apply_apply] at h; subst h; rfl
  refine ⟨cTot, kTot, x0Tot, WTot, QTot, lTot, hcTot, hinjTot, ?_⟩
  funext idx
  have hfval : ∀ i (z : ZMod 3),
      f i z = c i * stabVecP 3 1 (k i) (x0 i) (W i) (Q i) (l i) (fun _ => z) := by
    intro i z
    let idx1 : Fin (3 ^ 1) := (digitsP 3 1).symm (fun _ => z)
    have h1 := congrFun (hfeq i) idx1
    simpa [idx1] using h1
  simp_rw [hfval, Finset.prod_mul_distrib]
  congr 1
  simp only [stabVecP]
  rw [Fintype.prod_sum, ← Equiv.sum_comp splitY.symm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcond : (digitsP 3 n idx = affinePtP x0Tot WTot (splitY.symm y)) ↔
      ∀ i : Fin n, (fun _ : Fin 1 => digitsP 3 n idx i) = affinePtP (x0 i) (W i) (y i) := by
    constructor
    · intro h i
      funext z; fin_cases z
      have hi := congrFun h i
      simpa [haff] using hi
    · intro h
      funext i
      rw [haff]
      simpa using congrFun (h i) 0
  by_cases hcnd : digitsP 3 n idx = affinePtP x0Tot WTot (splitY.symm y)
  · rw [if_pos hcnd, hphase, ← Finset.prod_pow_eq_pow_sum]
    have hall := hcond.mp hcnd
    symm
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hall i]
  · rw [if_neg hcnd]
    have hex : ∃ i, (fun _ : Fin 1 => digitsP 3 n idx i) ≠ affinePtP (x0 i) (W i) (y i) :=
      Classical.not_forall.mp (mt hcond.mpr hcnd)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.prod_eq_zero_iff]; exact ⟨i₀, Finset.mem_univ i₀, if_neg hi₀⟩

/-! ### 3. Parity-even subspace `V_+` and 4-atom product dictionary `D_1, D_n` -/

/-- Parity-even vector `(D, E, E)ᵀ ∈ V_+ ⊂ ℂ³`. -/
def vPlusVec (D E : ℂ) : ZMod 3 → ℂ
  | 0 => D
  | 1 => E
  | 2 => E

/-- Predicate characterizing the 2-dimensional parity-even subspace `V_+ ⊂ ℂ³`. -/
def IsVPlus (v : ZMod 3 → ℂ) : Prop := v 1 = v 2

theorem vPlusVec_isVPlus (D E : ℂ) : IsVPlus (vPlusVec D E) := rfl

theorem vPlusVec_eq_self {v : ZMod 3 → ℂ} (hv : IsVPlus v) :
    vPlusVec (v 0) (v 1) = v := by
  funext z
  rcases zmod3_cases z with rfl | rfl | rfl
  · rfl
  · rfl
  · exact hv

/-- The 4 single-qutrit stabilizer atoms inside `V_+`:
    `u_0 = (1, 0, 0)ᵀ` and `u_{ω^a} = (1, ω^a, ω^a)ᵀ` for `a ∈ 𝔽₃`. -/
inductive D1Atom : Type
  | u0 : D1Atom
  | uPhase : ZMod 3 → D1Atom
  deriving DecidableEq

instance : Fintype D1Atom where
  elems := {D1Atom.u0, D1Atom.uPhase 0, D1Atom.uPhase 1, D1Atom.uPhase 2}
  complete a := by
    cases a with
    | u0 => simp
    | uPhase c => rcases zmod3_cases c with rfl | rfl | rfl <;> simp

theorem card_d1Atom : Fintype.card D1Atom = 4 := by decide

/-- Unnormalized ray representatives of the 4 atoms in `D₁`. -/
noncomputable def d1Vec : D1Atom → ZMod 3 → ℂ
  | .u0 => fun z => if z = 0 then 1 else 0
  | .uPhase a => fun z => omega3 ^ (a * z ^ 2).val

theorem d1Vec_u0_eq : d1Vec .u0 = vPlusVec 1 0 := by
  funext z; rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp [d1Vec, vPlusVec, show (2 : ZMod 3) ≠ 0 by decide]

theorem d1Vec_uPhase_eq (a : ZMod 3) : d1Vec (.uPhase a) = vPlusVec 1 (omega3 ^ a.val) := by
  funext z
  rcases zmod3_cases z with rfl | rfl | rfl
  · simp [d1Vec, vPlusVec]
  · simp [d1Vec, vPlusVec]
  · simp [d1Vec, vPlusVec, show (2 : ZMod 3) ^ 2 = 1 by decide]

theorem d1Vec_isVPlus (atom : D1Atom) : IsVPlus (d1Vec atom) := by
  cases atom with
  | u0 => rw [d1Vec_u0_eq]; exact vPlusVec_isVPlus _ _
  | uPhase a => rw [d1Vec_uPhase_eq]; exact vPlusVec_isVPlus _ _

private theorem affinePtP_id1_inj :
    Function.Injective (affinePtP (p := 3) (n := 1) (k := 1) 0 ![![1]]) := by
  intro y₁ y₂ h
  funext i; fin_cases i
  simpa [affinePtP] using congrFun h 0

private theorem stabVecP_1_1 (q : ZMod 3) (l : ZMod (stabPeriod 3)) (x : Fin 1 → ZMod 3) :
    stabVecP 3 1 1 0 ![![1]] ![![q]] ![l] x =
      omega3 ^ (q.val * (x 0).val * (x 0).val + l.val * (x 0).val) := by
  have hpt : ∀ y : Fin 1 → ZMod 3, affinePtP (p := 3) 0 ![![1]] y = y := by
    intro y; funext i; fin_cases i; simp [affinePtP]
  unfold stabVecP
  simp only [hpt]
  rw [Finset.sum_eq_single x]
  · simp [quadPhaseP, zeta_three, stabPeriod_three]
  · intro y _ hyx; rw [if_neg (Ne.symm hyx)]
  · simp

/-- Every atom in `D₁` is a 1-qutrit stabilizer state (`IsStabP 3`). -/
theorem d1Vec_isStabP (atom : D1Atom) :
    IsStabP 3 (fun idx : Fin (3 ^ 1) => d1Vec atom (digitsP 3 1 idx 0)) := by
  cases atom with
  | u0 =>
    refine ⟨1, 0, 0, Fin.elim0, fun i _ => Fin.elim0 i, Fin.elim0,
      one_ne_zero, Function.injective_of_subsingleton _, ?_⟩
    funext idx
    have haff0 : ∀ y, affinePtP (p := 3) (0 : Fin 1 → ZMod 3) Fin.elim0 y = 0 := by
      intro y; funext i; fin_cases i; simp [affinePtP]
    simp only [one_mul, stabVecP, Fintype.sum_unique, haff0, quadPhaseP, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, add_zero, pow_zero]
    have hiff : digitsP 3 1 idx = 0 ↔ digitsP 3 1 idx 0 = 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    by_cases h0 : digitsP 3 1 idx 0 = 0
    · rw [if_pos (hiff.mpr h0)]; simp [d1Vec, h0]
    · rw [if_neg (mt hiff.mp h0)]; simp [d1Vec, h0]
  | uPhase a =>
    refine ⟨1, 1, 0, ![![1]], ![![a]], ![0], one_ne_zero, affinePtP_id1_inj, ?_⟩
    funext idx
    rw [one_mul, stabVecP_1_1]
    simp only [d1Vec, ZMod.val_zero, zero_mul, add_zero]
    apply omega3_pow_eq_of_mod
    generalize digitsP 3 1 idx 0 = z
    rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases z with rfl | rfl | rfl <;> decide

/-- `n`-qutrit pure-product vector from the 4-atom dictionary `D_n = D₁^{⊗ n}`. -/
noncomputable def d4Vec {n : ℕ} (d : Fin n → D1Atom) : Fin (3 ^ n) → ℂ :=
  fun idx => ∏ i : Fin n, d1Vec (d i) (digitsP 3 n idx i)

/-- Predicate for membership in the 4-atom pure-product dictionary `D_n`. -/
def IsD4Prod {n : ℕ} (v : Fin (3 ^ n) → ℂ) : Prop :=
  ∃ d : Fin n → D1Atom, v = d4Vec d

/-- Pure-product rank strictly over the 4-atom dictionary `D_n`. -/
noncomputable def d4Rank {n : ℕ} (v : Fin (3 ^ n) → ℂ) : ℕ :=
  stabRank (IsD4Prod (n := n)) v

theorem d4Vec_isProdStab3 {n : ℕ} (d : Fin n → D1Atom) : IsProdStab3 (d4Vec d) :=
  ⟨fun i => d1Vec (d i), fun i => d1Vec_isStabP (d i), rfl⟩

theorem IsD4Prod.toIsProdStab3 {n : ℕ} {v : Fin (3 ^ n) → ℂ} (hv : IsD4Prod v) :
    IsProdStab3 v := by
  obtain ⟨d, rfl⟩ := hv
  exact d4Vec_isProdStab3 d

theorem IsD4Prod.toIsStabP {n : ℕ} {v : Fin (3 ^ n) → ℂ} (hv : IsD4Prod v) :
    IsStabP 3 v :=
  hv.toIsProdStab3.toIsStabP

theorem prodStabRank_le_d4Rank {n : ℕ} {v : Fin (3 ^ n) → ℂ}
    (hne : (DecompCards (IsD4Prod (n := n)) v).Nonempty) :
    prodStabRank v ≤ d4Rank v :=
  stabRank_mono_pred (fun _ h => h.toIsProdStab3) hne

theorem stabRankP_le_d4Rank {n : ℕ} {v : Fin (3 ^ n) → ℂ}
    (hne : (DecompCards (IsD4Prod (n := n)) v).Nonempty) :
    stabRankP 3 v ≤ d4Rank v :=
  stabRank_mono_pred (fun _ h => h.toIsStabP) hne

/-- Tensor product of `a`-qutrit and `b`-qutrit state vectors along `Fin (a + b)`. -/
def prodVecAppend {a b : ℕ} (v : Fin (3 ^ a) → ℂ) (w : Fin (3 ^ b) → ℂ) :
    Fin (3 ^ (a + b)) → ℂ :=
  fun idx =>
    v ((digitsP 3 a).symm (fun i => digitsP 3 (a + b) idx (Fin.castAdd b i))) *
    w ((digitsP 3 b).symm (fun j => digitsP 3 (a + b) idx (Fin.natAdd a j)))

theorem IsD4Prod.append {a b : ℕ} {v : Fin (3 ^ a) → ℂ} {w : Fin (3 ^ b) → ℂ}
    (hv : IsD4Prod v) (hw : IsD4Prod w) :
    IsD4Prod (prodVecAppend v w) := by
  obtain ⟨dv, rfl⟩ := hv
  obtain ⟨dw, rfl⟩ := hw
  refine ⟨Fin.addCases dv dw, ?_⟩
  funext idx
  simp only [prodVecAppend, d4Vec, Equiv.apply_symm_apply, Fin.prod_univ_add,
    Fin.addCases_left, Fin.addCases_right]

theorem IsD4Prod.comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) {v : Fin (3 ^ n) → ℂ}
    (hv : IsD4Prod v) :
    IsD4Prod (fun idx => v ((digitsP 3 n).symm (digitsP 3 n idx ∘ e))) := by
  obtain ⟨d, rfl⟩ := hv
  refine ⟨fun i => d (e.symm i), ?_⟩
  funext idx
  simp only [d4Vec, Equiv.apply_symm_apply, Function.comp_apply]
  exact (Equiv.prod_comp e.symm (fun j => d1Vec (d j) (digitsP 3 n idx (e j)))).symm.trans (by simp)

/-! ### 4. Standard Norrell state `|N_std⟩`, `|H_3⟩`, and pure-tensor helpers -/

/-- Unnormalized standard Norrell state `(0, 1, 1)ᵀ ∈ V_+`. -/
def norStd1 : ZMod 3 → ℂ := vPlusVec 0 1

/-- Unnormalized `n`-copy standard Norrell state `|N_std⟩^{⊗ n}` (up to `2^{-n/2}`). -/
def norStdVec (n : ℕ) : Fin (3 ^ n) → ℂ :=
  fun idx => ∏ i : Fin n, norStd1 (digitsP 3 n idx i)

/-- Normalized `n`-copy standard Norrell state `((0, 1, 1)/√2)^{⊗ n}`. -/
noncomputable def norStdNormVec (n : ℕ) : Fin (3 ^ n) → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹ ^ n) • norStdVec n

/-- Unnormalized single-qutrit `|H_3⟩ = (1 + √3, 1, 1)ᵀ ∈ V_+`. -/
noncomputable def h3Vec1 : ZMod 3 → ℂ := vPlusVec (1 + (Real.sqrt 3 : ℂ)) 1

/-- Unnormalized `n`-copy `|H_3⟩^{⊗ n}`. -/
noncomputable def h3Vec (n : ℕ) : Fin (3 ^ n) → ℂ :=
  fun idx => ∏ i : Fin n, h3Vec1 (digitsP 3 n idx i)

/-- Exact 2-term `D₁` decomposition of the standard Norrell state:
    `(0, 1, 1) = (1, 1, 1) - (1, 0, 0) = u_1 - u_0`. -/
theorem norStd1_eq_u1_sub_u0 (z : ZMod 3) :
    norStd1 z = d1Vec (.uPhase 0) z - d1Vec .u0 z := by
  rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp [norStd1, vPlusVec, d1Vec, show (2 : ZMod 3) ≠ 0 by decide]

/-- Every pure tensor power of a `V_+` vector is spanned by `D_n` (in fact by `{u_0, u_1}^{⊗ n}`). -/
theorem vPlus_tensor_in_span_D4 {n : ℕ} (f : Fin n → ZMod 3 → ℂ) (hf : ∀ i, IsVPlus (f i)) :
    (DecompCards (IsD4Prod (n := n)) (fun idx => ∏ i, f i (digitsP 3 n idx i))).Nonempty := by
  classical
  have h1 : ∀ i z, f i z = (f i 0 - f i 1) * d1Vec .u0 z + f i 1 * d1Vec (.uPhase 0) z := by
    intro i z
    have hvi : f i 1 = f i 2 := hf i
    rcases zmod3_cases z with rfl | rfl | rfl
    · simp [d1Vec]
    · simp [d1Vec]
    · simp [d1Vec, show (2 : ZMod 3) ≠ 0 by decide, hvi]
  let atomOf : Bool → D1Atom := fun b => if b then .uPhase 0 else .u0
  let coeffOf : Fin n → Bool → ℂ := fun i b => if b then f i 1 else f i 0 - f i 1
  let σ : (Fin n → Bool) → (Fin (3 ^ n) → ℂ) := fun s => d4Vec (fun i => atomOf (s i))
  let α : (Fin n → Bool) → ℂ := fun s => ∏ i, coeffOf i (s i)
  have hexp : (fun idx => ∏ i, f i (digitsP 3 n idx i)) = ∑ s : Fin n → Bool, α s • σ s := by
    funext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α, σ, d4Vec]
    have hprod : ∏ i : Fin n, f i (digitsP 3 n idx i) =
        ∏ i : Fin n, ∑ b : Bool, coeffOf i b * d1Vec (atomOf b) (digitsP 3 n idx i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool, add_comm]
      simpa [coeffOf, atomOf] using h1 i (digitsP 3 n idx i)
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.prod_mul_distrib]
  refine ⟨(Finset.univ.image σ).card, Finset.univ.image σ, rfl, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hτ
    exact ⟨fun i => atomOf (s i), rfl⟩
  · rw [hexp]
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem σ (Finset.mem_univ s))))

theorem d4Rank_smul_le {n : ℕ} (c : ℂ) {ψ : Fin (3 ^ n) → ℂ}
    (hne : (DecompCards (IsD4Prod (n := n)) ψ).Nonempty) :
    d4Rank (c • ψ) ≤ d4Rank ψ := by
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem hne
  change stabRank IsD4Prod (c • ψ) ≤ sInf (DecompCards IsD4Prod ψ)
  rw [← hcard]
  exact stabRank_le_of_decomp hstab (Submodule.smul_mem _ c hspan)

theorem d4Rank_add_le {n : ℕ} {ψ₁ ψ₂ : Fin (3 ^ n) → ℂ}
    (hne₁ : (DecompCards (IsD4Prod (n := n)) ψ₁).Nonempty)
    (hne₂ : (DecompCards (IsD4Prod (n := n)) ψ₂).Nonempty) :
    d4Rank (ψ₁ + ψ₂) ≤ d4Rank ψ₁ + d4Rank ψ₂ := by
  classical
  obtain ⟨S₁, hc₁, hs₁, hsp₁⟩ := Nat.sInf_mem hne₁
  obtain ⟨S₂, hc₂, hs₂, hsp₂⟩ := Nat.sInf_mem hne₂
  refine le_trans (stabRank_le_of_decomp (S := S₁ ∪ S₂) ?_ ?_) (by
    change (S₁ ∪ S₂).card ≤ sInf _ + sInf _
    rw [← hc₁, ← hc₂]; exact Finset.card_union_le S₁ S₂)
  · intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact hs₁ σ h
    · exact hs₂ σ h
  · exact Submodule.add_mem _
      (Submodule.span_mono (by simp) hsp₁)
      (Submodule.span_mono (by simp) hsp₂)

theorem d4Decomp_add {n : ℕ} {ψ₁ ψ₂ : Fin (3 ^ n) → ℂ}
    (h₁ : (DecompCards (IsD4Prod (n := n)) ψ₁).Nonempty)
    (h₂ : (DecompCards (IsD4Prod (n := n)) ψ₂).Nonempty) :
    (DecompCards (IsD4Prod (n := n)) (ψ₁ + ψ₂)).Nonempty := by
  classical
  obtain ⟨_, S₁, _, hs₁, hsp₁⟩ := h₁
  obtain ⟨_, S₂, _, hs₂, hsp₂⟩ := h₂
  refine ⟨(S₁ ∪ S₂).card, S₁ ∪ S₂, rfl, ?_, ?_⟩
  · intro σ hσ; rcases Finset.mem_union.mp hσ with h | h; exact hs₁ σ h; exact hs₂ σ h
  · exact Submodule.add_mem _ (Submodule.span_mono (by simp) hsp₁) (Submodule.span_mono (by simp) hsp₂)

theorem d4Decomp_smul {n : ℕ} (c : ℂ) {ψ : Fin (3 ^ n) → ℂ}
    (h : (DecompCards (IsD4Prod (n := n)) ψ).Nonempty) :
    (DecompCards (IsD4Prod (n := n)) (c • ψ)).Nonempty := by
  obtain ⟨k, S, hc, hs, hsp⟩ := h
  exact ⟨k, S, hc, hs, Submodule.smul_mem _ c hsp⟩

theorem d4Decomp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin (3 ^ n) → ℂ))
    (hf : ∀ i ∈ s, (DecompCards (IsD4Prod (n := n)) (f i)).Nonempty) :
    (DecompCards (IsD4Prod (n := n)) (∑ i ∈ s, f i)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, ∅, rfl, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact d4Decomp_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem d4Rank_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin (3 ^ n) → ℂ))
    (hf : ∀ i ∈ s, (DecompCards (IsD4Prod (n := n)) (f i)).Nonempty) :
    d4Rank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, d4Rank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero]
    exact Nat.eq_zero_of_le_zero (stabRank_le_of_decomp (S := ∅) (by simp) (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := d4Decomp_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact le_trans (d4Rank_add_le hfa hfs) (Nat.add_le_add_left (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

theorem d4Rank_append_le {a b : ℕ} {ψ₁ : Fin (3 ^ a) → ℂ} {ψ₂ : Fin (3 ^ b) → ℂ}
    (hne₁ : (DecompCards (IsD4Prod (n := a)) ψ₁).Nonempty)
    (hne₂ : (DecompCards (IsD4Prod (n := b)) ψ₂).Nonempty) :
    d4Rank (prodVecAppend ψ₁ ψ₂) ≤ d4Rank ψ₁ * d4Rank ψ₂ := by
  classical
  obtain ⟨S₁, hc₁, hs₁, hsp₁⟩ := Nat.sInf_mem hne₁
  obtain ⟨S₂, hc₂, hs₂, hsp₂⟩ := Nat.sInf_mem hne₂
  change stabRank IsD4Prod (prodVecAppend ψ₁ ψ₂) ≤ sInf _ * sInf _
  rw [← hc₁, ← hc₂]
  let S := (S₁ ×ˢ S₂).image (fun p => prodVecAppend p.1 p.2)
  refine le_trans (stabRank_le_of_decomp (S := S) ?_ ?_)
    (le_trans Finset.card_image_le (by simp))
  · intro τ hτ
    obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.mp hτ
    exact (hs₁ σ₁ (Finset.mem_product.mp hp).1).append (hs₂ σ₂ (Finset.mem_product.mp hp).2)
  · rw [Finsupp.mem_span_iff_linearCombination] at hsp₁ hsp₂
    obtain ⟨c₁, rfl⟩ := hsp₁
    obtain ⟨c₂, rfl⟩ := hsp₂
    have heq : prodVecAppend (Finsupp.linearCombination ℂ (fun x : (↑S₁ : Set (Fin (3 ^ a) → ℂ)) => (x : Fin (3 ^ a) → ℂ)) c₁)
        (Finsupp.linearCombination ℂ (fun y : (↑S₂ : Set (Fin (3 ^ b) → ℂ)) => (y : Fin (3 ^ b) → ℂ)) c₂) =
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

theorem d4Rank_comp_equiv_le {n : ℕ} (e : Fin n ≃ Fin n) {ψ : Fin (3 ^ n) → ℂ}
    (hne : (DecompCards (IsD4Prod (n := n)) ψ).Nonempty) :
    d4Rank (fun idx => ψ ((digitsP 3 n).symm (digitsP 3 n idx ∘ e))) ≤ d4Rank ψ := by
  classical
  let perm : (Fin (3 ^ n) → ℂ) →ₗ[ℂ] (Fin (3 ^ n) → ℂ) :=
    { toFun := fun v idx => v ((digitsP 3 n).symm (digitsP 3 n idx ∘ e))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S, hcard, hstab, hspan⟩ := Nat.sInf_mem hne
  refine le_trans (stabRank_le_of_decomp (S := S.image perm) ?_ ?_) (by
    change (S.image perm).card ≤ sInf _; rw [← hcard]; exact Finset.card_image_le)
  · intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    exact (hstab σ hσ).comp_equiv e
  · have hm := Submodule.apply_mem_span_image_of_mem_span perm hspan
    simpa [Finset.coe_image] using hm

theorem d4Rank_zero_qutrit (ψ : Fin (3 ^ 0) → ℂ) : d4Rank ψ ≤ 1 := by
  let oneVec : Fin (3 ^ 0) → ℂ := d4Vec Fin.elim0
  have hone : IsD4Prod oneVec := ⟨Fin.elim0, rfl⟩
  have h : ψ = ψ 0 • oneVec := by
    funext idx; fin_cases idx; simp [oneVec, d4Vec]
  simpa using stabRank_le_of_decomp (S := {oneVec}) (by simpa using hone)
    (h ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem d4Decomp_zero_qutrit (ψ : Fin (3 ^ 0) → ℂ) :
    (DecompCards (IsD4Prod (n := 0)) ψ).Nonempty := by
  let oneVec : Fin (3 ^ 0) → ℂ := d4Vec Fin.elim0
  have hone : IsD4Prod oneVec := ⟨Fin.elim0, rfl⟩
  have h : ψ = ψ 0 • oneVec := by funext idx; fin_cases idx; simp [oneVec, d4Vec]
  exact ⟨1, {oneVec}, rfl, fun σ hσ => by rw [Finset.mem_singleton.mp hσ]; exact hone,
    h ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩

theorem d4Rank_d4Vec_le {n : ℕ} (d : Fin n → D1Atom) : d4Rank (d4Vec d) ≤ 1 := by
  have hd : IsD4Prod (d4Vec d) := ⟨d, rfl⟩
  simpa using stabRank_le_of_decomp (IsStab := IsD4Prod) (S := {d4Vec d})
    (fun σ hσ => by rw [Finset.mem_singleton.mp hσ]; exact hd) (Submodule.subset_span (by simp))

theorem d4Decomp_d4Vec {n : ℕ} (d : Fin n → D1Atom) :
    (DecompCards (IsD4Prod (n := n)) (d4Vec d)).Nonempty :=
  ⟨1, {d4Vec d}, rfl, fun σ hσ => by rw [Finset.mem_singleton.mp hσ]; exact ⟨d, rfl⟩,
    Submodule.subset_span (by simp)⟩

theorem d4Rank_norStd1_le : d4Rank (norStdVec 1) ≤ 2 := by
  let σ : Fin 2 → Fin (3 ^ 1) → ℂ := ![d4Vec (fun _ => .uPhase 0), d4Vec (fun _ => .u0)]
  let α : Fin 2 → ℂ := ![1, -1]
  have h := stabRank_le_of_family (IsStab := IsD4Prod) σ α
    (fun j => by fin_cases j <;> simp [σ, IsD4Prod]) (ψ := norStdVec 1) (by
      funext idx
      simp only [norStdVec, Fin.prod_univ_one, Fin.sum_univ_two, Fin.isValue, Pi.smul_apply,
        smul_eq_mul, σ, α, Matrix.cons_val_zero, Matrix.cons_val_one, d4Vec,
        Finset.sum_apply, one_mul, neg_mul]
      rw [norStd1_eq_u1_sub_u0]
      ring)
  simpa using h

end VPlusTetra
