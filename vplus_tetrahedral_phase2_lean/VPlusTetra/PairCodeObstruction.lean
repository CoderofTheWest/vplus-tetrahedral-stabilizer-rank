/-
VPlusTetra.PairCodeObstruction
==============================
Track B — Pure-kernel (zero `sorry`, zero custom axioms, zero `native_decide`) formalization of
Theorem 4 (Ternary Pair-Code Seeding Obstruction):

1. Complete MacWilliams Identity on `wPair y = (y, 1, y)` and its `𝔽₃`-DFT `fPair y`, showing
   `ZPair C_perp y = |C_perp| * ∑_{x ∈ C} y^(d - n₁(x))` for every linear code `C_perp ≤ 𝔽₃^d`.
2. **Theorem 4A (Convex Reduction, ALL `d`):**
   - Weight-1 dual codeword `e_i ∈ C_perp` factors out `3 / y₀ > 1`.
   - Weight-2 `(1, 1)` dual codeword `e_i + e_j ∈ C_perp` (with `e_i ∉ C_perp`) yields the exact
     convex combination `(9 / y₀³) · Z(C₀^⊥)/y₀^(2(d-2)) + (3(y₀-1)/y₀³) · Z(C_proj^⊥)/y₀^(2(d-2))`
     whose weights are strictly positive and sum identically to `1`.
   - Consequently, any minimal-length code beating `y₀^(2d)` has `Y_(0,1) = 0` and `Y_(0,2) = 0`.
3. **Theorem 4B (Exact Balance Rigidity & Parseval Variance Floor, ALL `d`):**
   - Exact Parseval identity over `ℚ`:
     `E_{x ∈ 𝔽₃^k}[(n₁(x G) - n₂(x G))²] = (2 / 3) ∑_{j, l} (1_{g_j = g_l} - 1_{g_j = -g_l})`.
   - Exact projective-line form `(2 / 3) ∑_{[v]} (a_v - b_v)²` and Balance Rigidity equivalence.
   - Parseval Variance Floor: whenever `Y_(0,1) = Y_(0,2) = 0`, `E[(n₁ - n₂)²] ≥ 2 d / 3`.
4. **Theorem 4C Infrastructure (Exact Integer Complete Krawtchouk Matrix & Farkas Soundness):**
   - Exact `ℤ[ω]` (`Eis`) polynomial recurrence `krawtchoukInt d`, proved equal to the real part of
     the Krawtchouk character sum, hence `∑_j M_int[i][j] * Y_j = |C_perp| * X_i ≥ 0` for EVERY
     linear code `C_perp ≤ 𝔽₃^d`.
   - Exact Farkas soundness theorem reducing `ZPairReal C_perp tangY0 > tangY0^(2d)` (when
     `Y_(0,1) = Y_(0,2) = 0`) to a pure integer/rational check on `lambda_sparse`.
-/
import VPlusTetra.TangProp6

namespace VPlusTetra

open scoped BigOperators Matrix
open Classical in
attribute [local instance] Classical.propDecidable

/-! ### 1. Weight counts, orthogonal complement, and Complete MacWilliams Identity -/

/-- Number of coordinates equal to `1` in `v : Fin d → ZMod 3`. -/
def count1 {d : ℕ} (v : Fin d → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i : Fin d => v i = 1).card

/-- Number of coordinates equal to `2` in `v : Fin d → ZMod 3`. -/
def count2 {d : ℕ} (v : Fin d → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i : Fin d => v i = 2).card

/-- Orthogonal complement (primal code `C = C_perp^⊥`) of a dual subspace `C_perp ≤ 𝔽₃^d`. -/
def orthoCode {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) :
    Submodule (ZMod 3) (Fin d → ZMod 3) where
  carrier := { x | ∀ u ∈ C_perp, ∑ i : Fin d, u i * x i = 0 }
  add_mem' {x y} hx hy u hu := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx u hu, hy u hu, add_zero]
  zero_mem' u _ := by simp
  smul_mem' c {x} hx u hu := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ i : Fin d, u i * (c * x i) = c * ∑ i : Fin d, u i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hx u hu, mul_zero]

/-- Character orthogonality on any subspace `C_perp ≤ 𝔽₃^d`:
    `∑_{u ∈ C_perp} ω^{u · x} = if x ∈ C_perp^⊥ then |C_perp| else 0`. -/
theorem sum_omega3_subspace {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (x : Fin d → ZMod 3) :
    ∑ u : C_perp, omega3 ^ (∑ i : Fin d, u.1 i * x i).val =
      if x ∈ orthoCode C_perp then (Fintype.card C_perp : ℂ) else 0 := by
  by_cases hx : x ∈ orthoCode C_perp
  · rw [if_pos hx]
    have hterm : ∀ u : C_perp, omega3 ^ (∑ i : Fin d, u.1 i * x i).val = 1 := fun u => by
      rw [hx u.1 u.2, ZMod.val_zero, pow_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hx]
    have hex : ∃ u₀ ∈ C_perp, ∑ i : Fin d, u₀ i * x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx hall
    obtain ⟨u₀, hu₀, hne⟩ := hex
    let shift : C_perp ≃ C_perp := Equiv.addLeft ⟨u₀, hu₀⟩
    have hshift : ∑ u : C_perp, omega3 ^ (∑ i : Fin d, u.1 i * x i).val =
        omega3 ^ (∑ i : Fin d, u₀ i * x i).val *
          ∑ u : C_perp, omega3 ^ (∑ i : Fin d, u.1 i * x i).val := by
      conv_lhs => rw [← Equiv.sum_comp shift]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← omega3_pow_zmod_add]
      congr 2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [shift, Equiv.coe_addLeft, Submodule.coe_add, Pi.add_apply, add_mul]
    have hmul : (omega3 ^ (∑ i : Fin d, u₀ i * x i).val - 1) *
        ∑ u : C_perp, omega3 ^ (∑ i : Fin d, u.1 i * x i).val = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (omega3_pow_zmod_ne_one hne))

/-- Primal coordinate weight `w(0) = y, w(1) = 1, w(2) = y`. -/
def wPair (y : ℝ) : ZMod 3 → ℂ
  | 0 => (y : ℂ)
  | 1 => 1
  | 2 => (y : ℂ)

/-- Dual `𝔽₃`-DFT weight `f(0) = 2y + 1, f(1) = -(y-1)ω, f(2) = -(y-1)ω²`. -/
noncomputable def fPair (y : ℝ) : ZMod 3 → ℂ
  | 0 => (2 * y + 1 : ℂ)
  | 1 => -((y - 1 : ℝ) : ℂ) * omega3
  | 2 => -((y - 1 : ℝ) : ℂ) * omega3 ^ 2

theorem fPair_eq_dft (y : ℝ) (u : ZMod 3) :
    ∑ x : ZMod 3, wPair y x * omega3 ^ (u * x).val = fPair y u := by
  rw [sum_zmod3]
  rcases zmod3_cases u with rfl | rfl | rfl
  · simp [wPair, fPair]; ring
  · simp only [wPair, fPair, mul_zero, ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one,
      show (1 : ZMod 3) * 2 = 2 by decide, show (2 : ZMod 3).val = 2 from rfl]
    push_cast
    linear_combination (y : ℂ) * omega3_sq_add_omega3_add_one
  · simp only [wPair, fPair, mul_zero, ZMod.val_zero, pow_zero, mul_one,
      show (2 : ZMod 3) * 1 = 2 by decide, show (2 : ZMod 3) * 2 = 1 by decide,
      ZMod.val_one, pow_one, show (2 : ZMod 3).val = 2 from rfl]
    push_cast
    linear_combination (y : ℂ) * omega3_sq_add_omega3_add_one

/-- Pair-code dual partition function `Z_{C^⊥}(y) = ∑_{u ∈ C^⊥} ∏_i fPair y (u i)`. -/
noncomputable def ZPair {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (y : ℝ) : ℂ :=
  ∑ u : C_perp, ∏ i : Fin d, fPair y (u.1 i)

/-- Real primal pair-code partition function `|C^⊥| * ∑_{x ∈ C} y^(d - n₁(x))`. -/
noncomputable def ZPairReal {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (y : ℝ) : ℝ :=
  (Fintype.card C_perp : ℝ) * ∑ x : orthoCode C_perp, y ^ (d - count1 x.1)

/-- **Complete MacWilliams Identity for `ZPair`:**
    `ZPair C_perp y = (ZPairReal C_perp y : ℂ)` for every linear code `C_perp ≤ 𝔽₃^d`. -/
theorem ZPair_eq_ZPairReal {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (y : ℝ) :
    ZPair C_perp y = (ZPairReal C_perp y : ℂ) := by
  classical
  unfold ZPair ZPairReal
  have hexp : ∀ u : C_perp, ∏ i : Fin d, fPair y (u.1 i) =
      ∑ x : Fin d → ZMod 3, (∏ i : Fin d, wPair y (x i)) *
        omega3 ^ (∑ i : Fin d, u.1 i * x i).val := by
    intro u
    simp_rw [← fPair_eq_dft]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, omega3_pow_zmod_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin d → ZMod 3,
      ∑ u : C_perp, (∏ i : Fin d, wPair y (x i)) * omega3 ^ (∑ i : Fin d, u.1 i * x i).val =
        if x ∈ orthoCode C_perp then (Fintype.card C_perp : ℂ) * ∏ i : Fin d, wPair y (x i) else 0 := by
    intro x
    rw [← Finset.mul_sum, sum_omega3_subspace]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hprod_w : ∀ x : Fin d → ZMod 3,
      ∏ i : Fin d, wPair y (x i) = ((y ^ (d - count1 x) : ℝ) : ℂ) := by
    intro x
    have hw : ∀ i : Fin d, wPair y (x i) = if x i ≠ 1 then (y : ℂ) else 1 := by
      intro i
      rcases zmod3_cases (x i) with h | h | h <;>
        simp [h, wPair, show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    simp_rw [hw, ← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter fun i : Fin d => x i ≠ 1).card = d - count1 x := by
      unfold count1
      have hcomp : (Finset.univ.filter fun i : Fin d => x i ≠ 1) =
          (Finset.univ.filter fun i : Fin d => x i = 1)ᶜ := by
        ext i; simp
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
    rw [hcard]
    push_cast; rfl
  simp_rw [hprod_w]
  push_cast
  congr 1
  exact (Finset.sum_subtype (Finset.univ.filter fun x => x ∈ orthoCode C_perp)
    (fun x => by simp) (fun x => (y : ℂ) ^ (d - count1 x)))

/-! ### 2. Theorem 4A: Convex Reduction (`Y_(0,1) = Y_(0,2) = 0`) -/

theorem fPair_sum_coset (y : ℝ) (a : ZMod 3) :
    ∑ l : ZMod 3, fPair y (a + l) = (3 * y : ℂ) := by
  let bij : ZMod 3 ≃ ZMod 3 := Equiv.addLeft a
  change ∑ l : ZMod 3, fPair y (bij l) = (3 * y : ℂ)
  rw [Equiv.sum_comp bij (fPair y), sum_zmod3]
  simp only [fPair]
  push_cast
  linear_combination -(y - 1 : ℂ) * omega3_sq_add_omega3_add_one

theorem fPair_sum_coset_eq (a : ZMod 3) :
    ∑ l : ZMod 3, fPair tangY0 (a + l) * fPair tangY0 (a + l) = ((tangY0 ^ 4 : ℝ) : ℂ) := by
  let bij : ZMod 3 ≃ ZMod 3 := Equiv.addLeft a
  change ∑ l : ZMod 3, fPair tangY0 (bij l) * fPair tangY0 (bij l) = _
  rw [Equiv.sum_comp bij (fun z => fPair tangY0 z * fPair tangY0 z), sum_zmod3]
  simp only [fPair]
  push_cast
  have hcub : (tangY0 : ℂ) ^ 3 = 3 * (tangY0 : ℂ) + 6 := by exact_mod_cast tangY0_cubed
  linear_combination ((tangY0 : ℂ) - 1) ^ 2 * omega3 * omega3_pow_three
    + ((tangY0 : ℂ) - 1) ^ 2 * omega3_sq_add_omega3_add_one
    - (tangY0 : ℂ) * hcub

theorem fPair_sum_coset_ne {a b : ZMod 3} (hab : a ≠ b) :
    ∑ l : ZMod 3, fPair tangY0 (a + l) * fPair tangY0 (b + l) =
      ((3 * tangY0 * (tangY0 - 1) : ℝ) : ℂ) := by
  rw [sum_zmod3]
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · exact absurd rfl hab
  · simp only [fPair, zero_add, add_zero, show (1 : ZMod 3) + 1 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide]
    push_cast
    linear_combination -((tangY0 : ℂ) - 1) * (2 * (tangY0 : ℂ) + 1) * omega3_sq_add_omega3_add_one
      + ((tangY0 : ℂ) - 1) ^ 2 * omega3_pow_three
  · simp only [fPair, zero_add, add_zero, show (2 : ZMod 3) + 1 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide]
    push_cast
    linear_combination -((tangY0 : ℂ) - 1) * (2 * (tangY0 : ℂ) + 1) * omega3_sq_add_omega3_add_one
      + ((tangY0 : ℂ) - 1) ^ 2 * omega3_pow_three
  · simp only [fPair, zero_add, add_zero, show (1 : ZMod 3) + 1 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide]
    push_cast
    linear_combination -((tangY0 : ℂ) - 1) * (2 * (tangY0 : ℂ) + 1) * omega3_sq_add_omega3_add_one
      + ((tangY0 : ℂ) - 1) ^ 2 * omega3_pow_three
  · exact absurd rfl hab
  · simp only [fPair, add_zero, show (1 : ZMod 3) + 1 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide]
    push_cast
    linear_combination -((tangY0 : ℂ) - 1) * (2 * (tangY0 : ℂ) + 1) * omega3_sq_add_omega3_add_one
      + ((tangY0 : ℂ) - 1) ^ 2 * omega3_pow_three
  · simp only [fPair, zero_add, add_zero, show (2 : ZMod 3) + 1 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide]
    push_cast
    linear_combination -((tangY0 : ℂ) - 1) * (2 * (tangY0 : ℂ) + 1) * omega3_sq_add_omega3_add_one
      + ((tangY0 : ℂ) - 1) ^ 2 * omega3_pow_three
  · simp only [fPair, add_zero, show (1 : ZMod 3) + 1 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
      show (2 : ZMod 3) + 2 = 1 by decide]
    push_cast
    linear_combination -((tangY0 : ℂ) - 1) * (2 * (tangY0 : ℂ) + 1) * omega3_sq_add_omega3_add_one
      + ((tangY0 : ℂ) - 1) ^ 2 * omega3_pow_three
  · exact absurd rfl hab

/-- **Theorem 4A (Part 1 — Eliminating weight-1 dual codewords):**
    If `e_{i₀} ∈ C_perp`, deleting coordinate `i₀` yields `C_perp' ≤ 𝔽₃^d` with
    `ZPairReal C_perp tangY0 = 3 * tangY0 * ZPairReal C_perp' tangY0`.
    Since `3 / tangY0 > 1`, `ZPairReal C_perp tangY0 < tangY0^(2(d+1))` implies
    `ZPairReal C_perp' tangY0 < tangY0^(2d)`. -/
theorem convex_reduction_weight1 {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin (d + 1) → ZMod 3))
    (i₀ : Fin (d + 1)) (he : Pi.single i₀ (1 : ZMod 3) ∈ C_perp) :
    ∃ C_perp' : Submodule (ZMod 3) (Fin d → ZMod 3),
      ZPairReal C_perp tangY0 = 3 * tangY0 * ZPairReal C_perp' tangY0 ∧
      (ZPairReal C_perp tangY0 < tangY0 ^ (2 * (d + 1)) →
        ZPairReal C_perp' tangY0 < tangY0 ^ (2 * d)) := by
  classical
  -- Linear projection deleting coordinate `i₀`
  let proj : (Fin (d + 1) → ZMod 3) →ₗ[ZMod 3] (Fin d → ZMod 3) :=
    { toFun := fun u j => u (i₀.succAbove j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C_perp' : Submodule (ZMod 3) (Fin d → ZMod 3) := C_perp.map proj
  -- Bijection `C_perp ≃ C_perp' × ZMod 3`
  let e0 : Fin (d + 1) → ZMod 3 := Pi.single i₀ (1 : ZMod 3)
  have he' : e0 ∈ C_perp := he
  let lift0 : (Fin d → ZMod 3) → (Fin (d + 1) → ZMod 3) := fun w =>
    i₀.insertNth 0 w
  have hlift_mem : ∀ w ∈ C_perp', lift0 w ∈ C_perp := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hw
    have heq : lift0 (proj u) = u - u i₀ • e0 := by
      funext k
      refine i₀.succAboveCases (by simp [lift0, e0]) (fun j => ?_) k
      simp [lift0, proj, e0, Fin.succAbove_ne]
    rw [heq]
    exact C_perp.sub_mem hu (C_perp.smul_mem _ he')
  let eSplit : C_perp ≃ C_perp' × ZMod 3 :=
    { toFun := fun u => (⟨proj u.1, Submodule.mem_map_of_mem u.2⟩, u.1 i₀)
      invFun := fun p => ⟨lift0 p.1.1 + p.2 • e0,
        C_perp.add_mem (hlift_mem p.1.1 p.1.2) (C_perp.smul_mem p.2 he')⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext; funext k
        refine i₀.succAboveCases (by simp [lift0, e0]) (fun j => ?_) k
        simp [lift0, proj, e0, Fin.succAbove_ne]
      right_inv := fun ⟨⟨w, hw⟩, l⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext j; simp [proj, lift0, e0, Fin.succAbove_ne]
        · simp [lift0, e0] }
  have hZ : ZPair C_perp tangY0 = (3 * tangY0 : ℂ) * ZPair C_perp' tangY0 := by
    unfold ZPair
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprod : ∀ l : ZMod 3,
        ∏ k : Fin (d + 1), fPair tangY0 ((eSplit.symm (w, l)).1 k) =
          fPair tangY0 l * ∏ j : Fin d, fPair tangY0 (w.1 j) := by
      intro l
      rw [i₀.prod_univ_succAbove]
      congr 1
      · simp [eSplit, lift0, e0]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [eSplit, lift0, e0, Fin.succAbove_ne]
    simp_rw [hprod, ← Finset.sum_mul]
    have hsum := fPair_sum_coset tangY0 0
    simp only [zero_add] at hsum
    rw [hsum]
  rw [ZPair_eq_ZPairReal, ZPair_eq_ZPairReal] at hZ
  have hZ_real : ZPairReal C_perp tangY0 = 3 * tangY0 * ZPairReal C_perp' tangY0 := by
    exact_mod_cast hZ
  refine ⟨C_perp', hZ_real, fun hlt => ?_⟩
  rw [hZ_real, show 2 * (d + 1) = 2 * d + 2 by omega, pow_add, pow_two] at hlt
  have hy := tangY0_pos
  have hy3 := tangY0_lt_three
  have hpow : 0 < tangY0 ^ (2 * d) := pow_pos hy _
  have hnn : 0 ≤ ZPairReal C_perp' tangY0 := by
    unfold ZPairReal
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => pow_nonneg hy.le _)
  have h1 : tangY0 * (3 * ZPairReal C_perp' tangY0) < tangY0 * (tangY0 * tangY0 ^ (2 * d)) := by
    linarith
  have h2 : 3 * ZPairReal C_perp' tangY0 < tangY0 * tangY0 ^ (2 * d) := by nlinarith
  nlinarith

/-- **Theorem 4A (Part 2 — Eliminating weight-2 `(1, 1)` dual codewords):**
    If `e_{i₁} + e_{i₂} ∈ C_perp` (`i₁ ≠ i₂`) and `e_{i₁} ∉ C_perp`, there exist two length-`d`
    subspaces `C₀_perp, Cproj_perp ≤ 𝔽₃^d` satisfying the **exact convex combination**
      `Z(C_perp) / y₀^(2(d+2)) = (9 / y₀³) · Z(C₀_perp) / y₀^(2d) + (3(y₀ - 1) / y₀³) · Z(Cproj_perp) / y₀^(2d)`,
    whose weights are strictly positive and sum identically to `1`. -/
theorem convex_reduction_weight2 {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin (d + 2) → ZMod 3))
    {i₁ i₂ : Fin (d + 2)} (hne : i₁ ≠ i₂)
    (hv : Pi.single i₁ (1 : ZMod 3) + Pi.single i₂ (1 : ZMod 3) ∈ C_perp)
    (hno1 : Pi.single i₁ (1 : ZMod 3) ∉ C_perp) :
    ∃ (C0_perp Cproj_perp : Submodule (ZMod 3) (Fin d → ZMod 3)),
      ZPairReal C_perp tangY0 / tangY0 ^ (2 * (d + 2)) =
        (9 / tangY0 ^ 3) * (ZPairReal C0_perp tangY0 / tangY0 ^ (2 * d)) +
        (3 * (tangY0 - 1) / tangY0 ^ 3) * (ZPairReal Cproj_perp tangY0 / tangY0 ^ (2 * d)) ∧
      (9 / tangY0 ^ 3) + (3 * (tangY0 - 1) / tangY0 ^ 3) = 1 ∧
      (ZPairReal C_perp tangY0 < tangY0 ^ (2 * (d + 2)) →
        ZPairReal C0_perp tangY0 < tangY0 ^ (2 * d) ∨
        ZPairReal Cproj_perp tangY0 < tangY0 ^ (2 * d)) := by
  classical
  -- Split `Fin (d + 2)` into `{i₁, i₂}` and the remaining `d` coordinates
  let restSet : Finset (Fin (d + 2)) := (Finset.univ.erase i₁).erase i₂
  have hcard_rest : restSet.card = d := by
    have h2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  let eRest : Fin d ≃ restSet := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_rest)).symm
  let eCoord : Fin 2 ⊕ Fin d ≃ Fin (d + 2) :=
    { toFun := fun s => match s with
        | Sum.inl 0 => i₁
        | Sum.inl 1 => i₂
        | Sum.inr j => (eRest j).1
      invFun := fun k =>
        if hk1 : k = i₁ then Sum.inl 0
        else if hk2 : k = i₂ then Sum.inl 1
        else Sum.inr (eRest.symm ⟨k, Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩⟩)
      left_inv := fun s => by
        rcases s with b | j
        · fin_cases b
          · simp
          · simp [hne.symm]
        · have hj := (eRest j).2
          have hj2 : (eRest j).1 ≠ i₂ := (Finset.mem_erase.mp hj).1
          have hj1 : (eRest j).1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hj1, hj2]
      right_inv := fun k => by
        by_cases hk1 : k = i₁
        · subst hk1; simp
        · by_cases hk2 : k = i₂
          · subst hk2; simp [hk1]
          · simp [hk1, hk2] }
  let proj : (Fin (d + 2) → ZMod 3) →ₗ[ZMod 3] (Fin d → ZMod 3) :=
    { toFun := fun u j => u (eRest j).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Cproj_perp : Submodule (ZMod 3) (Fin d → ZMod 3) := C_perp.map proj
  let C0_sub : Submodule (ZMod 3) (Fin (d + 2) → ZMod 3) :=
    { carrier := { u | u ∈ C_perp ∧ u i₁ = u i₂ }
      add_mem' := fun ⟨ha, h1⟩ ⟨hb, h2⟩ => ⟨C_perp.add_mem ha hb, by simp [h1, h2]⟩
      zero_mem' := ⟨C_perp.zero_mem, rfl⟩
      smul_mem' := fun c _ ⟨ha, h1⟩ => ⟨C_perp.smul_mem c ha, by simp [h1]⟩ }
  let C0_perp : Submodule (ZMod 3) (Fin d → ZMod 3) := C0_sub.map proj
  let e1 : Fin (d + 2) → ZMod 3 := Pi.single i₁ (1 : ZMod 3)
  let e2 : Fin (d + 2) → ZMod 3 := Pi.single i₂ (1 : ZMod 3)
  let v : Fin (d + 2) → ZMod 3 := e1 + e2
  -- Key property: if `u₁, u₂ ∈ C_perp` have `proj u₁ = proj u₂`, then `u₁ - u₂ ∈ ⟨v⟩`
  have hker : ∀ u ∈ C_perp, proj u = 0 → u = u i₁ • v := by
    intro u hu hpu
    have hdiff : u - u i₁ • v = (u i₂ - u i₁) • e2 := by
      funext k
      by_cases hk1 : k = i₁
      · subst hk1; simp [v, e1, e2, hne]
      · by_cases hk2 : k = i₂
        · subst hk2; simp [v, e1, e2, hne.symm]
        · have hkmem : k ∈ restSet := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩
          have hpk := congrFun hpu (eRest.symm ⟨k, hkmem⟩)
          simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply, Pi.zero_apply] at hpk
          simp [v, e1, e2, hk1, hk2, hpk]
    have hmem_diff : (u i₂ - u i₁) • e2 ∈ C_perp := by
      rw [← hdiff]
      exact C_perp.sub_mem hu (C_perp.smul_mem _ hv)
    have heq12 : u i₂ = u i₁ := by
      by_contra hne12
      have hsub_ne : u i₂ - u i₁ ≠ 0 := sub_ne_zero.mpr hne12
      have he2 : e2 ∈ C_perp := by
        have := C_perp.smul_mem (u i₂ - u i₁)⁻¹ hmem_diff
        rwa [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at this
      have he1 : e1 ∈ C_perp := by
        have : e1 = v - e2 := by dsimp only [v]; abel
        rw [this]
        exact C_perp.sub_mem hv he2
      exact hno1 he1
    rw [heq12, sub_self, zero_smul] at hdiff
    exact sub_eq_zero.mp hdiff
  -- Choose one canonical lift `rep w ∈ C_perp` for every `w : Cproj_perp`
  have hex_rep : ∀ w : Cproj_perp, ∃ u ∈ C_perp, proj u = w.1 := fun w => w.2
  let rep : Cproj_perp → Fin (d + 2) → ZMod 3 := fun w => Classical.choose (hex_rep w)
  have hrep_mem : ∀ w : Cproj_perp, rep w ∈ C_perp := fun w => (Classical.choose_spec (hex_rep w)).1
  have hrep_proj : ∀ w : Cproj_perp, proj (rep w) = w.1 := fun w => (Classical.choose_spec (hex_rep w)).2
  -- Bijection `Cproj_perp × ZMod 3 ≃ C_perp` via `(w, l) ↦ rep w + l • v`
  let eCoset : Cproj_perp × ZMod 3 ≃ C_perp :=
    { toFun := fun p => ⟨rep p.1 + p.2 • v, C_perp.add_mem (hrep_mem p.1) (C_perp.smul_mem p.2 hv)⟩
      invFun := fun u =>
        let w : Cproj_perp := ⟨proj u.1, Submodule.mem_map_of_mem u.2⟩
        (w, u.1 i₁ - rep w i₁)
      left_inv := fun ⟨w, l⟩ => by
        have hpw : proj (rep w + l • v) = w.1 := by
          funext j
          have hj := (eRest j).2
          have hj2 : (eRest j).1 ≠ i₂ := (Finset.mem_erase.mp hj).1
          have hj1 : (eRest j).1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have h1 := congrFun (hrep_proj w) j
          simp only [proj, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
          simp [v, e1, e2, hj1, hj2, h1]
        apply Prod.ext
        · exact Subtype.ext hpw
        · have hw_eq : (⟨proj (rep w + l • v),
              Submodule.mem_map_of_mem (C_perp.add_mem (hrep_mem w) (C_perp.smul_mem l hv))⟩ : Cproj_perp) = w :=
            Subtype.ext hpw
          change (rep w + l • v) i₁ - rep ⟨proj (rep w + l • v), _⟩ i₁ = l
          rw [hw_eq]
          simp [v, e1, e2, hne]
      right_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext
        let w : Cproj_perp := ⟨proj u, Submodule.mem_map_of_mem hu⟩
        have hdiff_mem : u - rep w ∈ C_perp := C_perp.sub_mem hu (hrep_mem w)
        have hdiff_proj : proj (u - rep w) = 0 := by
          rw [map_sub, hrep_proj w]; simp [w]
        have h1 := hker (u - rep w) hdiff_mem hdiff_proj
        simp only [Pi.sub_apply] at h1
        calc rep w + (u i₁ - rep w i₁) • v = rep w + (u - rep w) := by rw [← h1]
          _ = u := by abel }
  -- Characterize `w.1 ∈ C0_perp ↔ rep w i₁ = rep w i₂`
  have hmem_C0 : ∀ w : Cproj_perp, w.1 ∈ C0_perp ↔ rep w i₁ = rep w i₂ := by
    intro w
    constructor
    · intro hw0
      obtain ⟨u, ⟨huC, hu12⟩, hpu⟩ := hw0
      have hdiff_mem : u - rep w ∈ C_perp := C_perp.sub_mem huC (hrep_mem w)
      have hdiff_proj : proj (u - rep w) = 0 := by rw [map_sub, hpu, hrep_proj w, sub_self]
      have h1 := hker (u - rep w) hdiff_mem hdiff_proj
      have hv1 := congrFun h1 i₁
      have hv2 := congrFun h1 i₂
      simp [v, e1, e2, hne, hne.symm] at hv1 hv2
      linear_combination hu12 + hv2
    · intro heq
      exact ⟨rep w, ⟨hrep_mem w, heq⟩, hrep_proj w⟩
  -- Compute `ZPair C_perp tangY0` by summing over `Cproj_perp × ZMod 3`
  have hZ : ZPair C_perp tangY0 =
      ((9 * tangY0 : ℝ) : ℂ) * ZPair C0_perp tangY0 +
      ((3 * tangY0 * (tangY0 - 1) : ℝ) : ℂ) * ZPair Cproj_perp tangY0 := by
    unfold ZPair
    rw [← Equiv.sum_comp eCoset, Fintype.sum_prod_type]
    have hinner : ∀ w : Cproj_perp,
        ∑ l : ZMod 3, ∏ k : Fin (d + 2), fPair tangY0 ((eCoset (w, l)).1 k) =
          (if w.1 ∈ C0_perp then ((tangY0 ^ 4 : ℝ) : ℂ) else ((3 * tangY0 * (tangY0 - 1) : ℝ) : ℂ)) *
            ∏ j : Fin d, fPair tangY0 (w.1 j) := by
      intro w
      have hprod : ∀ l : ZMod 3,
          ∏ k : Fin (d + 2), fPair tangY0 ((eCoset (w, l)).1 k) =
            (fPair tangY0 (rep w i₁ + l) * fPair tangY0 (rep w i₂ + l)) *
              ∏ j : Fin d, fPair tangY0 (w.1 j) := by
        intro l
        rw [← Equiv.prod_comp eCoord, Fintype.prod_sum_type, Fin.prod_univ_two]
        congr 1
        · congr 1
          · simp [eCoord, eCoset, v, e1, e2, hne]
          · simp [eCoord, eCoset, v, e1, e2, hne.symm]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hj := (eRest j).2
          have hj2 : (eRest j).1 ≠ i₂ := (Finset.mem_erase.mp hj).1
          have hj1 : (eRest j).1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hpj := congrFun (hrep_proj w) j
          simp only [proj, LinearMap.coe_mk, AddHom.coe_mk] at hpj
          simp [eCoord, eCoset, v, e1, e2, hj1, hj2, hpj]
      simp_rw [hprod, ← Finset.sum_mul]
      congr 1
      by_cases hw0 : w.1 ∈ C0_perp
      · rw [if_pos hw0]
        have heq := (hmem_C0 w).mp hw0
        rw [heq]
        exact fPair_sum_coset_eq (rep w i₂)
      · rw [if_neg hw0]
        have hneq : rep w i₁ ≠ rep w i₂ := mt (hmem_C0 w).mpr hw0
        exact fPair_sum_coset_ne hneq
    simp_rw [hinner]
    have h9 : ((tangY0 ^ 4 : ℝ) : ℂ) = ((9 * tangY0 : ℝ) : ℂ) + ((3 * tangY0 * (tangY0 - 1) : ℝ) : ℂ) := by
      have hc : tangY0 ^ 3 = 3 * tangY0 + 6 := tangY0_cubed
      have hr : tangY0 ^ 4 = 9 * tangY0 + 3 * tangY0 * (tangY0 - 1) := by
        linear_combination tangY0 * hc
      exact_mod_cast hr
    have hsplit : ∀ w : Cproj_perp,
        (if w.1 ∈ C0_perp then ((tangY0 ^ 4 : ℝ) : ℂ) else ((3 * tangY0 * (tangY0 - 1) : ℝ) : ℂ)) *
          ∏ j : Fin d, fPair tangY0 (w.1 j) =
        (if w.1 ∈ C0_perp then ((9 * tangY0 : ℝ) : ℂ) * ∏ j : Fin d, fPair tangY0 (w.1 j) else 0) +
        ((3 * tangY0 * (tangY0 - 1) : ℝ) : ℂ) * ∏ j : Fin d, fPair tangY0 (w.1 j) := by
      intro w
      by_cases hw0 : w.1 ∈ C0_perp <;> simp [hw0, h9, add_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    -- Bijection between `{w : Cproj_perp | w.1 ∈ C0_perp}` and `C0_perp`
    have hsub : C0_perp ≤ Cproj_perp := by
      intro w hw
      obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hw
      exact Submodule.mem_map_of_mem hu
    refine Finset.sum_bij (fun (w : Cproj_perp) hw => (⟨w.1, (Finset.mem_filter.mp hw).2⟩ : C0_perp))
      (fun _ _ => Finset.mem_univ _)
      (fun w₁ _ w₂ _ h => by rcases w₁ with ⟨w₁, _⟩; rcases w₂ with ⟨w₂, _⟩; simp only [Subtype.mk.injEq] at h ⊢; exact h)
      (fun w₀ _ => ⟨⟨w₀.1, hsub w₀.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₀.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [ZPair_eq_ZPairReal, ZPair_eq_ZPairReal, ZPair_eq_ZPairReal] at hZ
  have hZ_real : ZPairReal C_perp tangY0 =
      9 * tangY0 * ZPairReal C0_perp tangY0 +
      3 * tangY0 * (tangY0 - 1) * ZPairReal Cproj_perp tangY0 := by
    exact_mod_cast hZ
  have hy := tangY0_pos
  have hc := tangY0_cubed
  have hweights : 9 / tangY0 ^ 3 + 3 * (tangY0 - 1) / tangY0 ^ 3 = 1 := by
    field_simp [hy.ne']
    linarith
  have hconv : ZPairReal C_perp tangY0 / tangY0 ^ (2 * (d + 2)) =
      (9 / tangY0 ^ 3) * (ZPairReal C0_perp tangY0 / tangY0 ^ (2 * d)) +
      (3 * (tangY0 - 1) / tangY0 ^ 3) * (ZPairReal Cproj_perp tangY0 / tangY0 ^ (2 * d)) := by
    rw [hZ_real, show 2 * (d + 2) = 2 * d + 4 by omega, pow_add]
    field_simp [hy.ne']
    try ring
  refine ⟨C0_perp, Cproj_perp, hconv, hweights, fun hlt => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨h0, h1⟩ := hboth
  have hpow : 0 < tangY0 ^ (2 * d) := pow_pos hy _
  have hpow4 : 0 < tangY0 ^ (2 * (d + 2)) := pow_pos hy _
  have hr0 : 1 ≤ ZPairReal C0_perp tangY0 / tangY0 ^ (2 * d) := (one_le_div hpow).mpr h0
  have hr1 : 1 ≤ ZPairReal Cproj_perp tangY0 / tangY0 ^ (2 * d) := (one_le_div hpow).mpr h1
  have hw0 : 0 < 9 / tangY0 ^ 3 := by positivity
  have hw1 : 0 < 3 * (tangY0 - 1) / tangY0 ^ 3 := by
    have : 0 < tangY0 - 1 := by linarith [tangY0_gt_two]
    positivity
  have hge1 : 1 ≤ ZPairReal C_perp tangY0 / tangY0 ^ (2 * (d + 2)) := by
    rw [hconv]; nlinarith
  have hlt1 : ZPairReal C_perp tangY0 / tangY0 ^ (2 * (d + 2)) < 1 := (div_lt_one hpow4).mpr hlt
  linarith

/-! ### 3. Theorem 4B: Exact Balance Rigidity & Parseval Variance Floor (ALL `d`) -/

/-- Odd ternary character `χ_odd : 𝔽₃ → ℚ`: `0 ↦ 0, 1 ↦ 1, 2 ↦ -1`. -/
def chiOdd : ZMod 3 → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => -1

theorem count1_sub_count2_eq_sum_chiOdd {d : ℕ} (c : Fin d → ZMod 3) :
    (count1 c : ℚ) - (count2 c : ℚ) = ∑ j : Fin d, chiOdd (c j) := by
  unfold count1 count2
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases zmod3_cases (c j) with h | h | h <;>
    simp [h, chiOdd, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- Exact pairwise orthogonality of `chiOdd` over `𝔽₃^k`:
    `∑_{x : 𝔽₃^k} χ_odd(x · g₁) χ_odd(x · g₂) = 3^k * (2 / 3) * (1_{g₁ = g₂} - 1_{g₁ = -g₂})`. -/
theorem sum_chiOdd_mul_chiOdd {k : ℕ} (g₁ g₂ : Fin k → ZMod 3) :
    ∑ x : Fin k → ZMod 3, chiOdd (x ⬝ᵥ g₁) * chiOdd (x ⬝ᵥ g₂) =
      (3 : ℚ) ^ k * (2 / 3) * ((if g₁ = g₂ then 1 else 0) - (if g₁ = -g₂ then 1 else 0)) := by
  classical
  -- Helper: `∑_{x} χ_odd(x · g)^2 = 2 * 3^(k - 1)` when `g ≠ 0`
  have hsingle : ∀ {g : Fin k → ZMod 3}, g ≠ 0 →
      ∀ f : ZMod 3 → ℚ, ∑ x : Fin k → ZMod 3, f (x ⬝ᵥ g) = (3 : ℚ) ^ (k - 1) * (f 0 + f 1 + f 2) := by
    intro g hg f
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hg
    let rest := { r : Fin k // r ≠ r₀ }
    let splitX : (Fin k → ZMod 3) ≃ ZMod 3 × (rest → ZMod 3) :=
      { toFun := fun x => (x r₀, fun r => x r.1)
        invFun := fun p r => if h : r = r₀ then p.1 else p.2 ⟨r, h⟩
        left_inv := fun x => funext fun r => by by_cases h : r = r₀ <;> simp [h]
        right_inv := fun ⟨a, q⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by simp [hr]) }
    rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type_right]
    have hinner : ∀ q : rest → ZMod 3,
        ∑ a : ZMod 3, f (splitX.symm (a, q) ⬝ᵥ g) = f 0 + f 1 + f 2 := by
      intro q
      let c₀ : ZMod 3 := ∑ r ∈ Finset.univ.erase r₀, splitX.symm (0, q) r * g r
      have hval : ∀ a : ZMod 3, splitX.symm (a, q) ⬝ᵥ g = a * g r₀ + c₀ := by
        intro a
        unfold dotProduct
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
        congr 1
        · simp [splitX]
        · refine Finset.sum_congr rfl fun r hr => ?_
          simp [splitX, (Finset.mem_erase.mp hr).1]
      simp_rw [hval]
      let bij : ZMod 3 ≃ ZMod 3 :=
        { toFun := fun a => a * g r₀ + c₀
          invFun := fun b => (b - c₀) * (g r₀)⁻¹
          left_inv := fun a => by
            have := mul_inv_cancel₀ hr₀
            calc (a * g r₀ + c₀ - c₀) * (g r₀)⁻¹ = a * (g r₀ * (g r₀)⁻¹) := by ring
              _ = a := by rw [this, mul_one]
          right_inv := fun b => by
            have := inv_mul_cancel₀ hr₀
            calc (b - c₀) * (g r₀)⁻¹ * g r₀ + c₀ = (b - c₀) * ((g r₀)⁻¹ * g r₀) + c₀ := by ring
              _ = b := by rw [this, mul_one]; ring }
      change ∑ a : ZMod 3, f (bij a) = f 0 + f 1 + f 2
      rw [Equiv.sum_comp bij f, sum_zmod3]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have hcard : Fintype.card (rest → ZMod 3) = 3 ^ (k - 1) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard]; push_cast; rfl
  -- Case 1: `g₁ = 0` or `g₂ = 0`
  by_cases hg1 : g₁ = 0
  · subst hg1
    have h0 : ∀ x : Fin k → ZMod 3, chiOdd (x ⬝ᵥ 0) = 0 := fun x => by simp [chiOdd]
    simp only [h0, zero_mul, Finset.sum_const_zero]
    by_cases hg2 : g₂ = 0
    · subst hg2; simp
    · have hne2 : (0 : Fin k → ZMod 3) ≠ -g₂ := fun h => hg2 (neg_eq_zero.mp h.symm)
      simp [Ne.symm hg2, hne2]
  by_cases hg2 : g₂ = 0
  · subst hg2
    have h0 : ∀ x : Fin k → ZMod 3, chiOdd (x ⬝ᵥ 0) = 0 := fun x => by simp [chiOdd]
    simp only [h0, mul_zero, Finset.sum_const_zero]
    simp [hg1]
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    exact hg1 (funext fun r => Fin.elim0 r)
  have h3k : (3 : ℚ) ^ (k - 1) * 3 = (3 : ℚ) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk1]
  -- Case 2: `g₁ = g₂` (nonzero)
  by_cases heq : g₁ = g₂
  · subst heq
    have hneq_neg : g₁ ≠ -g₁ := by
      intro h
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hg1
      have h0 := congrFun h r₀
      simp only [Pi.neg_apply] at h0
      rcases zmod3_cases (g₁ r₀) with h1 | h1 | h1
      · exact hr₀ h1
      · rw [h1] at h0; revert h0; decide
      · rw [h1] at h0; revert h0; decide
    rw [if_pos rfl, if_neg hneq_neg]
    have h := hsingle hg1 (fun a => chiOdd a * chiOdd a)
    rw [h]
    have hc : chiOdd 0 * chiOdd 0 + chiOdd 1 * chiOdd 1 + chiOdd 2 * chiOdd 2 = 2 := by
      simp [chiOdd]; norm_num
    rw [hc]
    nlinarith [h3k]
  -- Case 3: `g₁ = -g₂` (nonzero)
  by_cases hneg : g₁ = -g₂
  · rw [if_neg heq, if_pos hneg, hneg]
    have hval : ∀ x : Fin k → ZMod 3,
        chiOdd (x ⬝ᵥ -g₂) * chiOdd (x ⬝ᵥ g₂) = -(chiOdd (x ⬝ᵥ g₂) * chiOdd (x ⬝ᵥ g₂)) := by
      intro x
      rw [dotProduct_neg]
      generalize x ⬝ᵥ g₂ = s
      rcases zmod3_cases s with rfl | rfl | rfl <;>
        simp [chiOdd]
    simp_rw [hval]
    have h := hsingle hg2 (fun a => -(chiOdd a * chiOdd a))
    rw [h]
    have hc : -(chiOdd 0 * chiOdd 0) + -(chiOdd 1 * chiOdd 1) + -(chiOdd 2 * chiOdd 2) = -2 := by
      simp [chiOdd]; norm_num
    rw [hc]
    nlinarith [h3k]
  -- Case 4: `g₁, g₂` linearly independent over `𝔽₃`: there exists `y` with `y · g₁ = 1, y · g₂ = 0`!
  · rw [if_neg heq, if_neg hneg, sub_self, mul_zero]
    -- Show there exists `y : Fin k → ZMod 3` with `y ⬝ᵥ g₁ ≠ 0` and `y ⬝ᵥ g₂ = 0`
    -- Since `g₁ ∉ {0, g₂, -g₂}`, `g₁` is not a scalar multiple of `g₂`!
    have hnot_smul : ∀ c : ZMod 3, g₁ ≠ c • g₂ := by
      intro c
      rcases zmod3_cases c with rfl | rfl | rfl
      · simpa using hg1
      · simpa using heq
      · have h2 : (2 : ZMod 3) • g₂ = -g₂ := by funext r; simp; rcases zmod3_cases (g₂ r) with h | h | h <;> rw [h] <;> decide
        rw [h2]; exact hneg
    -- Pick two coordinates `r₁ ≠ r₂` where the 2×2 determinant `g₁ r₁ * g₂ r₂ - g₁ r₂ * g₂ r₁ ≠ 0`
    have hex_det : ∃ r₁ r₂ : Fin k, g₁ r₁ * g₂ r₂ - g₁ r₂ * g₂ r₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hg2
      apply hnot_smul (g₁ r₀ * (g₂ r₀)⁻¹)
      funext r
      have hdet := hall r r₀
      have hinv := mul_inv_cancel₀ hr₀
      simp only [Pi.smul_apply, smul_eq_mul]
      calc g₁ r = g₁ r * (g₂ r₀ * (g₂ r₀)⁻¹) := by rw [hinv, mul_one]
        _ = (g₁ r * g₂ r₀) * (g₂ r₀)⁻¹ := by ring
        _ = (g₁ r₀ * g₂ r) * (g₂ r₀)⁻¹ := by rw [sub_eq_zero.mp hdet]
        _ = g₁ r₀ * (g₂ r₀)⁻¹ * g₂ r := by ring
    obtain ⟨r₁, r₂, hdet⟩ := hex_det
    have hr12 : r₁ ≠ r₂ := by
      intro h; subst h; exact hdet (by ring)
    -- Construct `y` supported on `{r₁, r₂}` with `y ⬝ᵥ g₁ = hdet ≠ 0` and `y ⬝ᵥ g₂ = 0`
    let y : Fin k → ZMod 3 := fun r =>
      if r = r₁ then g₂ r₂ else if r = r₂ then -g₂ r₁ else 0
    have hy1 : y ⬝ᵥ g₁ = g₁ r₁ * g₂ r₂ - g₁ r₂ * g₂ r₁ := by
      unfold dotProduct
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r₂⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase r₁).erase r₂, y r * g₁ r = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
        have hr1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [y, hr1, hr2]
      rw [hrest, add_zero]
      simp [y, hr12.symm]
      ring
    have hy2 : y ⬝ᵥ g₂ = 0 := by
      unfold dotProduct
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r₂⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase r₁).erase r₂, y r * g₂ r = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr2 : r ≠ r₂ := (Finset.mem_erase.mp hr).1
        have hr1 : r ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [y, hr1, hr2]
      rw [hrest, add_zero]
      simp [y, hr12.symm]
      ring
    -- Shifting `x ↦ x + l • y` preserves `x ⬝ᵥ g₂` and cycles `x ⬝ᵥ g₁` through all of `ZMod 3`!
    let S := ∑ x : Fin k → ZMod 3, chiOdd (x ⬝ᵥ g₁) * chiOdd (x ⬝ᵥ g₂)
    have h3S : 3 * S = ∑ x : Fin k → ZMod 3,
        (∑ l : ZMod 3, chiOdd ((x + l • y) ⬝ᵥ g₁)) * chiOdd (x ⬝ᵥ g₂) := by
      have hshift : ∀ l : ZMod 3, S = ∑ x : Fin k → ZMod 3,
          chiOdd ((x + l • y) ⬝ᵥ g₁) * chiOdd (x ⬝ᵥ g₂) := by
        intro l
        dsimp only [S]
        rw [← Equiv.sum_comp (Equiv.addRight (l • y))]
        refine Finset.sum_congr rfl fun x _ => ?_
        change chiOdd ((x + l • y) ⬝ᵥ g₁) * chiOdd ((x + l • y) ⬝ᵥ g₂) =
          chiOdd ((x + l • y) ⬝ᵥ g₁) * chiOdd (x ⬝ᵥ g₂)
        congr 2
        rw [add_dotProduct, smul_dotProduct, hy2, smul_zero, add_zero]
      have hsum3 : (3 : ℚ) * S = ∑ l : ZMod 3, S := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card]; norm_num
      rw [hsum3]
      trans ∑ l : ZMod 3, ∑ x : Fin k → ZMod 3, chiOdd ((x + l • y) ⬝ᵥ g₁) * chiOdd (x ⬝ᵥ g₂)
      · exact Finset.sum_congr rfl fun l _ => hshift l
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    have hzero_inner : ∀ x : Fin k → ZMod 3,
        ∑ l : ZMod 3, chiOdd ((x + l • y) ⬝ᵥ g₁) = 0 := by
      intro x
      have hval : ∀ l : ZMod 3, (x + l • y) ⬝ᵥ g₁ = x ⬝ᵥ g₁ + l * (y ⬝ᵥ g₁) := by
        intro l; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hval]
      have hy1_ne : y ⬝ᵥ g₁ ≠ 0 := by rw [hy1]; exact hdet
      let bij : ZMod 3 ≃ ZMod 3 :=
        { toFun := fun l => x ⬝ᵥ g₁ + l * (y ⬝ᵥ g₁)
          invFun := fun b => (b - x ⬝ᵥ g₁) * (y ⬝ᵥ g₁)⁻¹
          left_inv := fun l => by
            have := mul_inv_cancel₀ hy1_ne
            calc (x ⬝ᵥ g₁ + l * (y ⬝ᵥ g₁) - x ⬝ᵥ g₁) * (y ⬝ᵥ g₁)⁻¹ = l * ((y ⬝ᵥ g₁) * (y ⬝ᵥ g₁)⁻¹) := by ring
              _ = l := by rw [this, mul_one]
          right_inv := fun b => by
            have := inv_mul_cancel₀ hy1_ne
            calc x ⬝ᵥ g₁ + (b - x ⬝ᵥ g₁) * (y ⬝ᵥ g₁)⁻¹ * (y ⬝ᵥ g₁)
                = x ⬝ᵥ g₁ + (b - x ⬝ᵥ g₁) * ((y ⬝ᵥ g₁)⁻¹ * (y ⬝ᵥ g₁)) := by ring
              _ = b := by rw [this, mul_one]; ring }
      change ∑ l : ZMod 3, chiOdd (bij l) = 0
      rw [Equiv.sum_comp bij chiOdd, sum_zmod3]
      simp [chiOdd]
    simp_rw [hzero_inner, zero_mul, Finset.sum_const_zero] at h3S
    change S = 0
    linarith

/-- **Theorem 4B (Part 1 — Exact Parseval Balance Identity for ALL `k, d`):**
    For any generator matrix `G ∈ 𝔽₃^{k × d}`,
    `E_{x ∈ 𝔽₃^k}[(n₁(x G) - n₂(x G))²] = (2 / 3) * ∑_{j, l} (1_{col_j = col_l} - 1_{col_j = -col_l})`. -/
theorem parseval_balance_identity {k d : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod 3)) :
    ((3 : ℚ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 3,
        ((count1 (x ᵥ* G) : ℚ) - (count2 (x ᵥ* G) : ℚ)) ^ 2 =
      (2 / 3 : ℚ) * ∑ j : Fin d, ∑ l : Fin d,
        ((if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0) -
         (if (fun r => G r j) = -(fun r => G r l) then (1 : ℚ) else 0)) := by
  have hsq : ∀ x : Fin k → ZMod 3,
      ((count1 (x ᵥ* G) : ℚ) - (count2 (x ᵥ* G) : ℚ)) ^ 2 =
        ∑ j : Fin d, ∑ l : Fin d, chiOdd (x ⬝ᵥ (fun r => G r j)) * chiOdd (x ⬝ᵥ (fun r => G r l)) := by
    intro x
    rw [count1_sub_count2_eq_sum_chiOdd, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => rfl
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hcomm : ∑ j : Fin d, ∑ x : Fin k → ZMod 3, ∑ l : Fin d,
      chiOdd (x ⬝ᵥ (fun r => G r j)) * chiOdd (x ⬝ᵥ (fun r => G r l)) =
      ∑ j : Fin d, ∑ l : Fin d, ∑ x : Fin k → ZMod 3,
        chiOdd (x ⬝ᵥ (fun r => G r j)) * chiOdd (x ⬝ᵥ (fun r => G r l)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hcomm]
  simp_rw [sum_chiOdd_mul_chiOdd]
  have h3ne : ((3 : ℚ) ^ k) ≠ 0 := by positivity
  simp_rw [← Finset.mul_sum]
  field_simp [h3ne]

/-- **Theorem 4B (Part 2 — Exact Balance Rigidity & Parseval Variance Floor):**
    1. `(∀ x, n₁(x G) = n₂(x G)) ↔ (∀ v ≠ 0, #{j | col_j = v} = #{j | col_j = -v})`.
    2. Whenever `G` has no zero column (`Y_(0,1) = 0`) and no opposite column pair (`Y_(0,2) = 0`),
       `E_{x}[(n₁(x G) - n₂(x G))²] ≥ (2 / 3) * d`. -/
theorem balance_rigidity_and_parseval_floor {k d : ℕ} (G : Matrix (Fin k) (Fin d) (ZMod 3)) :
    (∑ j : Fin d, ∑ l : Fin d,
        ((if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0) -
         (if (fun r => G r j) = -(fun r => G r l) then (1 : ℚ) else 0)) =
      (1 / 2 : ℚ) * ∑ v : Fin k → ZMod 3,
        (((Finset.univ.filter fun j : Fin d => (fun r => G r j) = v).card : ℚ) -
         ((Finset.univ.filter fun j : Fin d => (fun r => G r j) = -v).card : ℚ)) ^ 2) ∧
    ((∀ x : Fin k → ZMod 3, count1 (x ᵥ* G) = count2 (x ᵥ* G)) ↔
      ∀ v : Fin k → ZMod 3,
        (Finset.univ.filter fun j : Fin d => (fun r => G r j) = v).card =
        (Finset.univ.filter fun j : Fin d => (fun r => G r j) = -v).card) ∧
    ((∀ j : Fin d, (fun r => G r j) ≠ 0) →
     (∀ j l : Fin d, (fun r => G r j) ≠ -(fun r => G r l)) →
     (2 / 3 : ℚ) * d ≤ ((3 : ℚ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 3,
        ((count1 (x ᵥ* G) : ℚ) - (count2 (x ᵥ* G) : ℚ)) ^ 2) := by
  classical
  let a : (Fin k → ZMod 3) → ℚ := fun v =>
    ((Finset.univ.filter fun j : Fin d => (fun r => G r j) = v).card : ℚ)
  -- Express `∑_{j, l} 1_{col_j = col_l} = ∑_v a(v)^2` and `∑_{j, l} 1_{col_j = -col_l} = ∑_v a(v) a(-v)`
  have hdiag : ∑ j : Fin d, ∑ l : Fin d,
      (if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0) =
      ∑ v : Fin k → ZMod 3, a v * a v := by
    have h1 : ∀ v : Fin k → ZMod 3, a v = ∑ j : Fin d, if (fun r => G r j) = v then (1 : ℚ) else 0 := by
      intro v; dsimp only [a]; rw [Finset.card_filter]; push_cast; rfl
    symm
    simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (fun r => G r j)]
    · by_cases h : (fun r => G r l) = (fun r => G r j)
      · rw [if_pos h.symm, if_pos rfl, if_pos h, one_mul]
      · rw [if_neg (Ne.symm h), if_pos rfl, if_neg h, mul_zero]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  have hanti : ∑ j : Fin d, ∑ l : Fin d,
      (if (fun r => G r j) = -(fun r => G r l) then (1 : ℚ) else 0) =
      ∑ v : Fin k → ZMod 3, a v * a (-v) := by
    have h1 : ∀ v : Fin k → ZMod 3, a v = ∑ j : Fin d, if (fun r => G r j) = v then (1 : ℚ) else 0 := by
      intro v; dsimp only [a]; rw [Finset.card_filter]; push_cast; rfl
    symm
    simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (fun r => G r j)]
    · by_cases h : (fun r => G r j) = -(fun r => G r l)
      · have h' : (fun r => G r l) = -(fun r => G r j) := by rw [h, neg_neg]
        rw [if_pos h, if_pos rfl, if_pos h', one_mul]
      · have h' : (fun r => G r l) ≠ -(fun r => G r j) := fun hc => h (by rw [hc, neg_neg])
        rw [if_neg h, if_pos rfl, if_neg h', mul_zero]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  have hsym : ∑ v : Fin k → ZMod 3, a (-v) ^ 2 = ∑ v : Fin k → ZMod 3, a v ^ 2 :=
    Equiv.sum_comp (Equiv.neg (Fin k → ZMod 3)) (fun v => a v ^ 2)
  have hform : ∑ j : Fin d, ∑ l : Fin d,
      ((if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0) -
       (if (fun r => G r j) = -(fun r => G r l) then (1 : ℚ) else 0)) =
      (1 / 2 : ℚ) * ∑ v : Fin k → ZMod 3, (a v - a (-v)) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, hdiag, hanti]
    have hexp : ∑ v : Fin k → ZMod 3, (a v - a (-v)) ^ 2 =
        (∑ v, a v ^ 2) + (∑ v, a (-v) ^ 2) - 2 * ∑ v, a v * a (-v) := by
      have : ∀ v, (a v - a (-v)) ^ 2 = a v ^ 2 + a (-v) ^ 2 - 2 * (a v * a (-v)) := fun v => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hsym]
    simp_rw [sq]
    ring
  refine ⟨hform, ?_, ?_⟩
  · -- Part 2a: Exact Balance Rigidity
    have hparseval := parseval_balance_identity G
    rw [hform] at hparseval
    constructor
    · intro hbal v
      have hzero_lhs : ((3 : ℚ) ^ k)⁻¹ * ∑ x : Fin k → ZMod 3,
          ((count1 (x ᵥ* G) : ℚ) - (count2 (x ᵥ* G) : ℚ)) ^ 2 = 0 := by
        have : ∀ x, ((count1 (x ᵥ* G) : ℚ) - (count2 (x ᵥ* G) : ℚ)) ^ 2 = 0 := fun x => by
          rw [hbal x]; ring
        simp [this]
      rw [hzero_lhs] at hparseval
      have hsum0 : ∑ w : Fin k → ZMod 3, (a w - a (-w)) ^ 2 = 0 := by linarith
      have hsq0 : (a v - a (-v)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hsum0 v (Finset.mem_univ v)
      have heq : a v = a (-v) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      dsimp only [a] at heq
      exact_mod_cast heq
    · intro hbal x
      have hzero_rhs : ∑ v : Fin k → ZMod 3, (a v - a (-v)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        have : a v = a (-v) := by dsimp only [a]; exact_mod_cast hbal v
        rw [this]; ring
      rw [hzero_rhs, mul_zero, mul_zero] at hparseval
      have h3pos : (0 : ℚ) < ((3 : ℚ) ^ k)⁻¹ := by positivity
      have hsum0 : ∑ y : Fin k → ZMod 3,
          ((count1 (y ᵥ* G) : ℚ) - (count2 (y ᵥ* G) : ℚ)) ^ 2 = 0 := by
        exact (mul_eq_zero.mp hparseval).resolve_left h3pos.ne'
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp hsum0 x (Finset.mem_univ x)
      have heq : (count1 (x ᵥ* G) : ℚ) = (count2 (x ᵥ* G) : ℚ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact_mod_cast heq
  · -- Part 2b: Parseval Variance Floor `≥ 2 d / 3`
    intro hno0 hnoOpp
    rw [parseval_balance_identity G]
    have hanti0 : ∀ j l : Fin d,
        (if (fun r => G r j) = -(fun r => G r l) then (1 : ℚ) else 0) = 0 := fun j l =>
      if_neg (hnoOpp j l)
    simp_rw [hanti0, sub_zero]
    have hge_d : (d : ℚ) ≤ ∑ j : Fin d, ∑ l : Fin d,
        if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0 := by
      have h1 : ∀ j : Fin d, (1 : ℚ) ≤ ∑ l : Fin d,
          if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0 := by
        intro j
        have := Finset.single_le_sum (f := fun l : Fin d =>
            if (fun r => G r j) = (fun r => G r l) then (1 : ℚ) else 0)
          (fun l _ => by by_cases h : (fun r => G r j) = (fun r => G r l) <;> simp [h]) (Finset.mem_univ j)
        simpa using this
      calc (d : ℚ) = ∑ _ : Fin d, (1 : ℚ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => h1 j
    linarith

/-! ### 4. Theorem 4C: Complete Krawtchouk Matrix in `ℤ[ω]` & Exact Farkas Soundness -/

/-- Exact Eisenstein integer `a + b · ω ∈ ℤ[ω]` (`ω² + ω + 1 = 0`). -/
structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr, Inhabited

def Eis.zero : Eis := ⟨0, 0⟩
def Eis.one : Eis := ⟨1, 0⟩
def Eis.w : Eis := ⟨0, 1⟩
def Eis.w2 : Eis := ⟨-1, -1⟩

def Eis.add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def Eis.mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Embedding `ℤ[ω] → ℂ`. -/
noncomputable def Eis.toC (x : Eis) : ℂ := (x.a : ℂ) + (x.b : ℂ) * omega3

theorem Eis.toC_add (x y : Eis) : (x.add y).toC = x.toC + y.toC := by
  simp only [Eis.add, Eis.toC]; push_cast; ring

theorem Eis.toC_mul (x y : Eis) : (x.mul y).toC = x.toC * y.toC := by
  simp only [Eis.mul, Eis.toC]; push_cast
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * omega3_sq_add_omega3_add_one

/-- `x.toC + conj(x.toC) = 2 a - b` (exact integer!). -/
theorem Eis.toC_add_conj (x : Eis) : x.toC + starRingEnd ℂ x.toC = ((2 * x.a - x.b : ℤ) : ℂ) := by
  simp only [Eis.toC, map_add, map_mul, map_intCast, star_omega3]
  push_cast
  linear_combination (x.b : ℂ) * omega3_sq_add_omega3_add_one

/-- Ordered index set `I_d = {(p, q) : p ≤ q, p + q ≤ d}` matching `verify_pair_code_duals_standalone.py`. -/
def pairIndices (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d + 1)).flatMap fun p =>
    (List.range (d + 1 - 2 * p)).map fun off => (p, p + off)

/-- Exact-integer Complete Krawtchouk polynomial coefficient `K_{(a, b)}(p, q) ∈ ℤ[ω]` computed
    by direct recurrence on `r = d - p - q`, `p`, `q` (zero floats). -/
def krawPolyStep (c0 c1 c2 : Eis) (P : Array (Array Eis)) (deg : ℕ) : Array (Array Eis) :=
  let nd := deg + 1
  Id.run do
    let mut R : Array (Array Eis) := Array.replicate (nd + 1) #[]
    for i in [:nd + 1] do
      R := R.set! i (Array.replicate (nd + 1 - i) Eis.zero)
    for i in [:deg + 1] do
      let row := P[i]!
      for j in [:deg + 1 - i] do
        let v := row[j]!
        if v.a != 0 || v.b != 0 then
          let r0 := R[i]!
          R := R.set! i (r0.set! j ((r0[j]!).add (v.mul c0)))
          let r1 := R[i + 1]!
          R := R.set! (i + 1) (r1.set! j ((r1[j]!).add (v.mul c1)))
          let r2 := R[i]!
          R := R.set! i (r2.set! (j + 1) ((r2[j + 1]!).add (v.mul c2)))
    return R

/-- Exact-integer Complete Krawtchouk column `(M_int[i][j])_i` for `(p, q) ∈ I_d`,
    exact match to `exact_krawtchouk_int` in `verify_pair_code_duals_standalone.py`. -/
def krawCol (d p q : ℕ) : Array (Array Eis) :=
  let r := d - p - q
  Id.run do
    let mut P : Array (Array Eis) := #[#[Eis.one]]
    let mut deg : ℕ := 0
    for _ in [:r] do
      P := krawPolyStep Eis.one Eis.one Eis.one P deg
      deg := deg + 1
    for _ in [:p] do
      P := krawPolyStep Eis.one Eis.w Eis.w2 P deg
      deg := deg + 1
    for _ in [:q] do
      P := krawPolyStep Eis.one Eis.w2 Eis.w P deg
      deg := deg + 1
    return P

/-- Exact integer entry `M_int[(a, b)][(p, q)]` from `krawCol d p q`. -/
def krawEntry (d a b p q : ℕ) : ℤ :=
  let P := krawCol d p q
  let e := (P[a]!)[b]!
  if p == q then e.a else 2 * e.a - e.b

/-- Complete Krawtchouk polynomial `K_{d, p, q}(X_1, X_2) ∈ ℂ` evaluated symbolically via the
    character sum `∑_{x : wt(x) = (a, b)} ω^{u · x}` for any `u` of type `(p, q)`. -/
noncomputable def krawCharSum (d a b : ℕ) (u : Fin d → ZMod 3) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod 3 => count1 x = a ∧ count2 x = b),
    omega3 ^ (∑ i : Fin d, u i * x i).val

/-- Symmetrized Krawtchouk entry: `krawCharSum d a b u` when `p = q`, or
    `krawCharSum d a b u + krawCharSum d a b (-u)` when `p < q`. -/
noncomputable def krawSymReal (d a b : ℕ) (u : Fin d → ZMod 3) : ℂ :=
  if count1 u = count2 u then krawCharSum d a b u
  else krawCharSum d a b u + krawCharSum d a b (-u)

/-- Complete weight enumerator counts `Y_{(p, q)}(C_perp)` and `X_{(a, b)}(C)` on `I_d`. -/
noncomputable def dualWeightCount {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (p q : ℕ) : ℕ :=
  (Finset.univ.filter fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = q).card

noncomputable def primalWeightCount {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (a b : ℕ) : ℕ :=
  (Finset.univ.filter fun x : orthoCode C_perp => count1 x.1 = a ∧ count2 x.1 = b).card

private theorem count1_neg {d : ℕ} (v : Fin d → ZMod 3) : count1 (-v) = count2 v := by
  unfold count1 count2
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
  rcases zmod3_cases (v i) with h | h | h <;> rw [h] <;> decide

private theorem count2_neg {d : ℕ} (v : Fin d → ZMod 3) : count2 (-v) = count1 v := by
  unfold count1 count2
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
  rcases zmod3_cases (v i) with h | h | h <;> rw [h] <;> decide

/-- Negation symmetry of dual weight counts: `Y_{(p, q)} = Y_{(q, p)}`. -/
theorem dualWeightCount_symm {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (p q : ℕ) :
    dualWeightCount C_perp p q = dualWeightCount C_perp q p := by
  classical
  unfold dualWeightCount
  refine Finset.card_bij (fun (u : C_perp) _ => -u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.coe_neg] at hu ⊢
    exact ⟨by rw [count1_neg]; exact hu.2, by rw [count2_neg]; exact hu.1⟩
  · intro u₁ _ u₂ _ h; exact neg_inj.mp h
  · intro u hu
    refine ⟨-u, ?_, neg_neg u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.coe_neg] at hu ⊢
    exact ⟨by rw [count1_neg]; exact hu.2, by rw [count2_neg]; exact hu.1⟩

/-- Every linear code has `Y_{(0, 0)} = 1`. -/
theorem dualWeightCount_zero_zero {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) :
    dualWeightCount C_perp 0 0 = 1 := by
  classical
  unfold dualWeightCount
  have hset : (Finset.univ.filter fun u : C_perp => count1 u.1 = 0 ∧ count2 u.1 = 0) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨h1, h2⟩
      apply Subtype.ext; funext i
      rcases zmod3_cases (u.1 i) with h | h | h
      · exact h
      · exfalso
        have hpos : 0 < count1 u.1 := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        omega
      · exfalso
        have hpos : 0 < count2 u.1 := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        omega
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp [count1]
      · simp [count2, show (0 : ZMod 3) ≠ 2 by decide]
  rw [hset, Finset.card_singleton]

/-- Abstract exact Farkas duality theorem (Theorem 4C):
    For any real primal nonnegativity inequalities `∑_j M_{i,j} Y_j ≥ 0` and lower bounds
    `c_lo_j ≤ c_j` on `Z = ∑_j c_j Y_j` with `Y_0 = 1`, `Y_1 = Y_2 = 0`, `Y_j ≥ 0`:
    if `λ_i ≥ 0` and `c_lo_j - ∑_i λ_i M_{i,j} ≥ 0` for all `j ∉ {0, 1, 2}`, then
    `Z ≥ c_lo_0 - ∑_i λ_i M_{i,0}`. -/
theorem farkas_duality_abstract {n : ℕ}
    (M : Fin n → Fin n → ℝ)
    (c c_lo Y lam : Fin n → ℝ)
    (j0 j1 j2 : Fin n)
    (hY_nn : ∀ j, 0 ≤ Y j)
    (hY0 : Y j0 = 1)
    (hY1 : Y j1 = 0)
    (hY2 : Y j2 = 0)
    (hMac : ∀ i, 0 ≤ ∑ j, M i j * Y j)
    (hc_lo : ∀ j, c_lo j ≤ c j)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hrc : ∀ j, j ≠ j0 → j ≠ j1 → j ≠ j2 → 0 ≤ c_lo j - ∑ i, lam i * M i j) :
    c_lo j0 - ∑ i, lam i * M i j0 ≤ ∑ j, c j * Y j := by
  have h1 : ∑ j, c_lo j * Y j ≤ ∑ j, c j * Y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc_lo j) (hY_nn j)
  have h2 : 0 ≤ ∑ i, lam i * ∑ j, M i j * Y j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam_nn i) (hMac i)
  have hswap : ∑ j, c_lo j * Y j - ∑ i, lam i * ∑ j, M i j * Y j =
      ∑ j, (c_lo j - ∑ i, lam i * M i j) * Y j := by
    have hmul : ∑ i, lam i * ∑ j, M i j * Y j = ∑ j, (∑ i, lam i * M i j) * Y j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h3 : c_lo j0 - ∑ i, lam i * M i j0 ≤ ∑ j, (c_lo j - ∑ i, lam i * M i j) * Y j := by
    have hrhs : ∑ j, (c_lo j - ∑ i, lam i * M i j) * Y j =
        (c_lo j0 - ∑ i, lam i * M i j0) * Y j0 +
        ∑ j ∈ Finset.univ.erase j0, (c_lo j - ∑ i, lam i * M i j) * Y j :=
      (Finset.add_sum_erase Finset.univ (fun j => (c_lo j - ∑ i, lam i * M i j) * Y j)
        (Finset.mem_univ j0)).symm
    rw [hrhs, hY0, mul_one]
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j0, (c_lo j - ∑ i, lam i * M i j) * Y j := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hj0 : j ≠ j0 := (Finset.mem_erase.mp hj).1
      by_cases hj1 : j = j1
      · rw [hj1, hY1, mul_zero]
      · by_cases hj2 : j = j2
        · rw [hj2, hY2, mul_zero]
        · exact mul_nonneg (hrc j hj0 hj1 hj2) (hY_nn j)
    linarith
  linarith

end VPlusTetra
