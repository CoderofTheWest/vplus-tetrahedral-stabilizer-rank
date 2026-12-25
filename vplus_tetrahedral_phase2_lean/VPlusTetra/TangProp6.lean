/-
VPlusTetra.TangProp6
====================
Track A — Pure-kernel (zero `sorry`, zero custom axioms, zero `native_decide`) formalization of
Theorem 3 (Pure-Product Closure of Tang et al. `arXiv:2612.26983v1` Proposition 6 strictly over
the 4-atom single-qutrit product stabilizer dictionary `D_n = {u_0, u_1, u_ω, u_{ω²}}^{⊗ n}`).

Proves:
1. `qForm(s, t) = s² + t²`, `rotR(s, t) = (s + t, s - t)`, `qForm(rotR^[d](s, t)) = 2^d * qForm(s, t)`,
   and `rotR^[d](s, t) = (0, 0) ↔ (s, t) = (0, 0)` for all `d : ℕ`.
2. Every Fourier leaf `ω^{a · q(R^d(s, t))}` and dead leaf `F_0(R^d(s, t))` at arbitrary depth `d`
   belongs strictly to `D_2 = D_1^{⊗ 2}` (zero linear phase `b_i s_i`, zero `s_i t_i` cross-term).
3. Exact Fourier-code identity for systematic generator matrices `G ∈ 𝔽₃^{k × m}` on `pairDepthVec`.
4. Exact induction `d4Rank (pairDepthVec m depth) ≤ 6 * y₀^m` for all `m : ℕ` and all `depth`,
   where `y₀ ∈ (2, 3)` is the unique real root of `y³ = 3y + 6`.
5. Even (`≤ 6 * y₀^m`), odd (`≤ 12 * y₀^m`), and uniform (`≤ 8 * y₀^{n/2}`) bounds on
   `d4Rank (norStdVec n)` (and hence `prodStabRank` and `stabRankP 3`).
6. Pure-kernel rational-log proof of `(1/2) log₃(y₀) < 389886729 / 10^9`.
-/
import VPlusTetra.Core
import VPlusTetra.LogBounds
import Mathlib.Topology.Order.IntermediateValue

namespace VPlusTetra

open scoped BigOperators Matrix

/-! ### 1. Quadratic form `q(s, t) = s² + t²` and `SL₂(𝔽₃)` rotation `R(s, t) = (s + t, s - t)` -/

def qForm (p : ZMod 3 × ZMod 3) : ZMod 3 :=
  p.1 ^ 2 + p.2 ^ 2

def rotR (p : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (p.1 + p.2, p.1 - p.2)

theorem qForm_rotR (p : ZMod 3 × ZMod 3) : qForm (rotR p) = 2 * qForm p := by
  rcases p with ⟨s, t⟩
  rcases zmod3_cases s with rfl | rfl | rfl <;>
    rcases zmod3_cases t with rfl | rfl | rfl <;> decide

theorem qForm_rotR_iter (d : ℕ) (p : ZMod 3 × ZMod 3) :
    qForm (rotR^[d] p) = (2 : ZMod 3) ^ d * qForm p := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih, qForm_rotR, pow_succ]
    ring

theorem rotR_eq_zero_iff (p : ZMod 3 × ZMod 3) : rotR p = (0, 0) ↔ p = (0, 0) := by
  rcases p with ⟨s, t⟩
  rcases zmod3_cases s with rfl | rfl | rfl <;>
    rcases zmod3_cases t with rfl | rfl | rfl <;> decide

theorem rotR_iter_eq_zero_iff (d : ℕ) (p : ZMod 3 × ZMod 3) :
    rotR^[d] p = (0, 0) ↔ p = (0, 0) := by
  induction d generalizing p with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply, ih, rotR_eq_zero_iff]

theorem qForm_eq_zero_iff (p : ZMod 3 × ZMod 3) : qForm p = 0 ↔ p = (0, 0) := by
  rcases p with ⟨s, t⟩
  rcases zmod3_cases s with rfl | rfl | rfl <;>
    rcases zmod3_cases t with rfl | rfl | rfl <;> decide

/-- Indicator state `F_j(s, t) = 1_{q(s, t) = j}` on `𝔽₃²`. -/
def FInd (j : ZMod 3) (p : ZMod 3 × ZMod 3) : ℂ :=
  if qForm p = j then 1 else 0

theorem qForm_eq_two_iff (p : ZMod 3 × ZMod 3) : qForm p = 2 ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  rcases p with ⟨s, t⟩; revert s t; decide

theorem qForm_eq_one_iff (p : ZMod 3 × ZMod 3) : qForm p = 1 ↔ qForm (rotR p) = 2 := by
  rcases p with ⟨s, t⟩; revert s t; decide

theorem FInd_two (p : ZMod 3 × ZMod 3) : FInd 2 p = norStd1 p.1 * norStd1 p.2 := by
  have h1 : ∀ z : ZMod 3, norStd1 z = if z ≠ 0 then 1 else 0 := by
    intro z; rcases zmod3_cases z with rfl | rfl | rfl <;>
      simp [norStd1, vPlusVec, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
  simp only [FInd, qForm_eq_two_iff, h1]
  by_cases hp1 : p.1 ≠ 0 <;> by_cases hp2 : p.2 ≠ 0 <;> simp [hp1, hp2]

theorem FInd_zero (p : ZMod 3 × ZMod 3) : FInd 0 p = d1Vec .u0 p.1 * d1Vec .u0 p.2 := by
  simp only [FInd, qForm_eq_zero_iff, Prod.ext_iff, d1Vec]
  by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;> simp [hp1, hp2]

theorem FInd_one (p : ZMod 3 × ZMod 3) : FInd 1 p = FInd 2 (rotR p) := by
  simp only [FInd, qForm_eq_one_iff]

theorem FInd_zero_rotR_iter (d : ℕ) (p : ZMod 3 × ZMod 3) :
    FInd 0 (rotR^[d] p) = d1Vec .u0 p.1 * d1Vec .u0 p.2 := by
  rw [← FInd_zero]
  simp only [FInd, qForm_eq_zero_iff, rotR_iter_eq_zero_iff]

theorem FInd_one_rotR_iter (d : ℕ) (p : ZMod 3 × ZMod 3) :
    FInd 1 (rotR^[d] p) = FInd 2 (rotR^[d + 1] p) := by
  rw [FInd_one, Function.iterate_succ_apply']

/-- **Key Pure-Product Closure Identity (arbitrary depth `d`):**
    Every Fourier character `ω^{a · q(R^d(s, t))}` factors strictly into `D_1 ⊗ D_1`
    with zero linear phase and zero `s t` cross-term. -/
theorem omega3_pow_qForm_rotR_iter (a : ZMod 3) (d : ℕ) (p : ZMod 3 × ZMod 3) :
    omega3 ^ (a * qForm (rotR^[d] p)).val =
      d1Vec (.uPhase (a * (2 : ZMod 3) ^ d)) p.1 * d1Vec (.uPhase (a * (2 : ZMod 3) ^ d)) p.2 := by
  have heq : a * qForm (rotR^[d] p) =
      a * (2 : ZMod 3) ^ d * p.1 ^ 2 + a * (2 : ZMod 3) ^ d * p.2 ^ 2 := by
    rw [qForm_rotR_iter, qForm]; ring
  rw [heq, omega3_pow_zmod_add]
  rfl

/-! ### 2. `2m`-qutrit depth-indexed pair vectors and direct `3^m` bound -/

/-- Pairing equivalence `(Fin m × Fin 2) ≃ Fin (2 * m)`. -/
def pairEquiv (m : ℕ) : (Fin m × Fin 2) ≃ Fin (2 * m) :=
  (finProdFinEquiv (m := m) (n := 2)).trans (finCongr (Nat.mul_comm m 2))

/-- Pair-indexed state `⊗_{i < m} F_2(R^{depth i}(s_i, t_i))` on `2m` qutrits. -/
def pairDepthVec (m : ℕ) (depth : Fin m → ℕ) : Fin (3 ^ (2 * m)) → ℂ :=
  fun idx => ∏ i : Fin m,
    FInd 2 (rotR^[depth i]
      (digitsP 3 (2 * m) idx (pairEquiv m (i, 0)),
       digitsP 3 (2 * m) idx (pairEquiv m (i, 1))))

theorem pairDepthVec_zero_eq_norStdVec (m : ℕ) :
    pairDepthVec m (fun _ => 0) = norStdVec (2 * m) := by
  funext idx
  simp only [pairDepthVec, norStdVec, Function.iterate_zero, id_eq, FInd_two]
  rw [← Equiv.prod_comp (pairEquiv m), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_two]

/-- Direct single-pair Fourier expansion into 3 elements of `D_2`. -/
theorem FInd_two_fourier (d : ℕ) (p : ZMod 3 × ZMod 3) :
    FInd 2 (rotR^[d] p) =
      (1 / 3 : ℂ) * ∑ a : ZMod 3,
        omega3 ^ (a * (1 : ZMod 3)).val *
          (d1Vec (.uPhase (a * (2 : ZMod 3) ^ d)) p.1 *
           d1Vec (.uPhase (a * (2 : ZMod 3) ^ d)) p.2) := by
  have h1 : ∀ a : ZMod 3,
      omega3 ^ (a * (1 : ZMod 3)).val *
        (d1Vec (.uPhase (a * (2 : ZMod 3) ^ d)) p.1 *
         d1Vec (.uPhase (a * (2 : ZMod 3) ^ d)) p.2) =
      omega3 ^ (a * (qForm (rotR^[d] p) - 2)).val := by
    intro a
    rw [← omega3_pow_qForm_rotR_iter, ← omega3_pow_zmod_add]
    congr 2
    have hneg2 : (-(2 : ZMod 3)) = 1 := by decide
    rw [sub_eq_add_neg, hneg2, mul_add, add_comm]
  simp_rw [h1]
  rw [third_sum_omega3_zmod]
  simp [FInd, sub_eq_zero]

/-- Direct `3^m` bound over `D_{2m}` (also establishes nonemptiness of `DecompCards`). -/
theorem pairDepthVec_direct_expansion (m : ℕ) (depth : Fin m → ℕ) :
    pairDepthVec m depth =
      ∑ a : Fin m → ZMod 3,
        ((1 / 3 : ℂ) ^ m * omega3 ^ (∑ i : Fin m, a i).val) •
          d4Vec (fun q : Fin (2 * m) =>
            let i := ((pairEquiv m).symm q).1
            D1Atom.uPhase (a i * (2 : ZMod 3) ^ depth i)) := by
  funext idx
  simp only [pairDepthVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [FInd_two_fourier]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  have hph : ∏ i : Fin m, omega3 ^ (a i * 1).val = omega3 ^ (∑ i : Fin m, a i).val := by
    rw [omega3_pow_zmod_sum]
    simp
  have hvec : ∏ i : Fin m,
      (d1Vec (.uPhase (a i * (2 : ZMod 3) ^ depth i)) (digitsP 3 (2 * m) idx (pairEquiv m (i, 0))) *
       d1Vec (.uPhase (a i * (2 : ZMod 3) ^ depth i)) (digitsP 3 (2 * m) idx (pairEquiv m (i, 1)))) =
      d4Vec (fun q : Fin (2 * m) =>
        let i := ((pairEquiv m).symm q).1
        D1Atom.uPhase (a i * (2 : ZMod 3) ^ depth i)) idx := by
    unfold d4Vec
    rw [← Equiv.prod_comp (pairEquiv m), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two]
    simp
  rw [hph, hvec]
  ring

theorem d4Decomp_pairDepthVec (m : ℕ) (depth : Fin m → ℕ) :
    (DecompCards (IsD4Prod (n := 2 * m)) (pairDepthVec m depth)).Nonempty := by
  classical
  let σ : (Fin m → ZMod 3) → Fin (3 ^ (2 * m)) → ℂ := fun a =>
    d4Vec (fun q : Fin (2 * m) =>
      let i := ((pairEquiv m).symm q).1
      D1Atom.uPhase (a i * (2 : ZMod 3) ^ depth i))
  let α : (Fin m → ZMod 3) → ℂ := fun a => (1 / 3 : ℂ) ^ m * omega3 ^ (∑ i : Fin m, a i).val
  refine ⟨(Finset.univ.image σ).card, Finset.univ.image σ, rfl, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hτ
    exact ⟨_, rfl⟩
  · rw [pairDepthVec_direct_expansion m depth]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem σ (Finset.mem_univ a))))

theorem d4Rank_pairDepthVec_le_three_pow (m : ℕ) (depth : Fin m → ℕ) :
    d4Rank (pairDepthVec m depth) ≤ 3 ^ m := by
  let σ : (Fin m → ZMod 3) → Fin (3 ^ (2 * m)) → ℂ := fun a =>
    d4Vec (fun q : Fin (2 * m) =>
      let i := ((pairEquiv m).symm q).1
      D1Atom.uPhase (a i * (2 : ZMod 3) ^ depth i))
  let α : (Fin m → ZMod 3) → ℂ := fun a => (1 / 3 : ℂ) ^ m * omega3 ^ (∑ i : Fin m, a i).val
  have h := stabRank_le_of_family (IsStab := IsD4Prod) σ α (fun a => ⟨_, rfl⟩)
    (pairDepthVec_direct_expansion m depth)
  simpa [Fintype.card_fun, ZMod.card] using h

/-! ### 3. Systematic Fourier-code identity & recursive rank bound -/

/-- For a systematic code on `Fin m` with pivot embedding `piv : Fin k ↪ Fin m`,
    every codeword `c = u ᵥ* G` has `c (piv r) = u r`. -/
structure SysCode (k m : ℕ) where
  piv : Fin k ↪ Fin m
  G : Matrix (Fin k) (Fin m) (ZMod 3)
  is_sys : ∀ r r' : Fin k, G r (piv r') = if r = r' then 1 else 0

/-- The `m - k` non-pivot coordinate set. -/
def SysCode.nonPiv {k m : ℕ} (C : SysCode k m) : Finset (Fin m) :=
  Finset.univ \ (Finset.univ.image C.piv)

theorem SysCode.card_nonPiv {k m : ℕ} (C : SysCode k m) :
    C.nonPiv.card = m - k := by
  unfold SysCode.nonPiv
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ C.piv.injective, Finset.card_univ, Fintype.card_fin]

/-- Dual vector `a(b) ∈ C^⊥` reconstructed from its free entries `b` on `C.nonPiv`. -/
noncomputable def SysCode.dualVec {k m : ℕ} (C : SysCode k m) (b : C.nonPiv → ZMod 3) (i : Fin m) : ZMod 3 :=
  if hi : i ∈ C.nonPiv then b ⟨i, hi⟩
  else
    -(∑ j : C.nonPiv, C.G (Classical.choose (show ∃ r : Fin k, C.piv r = i by
      have : i ∈ Finset.univ.image C.piv := by
        by_contra h
        exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
      simpa using this)) j.1 * b j)

theorem SysCode.dualVec_nonPiv {k m : ℕ} (C : SysCode k m) (b : C.nonPiv → ZMod 3) (j : C.nonPiv) :
    C.dualVec b j.1 = b j := by
  simp [SysCode.dualVec, j.2]

theorem SysCode.dualVec_piv {k m : ℕ} (C : SysCode k m) (b : C.nonPiv → ZMod 3) (r : Fin k) :
    C.dualVec b (C.piv r) = -(∑ j : C.nonPiv, C.G r j.1 * b j) := by
  have hnot : C.piv r ∉ C.nonPiv := by
    simp [SysCode.nonPiv]
  unfold SysCode.dualVec
  rw [dif_neg hnot]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hch : Classical.choose (show ∃ r' : Fin k, C.piv r' = C.piv r from ⟨r, rfl⟩) = r :=
    C.piv.injective (Classical.choose_spec (show ∃ r' : Fin k, C.piv r' = C.piv r from ⟨r, rfl⟩))
  rw [hch]

/-- Exact dot product of `C.dualVec b` with any vector `w : Fin m → ZMod 3`:
    `∑ i, a(b)_i * w_i = ∑_{j ∈ nonPiv} b_j * (w_j - ∑ r, w (piv r) * G r j)`. -/
theorem SysCode.dualVec_dot {k m : ℕ} (C : SysCode k m) (b : C.nonPiv → ZMod 3)
    (w : Fin m → ZMod 3) :
    ∑ i : Fin m, C.dualVec b i * w i =
      ∑ j : C.nonPiv, b j * (w j.1 - ∑ r : Fin k, w (C.piv r) * C.G r j.1) := by
  have hsplit : (Finset.univ : Finset (Fin m)) = C.nonPiv ∪ Finset.univ.image C.piv := by
    ext i; simp [SysCode.nonPiv]
  have hdisj : Disjoint C.nonPiv (Finset.univ.image C.piv) := by
    rw [Finset.disjoint_left]
    intro i hi
    exact (Finset.mem_sdiff.mp hi).2
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => C.piv.injective h)]
  have h1 : ∑ i ∈ C.nonPiv, C.dualVec b i * w i = ∑ j : C.nonPiv, b j * w j.1 := by
    rw [← Finset.sum_coe_sort C.nonPiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C.dualVec_nonPiv]
  have h2 : ∑ r : Fin k, C.dualVec b (C.piv r) * w (C.piv r) =
      -(∑ j : C.nonPiv, b j * ∑ r : Fin k, w (C.piv r) * C.G r j.1) := by
    simp_rw [C.dualVec_piv, neg_mul, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact Fourier-code orthogonality for `SysCode`:
    `(1/3)^(m - k) * ∑_{b} ω^{a(b) · w} = ∑_{u : Fin k → ZMod 3} 1_{w = u ᵥ* G}`. -/
theorem SysCode.fourier_indicator {k m : ℕ} (C : SysCode k m) (w : Fin m → ZMod 3) :
    (1 / 3 : ℂ) ^ (m - k) * ∑ b : C.nonPiv → ZMod 3, omega3 ^ (∑ i : Fin m, C.dualVec b i * w i).val =
      ∑ u : Fin k → ZMod 3, if w = u ᵥ* C.G then (1 : ℂ) else 0 := by
  let δ : C.nonPiv → ZMod 3 := fun j => w j.1 - ∑ r : Fin k, w (C.piv r) * C.G r j.1
  let u₀ : Fin k → ZMod 3 := fun r => w (C.piv r)
  have hdot : ∀ b : C.nonPiv → ZMod 3,
      ∑ i : Fin m, C.dualVec b i * w i = ∑ j : C.nonPiv, b j * δ j := fun b => C.dualVec_dot b w
  simp_rw [hdot]
  let e : Fin (m - k) ≃ C.nonPiv := (Fintype.equivFinOfCardEq (by simp [C.card_nonPiv])).symm
  have hsum : ∑ b : C.nonPiv → ZMod 3, omega3 ^ (∑ j : C.nonPiv, b j * δ j).val =
      ∑ b' : Fin (m - k) → ZMod 3, omega3 ^ (∑ r : Fin (m - k), b' r * δ (e r)).val := by
    refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (ZMod 3))) _ _ fun b => ?_
    congr 2
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ => by simp
  rw [hsum, char_orthog_zmod3]
  have hiff : (fun r => δ (e r)) = 0 ↔ w = u₀ ᵥ* C.G := by
    constructor
    · intro h0
      funext i
      by_cases hi : i ∈ C.nonPiv
      · have hδ : δ ⟨i, hi⟩ = 0 := by
          have := congrFun h0 (e.symm ⟨i, hi⟩)
          simpa using this
        dsimp only [δ] at hδ
        have heq : w i = ∑ r : Fin k, w (C.piv r) * C.G r i := sub_eq_zero.mp hδ
        simpa [Matrix.vecMul, dotProduct, u₀] using heq
      · have hex : ∃ r : Fin k, C.piv r = i := by
          have : i ∈ Finset.univ.image C.piv := by
            by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
          simpa using this
        obtain ⟨r₀, rfl⟩ := hex
        simp [Matrix.vecMul, dotProduct, u₀, C.is_sys]
    · intro hw
      funext r
      dsimp only [δ]
      rw [hw]
      simp [Matrix.vecMul, dotProduct, u₀, C.is_sys]
  have hu_uniq : ∀ u : Fin k → ZMod 3, w = u ᵥ* C.G → u = u₀ := by
    intro u hu
    funext r
    have hr := congrFun hu (C.piv r)
    simpa [Matrix.vecMul, dotProduct, u₀, C.is_sys] using hr.symm
  by_cases hw : w = u₀ ᵥ* C.G
  · rw [if_pos (hiff.mpr hw)]
    rw [Finset.sum_eq_single u₀]
    · rw [if_pos hw]
    · intro u _ hne
      rw [if_neg (fun h => hne (hu_uniq u h))]
    · simp
  · rw [if_neg (mt hiff.mp hw)]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg (fun h => hw (by rw [← hu_uniq u h]; exact h))]

/-- Dead coordinate count `#{i | c i = 1}` (since `q = 2 + 1 = 0` gives `F_0 = u_0 ⊗ u_0`). -/
def deadCount {m : ℕ} (c : Fin m → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i : Fin m => c i = 1).card

/-- Child state associated with codeword `c` and depth vector `depth`. -/
def childVec {m : ℕ} (depth : Fin m → ℕ) (c : Fin m → ZMod 3) : Fin (3 ^ (2 * m)) → ℂ :=
  fun idx => ∏ i : Fin m,
    FInd (2 + c i) (rotR^[depth i]
      (digitsP 3 (2 * m) idx (pairEquiv m (i, 0)),
       digitsP 3 (2 * m) idx (pairEquiv m (i, 1))))

/-- Every `childVec depth c` has `d4Rank` bounded by a `pairDepthVec` of width `m - deadCount c`
    (with all `deadCount c` dead pairs fixed at `u_0 ⊗ u_0 ∈ D_2`). -/
theorem childVec_d4Rank_le {m : ℕ} (depth : Fin m → ℕ) (c : Fin m → ZMod 3) :
    ∃ (depth' : Fin (m - deadCount c) → ℕ),
      (DecompCards (IsD4Prod (n := 2 * m)) (childVec depth c)).Nonempty ∧
      d4Rank (childVec depth c) ≤ d4Rank (pairDepthVec (m - deadCount c) depth') := by
  classical
  let deadSet : Finset (Fin m) := Finset.univ.filter fun i => c i = 1
  let actSet : Finset (Fin m) := deadSetᶜ
  have hcard_act : actSet.card = m - deadCount c := by
    rw [Finset.card_compl, Fintype.card_fin]; rfl
  let eAct : Fin (m - deadCount c) ≃ actSet :=
    (Fintype.equivFinOfCardEq (by simp [hcard_act])).symm
  let eDead : Fin (deadCount c) ≃ deadSet :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let eSplit : Fin (m - deadCount c) ⊕ Fin (deadCount c) ≃ Fin m :=
    (Equiv.sumCongr eAct eDead).trans
      { toFun := fun s => Sum.elim Subtype.val Subtype.val s
        invFun := fun i => if hi : i ∈ actSet then Sum.inl ⟨i, hi⟩
          else Sum.inr ⟨i, by simpa [actSet] using hi⟩
        left_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ actSet := by simp [actSet, hi]
            simp [hni]
        right_inv := fun i => by
          by_cases hi : i ∈ actSet <;> simp [hi] }
  -- Depth vector on active coordinates: `c i = 0 ↦ depth i`, `c i = 2 ↦ depth i + 1`
  let depth' : Fin (m - deadCount c) → ℕ := fun a =>
    let i := (eAct a).1
    if c i = 2 then depth i + 1 else depth i
  let m' := m - deadCount c
  let d := deadCount c
  have hsum_m : 2 * m' + 2 * d = 2 * m := by
    have hle : deadCount c ≤ m := by
      simpa [deadCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => c i = 1)
    omega
  -- Equivalence on qutrit coordinates: `Fin (2 * m) ≃ Fin (2 * m' + 2 * d)`
  let eQutrit : Fin (2 * m' + 2 * d) ≃ Fin (2 * m) :=
    (finSumFinEquiv (m := 2 * m') (n := 2 * d)).symm.trans
      (((Equiv.sumCongr (pairEquiv m').symm (pairEquiv d).symm).trans
        (Equiv.sumProdDistrib (Fin m') (Fin d) (Fin 2)).symm).trans
        ((Equiv.prodCongr eSplit (Equiv.refl (Fin 2))).trans (pairEquiv m)))
  let eFin : Fin (2 * m) ≃ Fin (2 * m) :=
    (finCongr hsum_m.symm).trans eQutrit
  let u0Vec : Fin (3 ^ (2 * d)) → ℂ := d4Vec (fun _ => D1Atom.u0)
  let baseVec : Fin (3 ^ (2 * m)) → ℂ :=
    fun idx => prodVecAppend (pairDepthVec m' depth') u0Vec
      ((digitsP 3 (2 * m' + 2 * d)).symm (fun q => digitsP 3 (2 * m) idx (finCongr hsum_m q)))
  -- Relate `childVec depth c` directly via permutation `eQutrit` to `prodVecAppend (pairDepthVec m' depth') u0Vec`
  have hfactor : ∀ idx : Fin (3 ^ (2 * m)),
      childVec depth c idx =
        prodVecAppend (pairDepthVec m' depth') u0Vec
          ((digitsP 3 (2 * m' + 2 * d)).symm (fun q => digitsP 3 (2 * m) idx (eQutrit q))) := by
    intro idx
    unfold childVec prodVecAppend pairDepthVec u0Vec d4Vec
    simp only [Equiv.apply_symm_apply]
    rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      have hne1 : c (eAct a).1 ≠ 1 := by
        have hmem := (eAct a).2
        simp [actSet, deadSet] at hmem
        exact hmem
      have hq0 : eQutrit (Fin.castAdd (2 * d) (pairEquiv m' (a, 0))) =
          pairEquiv m (eSplit (Sum.inl a), 0) := by
        simp [eQutrit]
      have hq1 : eQutrit (Fin.castAdd (2 * d) (pairEquiv m' (a, 1))) =
          pairEquiv m (eSplit (Sum.inl a), 1) := by
        simp [eQutrit]
      rw [hq0, hq1]
      dsimp only [eSplit, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk,
        Sum.elim_inl, depth']
      rcases zmod3_cases (c (eAct a).1) with hc | hc | hc
      · rw [hc]; simp [show (0 : ZMod 3) ≠ 2 by decide]
      · exact absurd hc hne1
      · rw [hc, if_pos rfl, show (2 : ZMod 3) + 2 = 1 by decide, FInd_one_rotR_iter]
    · rw [← Equiv.prod_comp (pairEquiv d), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hc1 : c (eDead b).1 = 1 := by
        exact (Finset.mem_filter.mp (eDead b).2).2
      have hq0 : eQutrit (Fin.natAdd (2 * m') (pairEquiv d (b, 0))) =
          pairEquiv m (eSplit (Sum.inr b), 0) := by
        simp [eQutrit]
      have hq1 : eQutrit (Fin.natAdd (2 * m') (pairEquiv d (b, 1))) =
          pairEquiv m (eSplit (Sum.inr b), 1) := by
        simp [eQutrit]
      rw [Fin.prod_univ_two, hq0, hq1]
      dsimp only [eSplit, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_mk,
        Sum.elim_inr]
      rw [hc1, show (2 : ZMod 3) + 1 = 0 by decide, FInd_zero_rotR_iter]
  -- Transfer `d4Rank` across `finCongr hsum_m` and `eFin`
  have hne_app : (DecompCards (IsD4Prod (n := 2 * m' + 2 * d))
      (prodVecAppend (pairDepthVec m' depth') u0Vec)).Nonempty := by
    obtain ⟨_, S₁, _, hs₁, hsp₁⟩ := d4Decomp_pairDepthVec m' depth'
    have h2 : (DecompCards (IsD4Prod (n := 2 * d)) u0Vec).Nonempty := d4Decomp_d4Vec _
    obtain ⟨_, S₂, _, hs₂, hsp₂⟩ := h2
    let S := (S₁ ×ˢ S₂).image (fun p => prodVecAppend p.1 p.2)
    refine ⟨S.card, S, rfl, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.mp hτ
      exact (hs₁ σ₁ (Finset.mem_product.mp hp).1).append (hs₂ σ₂ (Finset.mem_product.mp hp).2)
    · rw [Finsupp.mem_span_iff_linearCombination] at hsp₁ hsp₂
      obtain ⟨c₁, hc₁⟩ := hsp₁; obtain ⟨c₂, hc₂⟩ := hsp₂
      have heq : prodVecAppend (pairDepthVec m' depth') u0Vec =
          ∑ x ∈ c₁.support, ∑ y ∈ c₂.support, (c₁ x * c₂ y) • prodVecAppend x.1 y.1 := by
        rw [← hc₁, ← hc₂]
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
  have hcast : ∀ (S : Finset (Fin (3 ^ (2 * m' + 2 * d)) → ℂ)),
      (∀ σ ∈ S, IsD4Prod σ) →
      prodVecAppend (pairDepthVec m' depth') u0Vec ∈ Submodule.span ℂ (↑S : Set _) →
      ∃ T : Finset (Fin (3 ^ (2 * m)) → ℂ),
        T.card ≤ S.card ∧ (∀ τ ∈ T, IsD4Prod τ) ∧
        childVec depth c ∈ Submodule.span ℂ (↑T : Set _) := by
    intro S hS hspan
    let lift : (Fin (3 ^ (2 * m' + 2 * d)) → ℂ) →ₗ[ℂ] (Fin (3 ^ (2 * m)) → ℂ) :=
      { toFun := fun v idx =>
          v ((digitsP 3 (2 * m' + 2 * d)).symm (fun q => digitsP 3 (2 * m) idx (eQutrit q)))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨S.image lift, Finset.card_image_le, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
      obtain ⟨atoms, rfl⟩ := hS σ hσ
      refine ⟨fun i => atoms (eQutrit.symm i), ?_⟩
      funext idx
      simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, d4Vec, Equiv.apply_symm_apply]
      exact (Equiv.prod_comp eQutrit.symm (fun q => d1Vec (atoms q) (digitsP 3 (2 * m) idx (eQutrit q)))).symm.trans (by simp)
    · have hch : childVec depth c = lift (prodVecAppend (pairDepthVec m' depth') u0Vec) := by
        funext idx; exact hfactor idx
      rw [hch]
      have hm := Submodule.apply_mem_span_image_of_mem_span lift hspan
      simpa [Finset.coe_image] using hm
  obtain ⟨S, hScard, hSstab, hSspan⟩ := Nat.sInf_mem hne_app
  obtain ⟨T, hTle, hTstab, hTspan⟩ := hcast S hSstab hSspan
  refine ⟨depth', ⟨T.card, T, rfl, hTstab, hTspan⟩, ?_⟩
  have h1 : d4Rank (childVec depth c) ≤ d4Rank (prodVecAppend (pairDepthVec m' depth') u0Vec) := by
    have hle1 : d4Rank (childVec depth c) ≤ T.card := stabRank_le_of_decomp hTstab hTspan
    have hle2 : T.card ≤ S.card := hTle
    change d4Rank (childVec depth c) ≤ sInf (DecompCards IsD4Prod (prodVecAppend (pairDepthVec m' depth') u0Vec))
    omega
  have h2 := d4Rank_append_le (d4Decomp_pairDepthVec m' depth') (d4Decomp_d4Vec (fun _ : Fin (2 * d) => D1Atom.u0))
  have h3 : d4Rank u0Vec ≤ 1 := d4Rank_d4Vec_le _
  exact le_trans h1 (le_trans h2 (by simpa using Nat.mul_le_mul_left _ h3))

/-- Master systematic-code rank inequality:
    `d4Rank (pairDepthVec m depth) ≤ 3^(m - k) + ∑_{u ≠ 0} d4Rank (childVec depth (u ᵥ* C.G))`. -/
theorem d4Rank_pairDepthVec_le_of_sysCode {k m : ℕ} (C : SysCode k m) (depth : Fin m → ℕ) :
    d4Rank (pairDepthVec m depth) ≤
      3 ^ (m - k) + ∑ u ∈ (Finset.univ.erase (0 : Fin k → ZMod 3)),
        d4Rank (childVec depth (u ᵥ* C.G)) := by
  classical
  -- Express `pairDepthVec m depth` as `fourierPart - childSum`
  let fourierAtom : (C.nonPiv → ZMod 3) → Fin (3 ^ (2 * m)) → ℂ := fun b =>
    d4Vec (fun q : Fin (2 * m) =>
      let i := ((pairEquiv m).symm q).1
      D1Atom.uPhase (C.dualVec b i * (2 : ZMod 3) ^ depth i))
  let fourierCoeff : (C.nonPiv → ZMod 3) → ℂ := fun b =>
    (1 / 3 : ℂ) ^ (m - k) * omega3 ^ (∑ i : Fin m, C.dualVec b i).val
  let fourierPart : Fin (3 ^ (2 * m)) → ℂ :=
    ∑ b : C.nonPiv → ZMod 3, fourierCoeff b • fourierAtom b
  let childSum : Fin (3 ^ (2 * m)) → ℂ :=
    ∑ u ∈ (Finset.univ.erase (0 : Fin k → ZMod 3)), (-1 : ℂ) • childVec depth (u ᵥ* C.G)
  have hid : pairDepthVec m depth = fourierPart + childSum := by
    funext idx
    let w : Fin m → ZMod 3 := fun i =>
      qForm (rotR^[depth i]
        (digitsP 3 (2 * m) idx (pairEquiv m (i, 0)),
         digitsP 3 (2 * m) idx (pairEquiv m (i, 1)))) - 2
    have hF := C.fourier_indicator w
    -- Rewrite LHS of `hF` to `fourierPart idx`
    have hlhs : (1 / 3 : ℂ) ^ (m - k) * ∑ b : C.nonPiv → ZMod 3,
        omega3 ^ (∑ i : Fin m, C.dualVec b i * w i).val = fourierPart idx := by
      simp only [fourierPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourierCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc]
      congr 1
      have hterm : omega3 ^ (∑ i : Fin m, C.dualVec b i * w i).val =
          omega3 ^ (∑ i : Fin m, C.dualVec b i).val *
            ∏ i : Fin m, omega3 ^ (C.dualVec b i * (w i + 2)).val := by
        rw [← omega3_pow_zmod_sum, ← omega3_pow_zmod_add]
        congr 2
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h3 : (3 : ZMod 3) = 0 := by decide
        have h21 : (1 : ZMod 3) + 2 = 0 := by decide
        have hkey : C.dualVec b i + C.dualVec b i * (w i + 2) = C.dualVec b i * w i := by
          calc C.dualVec b i + C.dualVec b i * (w i + 2)
              = C.dualVec b i * w i + C.dualVec b i * (1 + 2) := by ring
            _ = C.dualVec b i * w i := by rw [h21, mul_zero, add_zero]
        exact hkey.symm
      rw [hterm]
      congr 1
      unfold fourierAtom d4Vec
      rw [← Equiv.prod_comp (pairEquiv m), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      simp only [Equiv.symm_apply_apply, w, sub_add_cancel]
      exact omega3_pow_qForm_rotR_iter (C.dualVec b i) (depth i) _
    -- Rewrite RHS of `hF` as `pairDepthVec m depth idx + ∑_{u ≠ 0} childVec depth (u ᵥ* C.G) idx`
    have hchild_ind : ∀ u : Fin k → ZMod 3,
        (if w = u ᵥ* C.G then (1 : ℂ) else 0) = childVec depth (u ᵥ* C.G) idx := by
      intro u
      unfold childVec FInd
      by_cases hw : w = u ᵥ* C.G
      · rw [if_pos hw]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have hi := congrFun hw i
        dsimp only [w] at hi
        rw [if_pos (by linear_combination hi)]
      · rw [if_neg hw]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [if_neg]
        intro heq
        apply hi₀
        dsimp only [w]
        linear_combination heq
    have hzero : childVec depth ((0 : Fin k → ZMod 3) ᵥ* C.G) idx = pairDepthVec m depth idx := by
      simp [childVec, pairDepthVec]
    have hrhs : ∑ u : Fin k → ZMod 3, (if w = u ᵥ* C.G then (1 : ℂ) else 0) =
        pairDepthVec m depth idx - childSum idx := by
      simp_rw [hchild_ind]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → ZMod 3)), hzero]
      simp only [childSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul,
        Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [hlhs, hrhs] at hF
    simp only [Pi.add_apply]
    linear_combination -hF
  have hne_f : (DecompCards (IsD4Prod (n := 2 * m)) fourierPart).Nonempty := by
    refine d4Decomp_sum Finset.univ _ fun b _ => d4Decomp_smul _ (d4Decomp_d4Vec _)
  have hne_c : ∀ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
      (DecompCards (IsD4Prod (n := 2 * m)) ((-1 : ℂ) • childVec depth (u ᵥ* C.G))).Nonempty := by
    intro u _
    exact d4Decomp_smul _ (childVec_d4Rank_le depth (u ᵥ* C.G)).choose_spec.1
  have hne_cs : (DecompCards (IsD4Prod (n := 2 * m)) childSum).Nonempty :=
    d4Decomp_sum _ _ hne_c
  have hr_f : d4Rank fourierPart ≤ 3 ^ (m - k) := by
    have h := stabRank_le_of_family (IsStab := IsD4Prod) fourierAtom fourierCoeff
      (fun b => ⟨_, rfl⟩) (ψ := fourierPart) rfl
    simpa [Fintype.card_fun, ZMod.card, C.card_nonPiv] using h
  have hr_c : d4Rank childSum ≤
      ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3), d4Rank (childVec depth (u ᵥ* C.G)) := by
    refine le_trans (d4Rank_sum_le _ _ hne_c) (Finset.sum_le_sum fun u _ => ?_)
    exact d4Rank_smul_le (-1) (childVec_d4Rank_le depth (u ᵥ* C.G)).choose_spec.1
  rw [hid]
  exact le_trans (d4Rank_add_le hne_f hne_cs) (Nat.add_le_add hr_f hr_c)

/-! ### 4. Tang's cubic root `y₀` (`y₀³ = 3 y₀ + 6`) and numeric bounds -/

private theorem exists_y0 : ∃ y : ℝ, 2 < y ∧ y < 3 ∧ y ^ 3 = 3 * y + 6 := by
  let f : ℝ → ℝ := fun y => y ^ 3 - 3 * y - 6
  have hcont : ContinuousOn f (Set.Icc 2 3) := by fun_prop
  have hf2 : f 2 ≤ 0 := by norm_num [f]
  have hf3 : 0 ≤ f 3 := by norm_num [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 2) (f 3) := ⟨hf2, hf3⟩
  obtain ⟨y, hyIcc, hy0⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont hmem
  have h2 : 2 < y := by
    rcases lt_or_eq_of_le hyIcc.1 with h | h
    · exact h
    · subst h; norm_num [f] at hy0
  have h3 : y < 3 := by
    rcases lt_or_eq_of_le hyIcc.2 with h | h
    · exact h
    · subst h; norm_num [f] at hy0
  exact ⟨y, h2, h3, by dsimp only [f] at hy0; linarith⟩

/-- Unique real root `y₀ ∈ (2, 3)` of Tang's cubic `y³ = 3 y + 6`. -/
noncomputable def tangY0 : ℝ := Classical.choose exists_y0

theorem tangY0_gt_two : (2 : ℝ) < tangY0 := (Classical.choose_spec exists_y0).1
theorem tangY0_lt_three : tangY0 < (3 : ℝ) := (Classical.choose_spec exists_y0).2.1
theorem tangY0_cubed : tangY0 ^ 3 = 3 * tangY0 + 6 := (Classical.choose_spec exists_y0).2.2
theorem tangY0_pos : 0 < tangY0 := by linarith [tangY0_gt_two]

private theorem cubic_strict_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    a ^ 3 - 3 * a - 6 < b ^ 3 - 3 * b - 6 := by
  have hdiff : (b ^ 3 - 3 * b - 6) - (a ^ 3 - 3 * a - 6) =
      (b - a) * (b ^ 2 + a * b + a ^ 2 - 3) := by ring
  have hpos : 0 < b ^ 2 + a * b + a ^ 2 - 3 := by nlinarith
  nlinarith

theorem tangY0_gt_of_cubic_neg {r : ℝ} (_hr1 : 1 ≤ r) (hr : r ^ 3 - 3 * r - 6 < 0) :
    r < tangY0 := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h := cubic_strict_mono (by linarith [tangY0_gt_two]) hlt
    linarith [tangY0_cubed]
  · rw [← heq] at hr; linarith [tangY0_cubed]

theorem tangY0_lt_of_cubic_pos {r : ℝ} (hr : 0 < r ^ 3 - 3 * r - 6) :
    tangY0 < r := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · by_cases hr1 : 1 ≤ r
    · have h' := cubic_strict_mono hr1 hlt
      linarith [tangY0_cubed]
    · have hlt1 : r < 1 := by linarith
      have hr_cube : r ^ 3 - 3 * r - 6 ≤ 0 := by
        by_cases hneg : r ≤ -2
        · nlinarith [sq_nonneg (r + 1)]
        · have : r ^ 3 - 3 * r - 6 = (r - 2) * (r ^ 2 + 2 * r + 1) - 4 := by ring
          nlinarith [sq_nonneg (r + 1)]
      linarith
  · rw [heq] at hr; linarith [tangY0_cubed]

/-- Tight 11-digit rational bracket on `tangY0`: `2.3553013976 < y₀ < 2.3553013977`. -/
theorem tangY0_gt_lo : (23553013976 : ℝ) / 10000000000 < tangY0 :=
  tangY0_gt_of_cubic_neg (by norm_num) (by norm_num)

theorem tangY0_lt_hi : tangY0 < (23553013977 : ℝ) / 10000000000 :=
  tangY0_lt_of_cubic_pos (by norm_num)

/-- Key algebraic identity `9 * ((1 + 2 / y₀) / 3) = y₀²`. -/
theorem tang_h_eq : (1 + 2 / tangY0) / 3 = tangY0 ^ 2 / 9 := by
  have hy : tangY0 ≠ 0 := tangY0_pos.ne'
  have hc : tangY0 ^ 3 = 3 * tangY0 + 6 := tangY0_cubed
  field_simp [hy]
  linarith

/-- Key inequality `3 * j / y₀ = (2 + 1 / y₀) / y₀ < 9 / 8`. -/
theorem tang_ratio_lt : 3 * ((2 + 1 / tangY0) / 3) / tangY0 < 9 / 8 := by
  have hy : 0 < tangY0 := tangY0_pos
  have hlo : (235 : ℝ) / 100 < tangY0 := by linarith [tangY0_gt_lo]
  have hkey : 3 * ((2 + 1 / tangY0) / 3) / tangY0 = (2 * tangY0 + 1) / tangY0 ^ 2 := by
    field_simp [hy.ne']
  rw [hkey, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Pure-kernel numeric exponent proof: `(1 / 2) log₃(y₀) < 389886729 / 10⁹`. -/
theorem tang_prop6_exponent_lt :
    Real.log tangY0 / (2 * Real.log 3) < 389886729 / 1000000000 := by
  have hlog2 := log_bounds_of_ge_one 12 (u := 2) (by norm_num)
  have hlog32 := log_bounds_of_ge_one 8 (u := 3 / 2) (by norm_num)
  have hlogr := log_bounds_of_ge_one 6 (u := 23553013977 / 20000000000) (by norm_num)
  have h3eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hy_hi_eq : Real.log (23553013977 / 10000000000 : ℝ) =
      Real.log 2 + Real.log (23553013977 / 20000000000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlogy : Real.log tangY0 < Real.log (23553013977 / 10000000000) :=
    Real.log_lt_log tangY0_pos tangY0_lt_hi
  have h2_lo : (69314718055 : ℝ) / 100000000000 < Real.log 2 := by
    have h1 := hlog2.1
    unfold artanhSum at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1
    norm_num at h1 ⊢
    linarith
  have h2_hi : Real.log 2 < (69314718057 : ℝ) / 100000000000 := by
    have h2 := hlog2.2
    unfold artanhSum at h2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h2
    norm_num at h2 ⊢
    linarith
  have h32_lo : (40546510810 : ℝ) / 100000000000 < Real.log (3 / 2) := by
    have h1 := hlog32.1
    unfold artanhSum at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1
    norm_num at h1 ⊢
    linarith
  have hr_hi : Real.log (23553013977 / 20000000000) < (16352152076 : ℝ) / 100000000000 := by
    have h2 := hlogr.2
    unfold artanhSum at h2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h2
    norm_num at h2 ⊢
    linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ (by positivity), h3eq]
  linarith [hy_hi_eq, hlogy, h2_lo, h2_hi, h32_lo, hr_hi]

/-! ### 5. Probabilistic code averaging & full `6 y₀^m` induction over `D_{2m}` -/

/-- Coordinate partition `(Fin k × Fin 2) ⊕ (Fin (L - k) × Fin 2) ⊕ Fin e ≃ Fin (2 * L + e)`. -/
def splitCoordEquiv (L e k : ℕ) (hk : k ≤ L) :
    (Fin k × Fin 2) ⊕ (Fin (L - k) × Fin 2) ⊕ Fin e ≃ Fin (2 * L + e) :=
  let h1 : 2 * k + 2 * (L - k) = 2 * L := by omega
  (Equiv.sumAssoc (Fin k × Fin 2) (Fin (L - k) × Fin 2) (Fin e)).symm.trans
    ((((Equiv.sumCongr (pairEquiv k) (pairEquiv (L - k))).trans
      (finSumFinEquiv.trans (finCongr h1))).sumCongr (Equiv.refl (Fin e))).trans
      finSumFinEquiv)

/-- Systematic random-ensemble code `G(vs, w)` of Tang Appendix H.1 for `m = 2 * L + e`, `k ≤ L`. -/
def tangRandCode (L e k : ℕ) (hk : k ≤ L)
    (vs : Fin (L - k) → (Fin k → ZMod 3))
    (w : Fin e → (Fin k → ZMod 3)) : SysCode k (2 * L + e) where
  piv :=
    ⟨fun r => splitCoordEquiv L e k hk (Sum.inl (r, 0)),
     fun r₁ r₂ h => by
       have h' := (splitCoordEquiv L e k hk).injective h
       cases h'; rfl⟩
  G := fun row col =>
    match (splitCoordEquiv L e k hk).symm col with
    | Sum.inl (r, b) =>
      if b = 0 then (if row = r then 1 else 0)
      else (if row = r then 2 else 0)
    | Sum.inr (Sum.inl (p, b)) =>
      if b = 0 then vs p row else -(vs p row)
    | Sum.inr (Sum.inr j) => w j row
  is_sys := fun r r' => by
    simp

/-- For any nonzero message `u ≠ 0`, `deadCount (u ᵥ* G)` decomposes cleanly across the
    `k` systematic pairs, `L - k` random pairs, and `e` extra columns. -/
theorem tangRandCode_deadCount {L e k : ℕ} (hk : k ≤ L)
    (vs : Fin (L - k) → (Fin k → ZMod 3))
    (w : Fin e → (Fin k → ZMod 3))
    (u : Fin k → ZMod 3) :
    deadCount (u ᵥ* (tangRandCode L e k hk vs w).G) =
      (Finset.univ.filter fun r : Fin k => u r ≠ 0).card +
      (Finset.univ.filter fun p : Fin (L - k) => (∑ r : Fin k, u r * vs p r) ≠ 0).card +
      (Finset.univ.filter fun j : Fin e => (∑ r : Fin k, u r * w j r) = 1).card := by
  classical
  let eS := splitCoordEquiv L e k hk
  let c := u ᵥ* (tangRandCode L e k hk vs w).G
  have hc_inl0 : ∀ r : Fin k, (u ᵥ* (tangRandCode L e k hk vs w).G) (eS (Sum.inl (r, 0))) = u r := by
    intro r
    simp [eS, Matrix.vecMul, dotProduct, tangRandCode]
  have hc_inl1 : ∀ r : Fin k, (u ᵥ* (tangRandCode L e k hk vs w).G) (eS (Sum.inl (r, 1))) = 2 * u r := by
    intro r
    simp only [eS, Matrix.vecMul, dotProduct, tangRandCode, Equiv.symm_apply_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ r]
    simp [mul_comm]
  have hc_mid0 : ∀ p : Fin (L - k), (u ᵥ* (tangRandCode L e k hk vs w).G) (eS (Sum.inr (Sum.inl (p, 0)))) = ∑ r, u r * vs p r := by
    intro p; simp [eS, Matrix.vecMul, dotProduct, tangRandCode]
  have hc_mid1 : ∀ p : Fin (L - k), (u ᵥ* (tangRandCode L e k hk vs w).G) (eS (Sum.inr (Sum.inl (p, 1)))) = -(∑ r, u r * vs p r) := by
    intro p
    simp only [eS, Matrix.vecMul, dotProduct, tangRandCode, Equiv.symm_apply_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
  have hc_ext : ∀ j : Fin e, (u ᵥ* (tangRandCode L e k hk vs w).G) (eS (Sum.inr (Sum.inr j))) = ∑ r, u r * w j r := by
    intro j; simp [eS, Matrix.vecMul, dotProduct, tangRandCode]
  -- Count `c i = 1` by summing indicator `if c i = 1 then 1 else 0` over `Fin (2 * L + e)` via `eS`
  rw [deadCount, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← Equiv.sum_comp eS, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_two, hc_inl0, hc_inl1]
    rcases zmod3_cases (u r) with h | h | h <;> rw [h] <;> decide
  · congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_two, hc_mid0, hc_mid1]
      generalize ∑ r : Fin k, u r * vs p r = s
      rcases zmod3_cases s with h | h | h <;> rw [h] <;> decide
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc_ext]

/-- Every nonzero message `u ≠ 0` has at least one dead coordinate (`deadCount ≥ 1`). -/
theorem tangRandCode_deadCount_pos {L e k : ℕ} (hk : k ≤ L)
    (vs : Fin (L - k) → (Fin k → ZMod 3))
    (w : Fin e → (Fin k → ZMod 3))
    {u : Fin k → ZMod 3} (hu : u ≠ 0) :
    0 < deadCount (u ᵥ* (tangRandCode L e k hk vs w).G) := by
  rw [tangRandCode_deadCount]
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hu
  have hpos : 0 < (Finset.univ.filter fun r : Fin k => u r ≠ 0).card :=
    Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
  omega

/-- For any fixed nonzero `u : Fin k → ZMod 3`, the dot product `v ↦ ∑ r, u r * v r` takes each
    value in `ZMod 3` equally often (`3^(k - 1)` times). -/
private theorem sum_dot_zmod3 {k : ℕ} {u : Fin k → ZMod 3} (hu : u ≠ 0) (f : ZMod 3 → ℝ) :
    ∑ v : Fin k → ZMod 3, f (∑ r : Fin k, u r * v r) =
      (3 : ℝ) ^ (k - 1) * (f 0 + f 1 + f 2) := by
  classical
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hu
  -- Equivalence splitting coordinate `r₀` from the remaining `k - 1` coordinates
  let rest := { r : Fin k // r ≠ r₀ }
  let splitV : (Fin k → ZMod 3) ≃ ZMod 3 × (rest → ZMod 3) :=
    { toFun := fun v => (v r₀, fun r => v r.1)
      invFun := fun p r => if h : r = r₀ then p.1 else p.2 ⟨r, h⟩
      left_inv := fun v => funext fun r => by by_cases h : r = r₀ <;> simp [h]
      right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by simp [hr]) }
  rw [← Equiv.sum_comp splitV.symm, Fintype.sum_prod_type_right]
  have hinner : ∀ g : rest → ZMod 3,
      ∑ a : ZMod 3, f (∑ r : Fin k, u r * splitV.symm (a, g) r) = f 0 + f 1 + f 2 := by
    intro g
    let c₀ : ZMod 3 := ∑ r ∈ Finset.univ.erase r₀, u r * splitV.symm (0, g) r
    have hval : ∀ a : ZMod 3,
        ∑ r : Fin k, u r * splitV.symm (a, g) r = u r₀ * a + c₀ := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      congr 1
      · simp [splitV]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        simp [splitV, hne]
    simp_rw [hval]
    -- `a ↦ u r₀ * a + c₀` is a bijection on `ZMod 3` since `u r₀ ≠ 0`
    let bij : ZMod 3 ≃ ZMod 3 :=
      { toFun := fun a => u r₀ * a + c₀
        invFun := fun b => (u r₀)⁻¹ * (b - c₀)
        left_inv := fun a => by
          have : (u r₀)⁻¹ * u r₀ = 1 := inv_mul_cancel₀ hr₀
          calc (u r₀)⁻¹ * (u r₀ * a + c₀ - c₀)
              = ((u r₀)⁻¹ * u r₀) * a := by ring
            _ = a := by rw [this, one_mul]
        right_inv := fun b => by
          have : u r₀ * (u r₀)⁻¹ = 1 := mul_inv_cancel₀ hr₀
          calc u r₀ * ((u r₀)⁻¹ * (b - c₀)) + c₀
              = (u r₀ * (u r₀)⁻¹) * (b - c₀) + c₀ := by ring
            _ = b := by rw [this, one_mul]; ring }
    change ∑ a : ZMod 3, f (bij a) = f 0 + f 1 + f 2
    rw [Equiv.sum_comp bij f, sum_zmod3]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hcard : Fintype.card (rest → ZMod 3) = 3 ^ (k - 1) := by
    rw [Fintype.card_fun, ZMod.card]
    congr 1
    have hrest : Fintype.card rest = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact hrest
  rw [hcard]; push_cast; rfl

/-- Exact averaging bound for Tang's random-ensemble code at `(L, e, k)`:
    there exists a deterministic `(vs, w)` whose child-weight sum is at most
    `6 * y₀^m * ((1 + 2 / y₀)^k - 1) * h^(L - k) * j^e`. -/
theorem exists_tangRandCode_le (L e k : ℕ) (hk : k ≤ L) :
    let m := 2 * L + e
    let h := (1 + 2 / tangY0) / 3
    let j := (2 + 1 / tangY0) / 3
    ∃ (vs : Fin (L - k) → (Fin k → ZMod 3)) (w : Fin e → (Fin k → ZMod 3)),
      ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
          (6 : ℝ) * tangY0 ^ (m - deadCount (u ᵥ* (tangRandCode L e k hk vs w).G)) ≤
        6 * tangY0 ^ m * ((1 + 2 / tangY0) ^ k - 1) * h ^ (L - k) * j ^ e := by
  classical
  intro m h j
  let Ω := (Fin (L - k) → (Fin k → ZMod 3)) × (Fin e → (Fin k → ZMod 3))
  let F : Ω → ℝ := fun ω =>
    ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
      (6 : ℝ) * tangY0 ^ (m - deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G))
  let RHS : ℝ := 6 * tangY0 ^ m * ((1 + 2 / tangY0) ^ k - 1) * h ^ (L - k) * j ^ e
  have hsum_eq : ∑ ω : Ω, F ω = (Fintype.card Ω : ℝ) * RHS := by
    simp only [F]
    rw [Finset.sum_comm]
    -- Compute inner sum for each `u ≠ 0`
    have hinner : ∀ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
        ∑ ω : Ω, (6 : ℝ) * tangY0 ^ (m - deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G)) =
          (Fintype.card Ω : ℝ) *
            (6 * tangY0 ^ m *
              (∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else (1 : ℝ)) *
              h ^ (L - k) * j ^ e) := by
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      -- Rewrite `tangY0 ^ (m - d) = tangY0 ^ m * tangY0⁻¹ ^ d`
      have hterm : ∀ ω : Ω,
          (6 : ℝ) * tangY0 ^ (m - deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G)) =
            (6 * tangY0 ^ m * (∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else 1)) *
              ((∏ p : Fin (L - k), if (∑ r, u r * ω.1 p r) ≠ 0 then tangY0⁻¹ else 1) *
               (∏ q : Fin e, if (∑ r, u r * ω.2 q r) = 1 then tangY0⁻¹ else 1)) := by
        intro ω
        have hd_le : deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G) ≤ m := by
          simpa [deadCount, m] using
            Finset.card_le_univ (Finset.univ.filter fun i : Fin m =>
              (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G) i = 1)
        have hpow_sub : tangY0 ^ (m - deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G)) =
            tangY0 ^ m * (tangY0⁻¹) ^ (deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G)) := by
          have hy := tangY0_pos.ne'
          rw [inv_pow]
          have := pow_add tangY0 (m - deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G))
            (deadCount (u ᵥ* (tangRandCode L e k hk ω.1 ω.2).G))
          rw [Nat.sub_add_cancel hd_le] at this
          field_simp [hy]
          linarith
        rw [hpow_sub, tangRandCode_deadCount, pow_add tangY0⁻¹, pow_add tangY0⁻¹]
        have hp1 : tangY0⁻¹ ^ (Finset.univ.filter fun r : Fin k => u r ≠ 0).card =
            ∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else (1 : ℝ) := by
          rw [← Finset.prod_filter, Finset.prod_const]
        have hp2 : tangY0⁻¹ ^ (Finset.univ.filter fun p : Fin (L - k) => (∑ r, u r * ω.1 p r) ≠ 0).card =
            ∏ p : Fin (L - k), if (∑ r, u r * ω.1 p r) ≠ 0 then tangY0⁻¹ else (1 : ℝ) := by
          rw [← Finset.prod_filter, Finset.prod_const]
        have hp3 : tangY0⁻¹ ^ (Finset.univ.filter fun q : Fin e => (∑ r, u r * ω.2 q r) = 1).card =
            ∏ q : Fin e, if (∑ r, u r * ω.2 q r) = 1 then tangY0⁻¹ else (1 : ℝ) := by
          rw [← Finset.prod_filter, Finset.prod_const]
        rw [hp1, hp2, hp3]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Fintype.prod_sum (fun (_ : Fin (L - k)) (v : Fin k → ZMod 3) =>
            if (∑ r, u r * v r) ≠ 0 then tangY0⁻¹ else (1 : ℝ)),
          ← Fintype.prod_sum (fun (_ : Fin e) (v : Fin k → ZMod 3) =>
            if (∑ r, u r * v r) = 1 then tangY0⁻¹ else (1 : ℝ))]
      have hpair : ∀ _ : Fin (L - k),
          ∑ v : Fin k → ZMod 3, (if (∑ r, u r * v r) ≠ 0 then tangY0⁻¹ else (1 : ℝ)) =
            (3 : ℝ) ^ k * h := by
        intro _
        rw [sum_dot_zmod3 hu0 (fun s => if s ≠ 0 then tangY0⁻¹ else (1 : ℝ))]
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          exact hu0 (funext fun r => Fin.elim0 r)
        have h3k : (3 : ℝ) ^ (k - 1) * 3 = (3 : ℝ) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        have hval : (if (0 : ZMod 3) ≠ 0 then tangY0⁻¹ else (1 : ℝ)) +
            (if (1 : ZMod 3) ≠ 0 then tangY0⁻¹ else 1) +
            (if (2 : ZMod 3) ≠ 0 then tangY0⁻¹ else 1) = 3 * h := by
          simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide, h, div_eq_mul_inv]
          ring
        rw [hval, ← mul_assoc, h3k]
      have hext : ∀ _ : Fin e,
          ∑ v : Fin k → ZMod 3, (if (∑ r, u r * v r) = 1 then tangY0⁻¹ else (1 : ℝ)) =
            (3 : ℝ) ^ k * j := by
        intro _
        rw [sum_dot_zmod3 hu0 (fun s => if s = 1 then tangY0⁻¹ else (1 : ℝ))]
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          exact hu0 (funext fun r => Fin.elim0 r)
        have h3k : (3 : ℝ) ^ (k - 1) * 3 = (3 : ℝ) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        have hval : (if (0 : ZMod 3) = 1 then tangY0⁻¹ else (1 : ℝ)) +
            (if (1 : ZMod 3) = 1 then tangY0⁻¹ else 1) +
            (if (2 : ZMod 3) = 1 then tangY0⁻¹ else 1) = 3 * j := by
          simp only [show (0 : ZMod 3) ≠ 1 by decide, ↓reduceIte,
            show (2 : ZMod 3) ≠ 1 by decide, j, div_eq_mul_inv]
          ring
        rw [hval, ← mul_assoc, h3k]
      have hp_prod : (∏ p : Fin (L - k), ∑ v : Fin k → ZMod 3,
            if (∑ r, u r * v r) ≠ 0 then tangY0⁻¹ else (1 : ℝ)) = ((3 : ℝ) ^ k * h) ^ (L - k) := by
        trans ∏ _ : Fin (L - k), ((3 : ℝ) ^ k * h)
        · exact Finset.prod_congr rfl fun p _ => hpair p
        · simp [Finset.prod_const]
      have he_prod : (∏ q : Fin e, ∑ v : Fin k → ZMod 3,
            if (∑ r, u r * v r) = 1 then tangY0⁻¹ else (1 : ℝ)) = ((3 : ℝ) ^ k * j) ^ e := by
        trans ∏ _ : Fin e, ((3 : ℝ) ^ k * j)
        · exact Finset.prod_congr rfl fun q _ => hext q
        · simp [Finset.prod_const]
      rw [hp_prod, he_prod, mul_pow, mul_pow]
      have hcardΩ : (Fintype.card Ω : ℝ) = ((3 : ℝ) ^ k) ^ (L - k) * ((3 : ℝ) ^ k) ^ e := by
        dsimp only [Ω]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        push_cast; rfl
      rw [hcardΩ]
      ring
    rw [Finset.sum_congr rfl hinner]
    -- Factor out `(Fintype.card Ω : ℝ) * 6 * tangY0 ^ m * h ^ (L - k) * j ^ e`
    have hsum_u : ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
        (∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else (1 : ℝ)) =
        (1 + 2 / tangY0) ^ k - 1 := by
      have hall : ∑ u : Fin k → ZMod 3,
          (∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else (1 : ℝ)) = (1 + 2 / tangY0) ^ k := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (a : ZMod 3) => if a ≠ 0 then tangY0⁻¹ else (1 : ℝ))]
        have h1 : ∀ _ : Fin k,
            ∑ a : ZMod 3, (if a ≠ 0 then tangY0⁻¹ else (1 : ℝ)) = 1 + 2 / tangY0 := by
          intro _
          rw [sum_zmod3]
          simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide, div_eq_mul_inv]
          ring
        trans ∏ _ : Fin k, (1 + 2 / tangY0)
        · exact Finset.prod_congr rfl fun r _ => h1 r
        · simp [Finset.prod_const]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → ZMod 3))] at hall
      have h0 : (∏ r : Fin k, if (0 : Fin k → ZMod 3) r ≠ 0 then tangY0⁻¹ else (1 : ℝ)) = 1 := by
        exact Finset.prod_eq_one fun r _ => by simp
      rw [h0] at hall
      linarith
    have hfact : ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
        (Fintype.card Ω : ℝ) *
          (6 * tangY0 ^ m * (∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else (1 : ℝ)) *
            h ^ (L - k) * j ^ e) =
        ((Fintype.card Ω : ℝ) * 6 * tangY0 ^ m * h ^ (L - k) * j ^ e) *
          ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
            (∏ r : Fin k, if u r ≠ 0 then tangY0⁻¹ else (1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hfact, hsum_u]
    dsimp only [RHS]
    ring
  -- By averaging, some `ω : Ω` achieves `F ω ≤ RHS`
  by_contra hnone
  push Not at hnone
  have hgt : (Fintype.card Ω : ℝ) * RHS < ∑ ω : Ω, F ω := by
    have hcard_pos : (Finset.univ : Finset Ω).Nonempty := ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hcard_pos (fun (ω : Ω) _ => show RHS < F ω from hnone ω.1 ω.2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    exact hlt
  linarith

/-- **Headline Track A Induction Theorem (Tang Prop. 6 Pure-Product Closure over `D_{2m}`):**
    For EVERY `m : ℕ` and EVERY depth vector `depth : Fin m → ℕ`,
    `(d4Rank (pairDepthVec m depth) : ℝ) ≤ 6 * tangY0 ^ m`. -/
theorem d4Rank_pairDepthVec_le_six_mul_y0_pow :
    ∀ (m : ℕ) (depth : Fin m → ℕ), (d4Rank (pairDepthVec m depth) : ℝ) ≤ 6 * tangY0 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro depth
    obtain ⟨L, e, hme, he2⟩ : ∃ L e, m = 2 * L + e ∧ (e = 0 ∨ e = 1) :=
      ⟨m / 2, m % 2, by omega, by omega⟩
    subst hme
    let h := (1 + 2 / tangY0) / 3
    let j := (2 + 1 / tangY0) / 3
    let c := max (1 : ℝ) (3 * j / tangY0)
    have hc_ge1 : 1 ≤ c := le_max_left _ _
    have hc_lt : c < 9 / 8 := max_lt (by norm_num) tang_ratio_lt
    have hc_pos : 0 < c := by linarith
    let z := Real.sqrt (6 * c) * tangY0 ^ (2 * L + e)
    have hz_pos : 0 < z := mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos tangY0_pos _)
    -- Case 1: `z ≥ 3^m` → direct Fourier expansion (`3^m` terms)
    by_cases hdirect : (3 : ℝ) ^ (2 * L + e) ≤ z
    · have h3m : (d4Rank (pairDepthVec (2 * L + e) depth) : ℝ) ≤ (3 : ℝ) ^ (2 * L + e) := by
        exact_mod_cast d4Rank_pairDepthVec_le_three_pow (2 * L + e) depth
      have hsqrt_le : Real.sqrt (6 * c) ≤ 6 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by linarith⟩
      have hz_le : z ≤ 6 * tangY0 ^ (2 * L + e) := by
        dsimp only [z]
        exact mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg tangY0_pos.le _)
      linarith
    -- Case 2: `z < 3^m` → choose integer `k ∈ [0, L]` with `D = 3^(m - k)` near `z`
    · push Not at hdirect
      -- First prove `3^(2 * L + e - L) ≤ z`
      have hlo_z : (3 : ℝ) ^ (2 * L + e - L) ≤ z := by
        have hy2_gt3 : (3 : ℝ) < tangY0 ^ 2 := by nlinarith [tangY0_gt_two]
        have h6c_ge6 : (6 : ℝ) ≤ 6 * c := by linarith
        rcases he2 with he0 | he1
        · subst he0
          have hmL : 2 * L + 0 - L = L := by omega
          rw [hmL]
          dsimp only [z]
          rw [add_zero, pow_mul]
          have h1 : (3 : ℝ) ^ L ≤ (tangY0 ^ 2) ^ L := pow_le_pow_left₀ (by norm_num) hy2_gt3.le L
          have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (6 * c) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ tangY0 ^ 2) L]
        · subst he1
          have hmL : 2 * L + 1 - L = L + 1 := by omega
          rw [hmL, pow_succ]
          dsimp only [z]
          rw [pow_add, pow_mul, pow_one]
          have h1 : (3 : ℝ) ^ L ≤ (tangY0 ^ 2) ^ L := pow_le_pow_left₀ (by norm_num) hy2_gt3.le L
          have h2 : (3 : ℝ) ≤ Real.sqrt (6 * c) * tangY0 := by
            have hs : (2 : ℝ) ≤ Real.sqrt (6 * c) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
            nlinarith [tangY0_gt_two]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ tangY0 ^ 2) L]
      -- Find `k ∈ {0, ..., L}` such that `D = 3^(2 * L + e - k)` satisfies `z / √3 ≤ D ≤ z * √3`
      have hex_k : ∃ k : ℕ, k ≤ L ∧
          z / Real.sqrt 3 ≤ (3 : ℝ) ^ (2 * L + e - k) ∧ (3 : ℝ) ^ (2 * L + e - k) ≤ z * Real.sqrt 3 := by
        let S := (Finset.range (L + 1)).filter fun k => (3 : ℝ) ^ (2 * L + e - k) ≤ z * Real.sqrt 3
        have hL_mem : L ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have hs1 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          nlinarith
        let k := S.min' ⟨L, hL_mem⟩
        have hk_mem : k ∈ S := Finset.min'_mem S ⟨L, hL_mem⟩
        have hk_leL : k ≤ L := by
          have := (Finset.mem_filter.mp hk_mem).1
          rw [Finset.mem_range] at this; omega
        have hk_ub : (3 : ℝ) ^ (2 * L + e - k) ≤ z * Real.sqrt 3 := (Finset.mem_filter.mp hk_mem).2
        refine ⟨k, hk_leL, ?_, hk_ub⟩
        by_cases hk0 : k = 0
        · rw [hk0, Nat.sub_zero]
          have hs1 : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          nlinarith
        · have hk1_lt : k - 1 < k := by omega
          have hk1_not : k - 1 ∉ S := fun hmem =>
            not_le_of_gt hk1_lt (Finset.min'_le S (k - 1) hmem)
          have hk1_gt : z * Real.sqrt 3 < (3 : ℝ) ^ (2 * L + e - (k - 1)) := by
            by_contra hle
            push Not at hle
            exact hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
          have hm_step : 2 * L + e - (k - 1) = (2 * L + e - k) + 1 := by omega
          rw [hm_step, pow_succ] at hk1_gt
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      obtain ⟨k, hkL, hD_lo, hD_hi⟩ := hex_k
      -- Obtain deterministic code `(vs, w)` via averaging
      obtain ⟨vs, w, havg⟩ := exists_tangRandCode_le L e k hkL
      let C := tangRandCode L e k hkL vs w
      have hcode := d4Rank_pairDepthVec_le_of_sysCode C depth
      have hcode_real : (d4Rank (pairDepthVec (2 * L + e) depth) : ℝ) ≤
          (3 : ℝ) ^ (2 * L + e - k) +
            ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
              (d4Rank (childVec depth (u ᵥ* C.G)) : ℝ) := by
        exact_mod_cast hcode
      have hchild_le : ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
          (d4Rank (childVec depth (u ᵥ* C.G)) : ℝ) ≤
          ∑ u ∈ Finset.univ.erase (0 : Fin k → ZMod 3),
            (6 : ℝ) * tangY0 ^ (2 * L + e - deadCount (u ᵥ* C.G)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have hd_pos : 0 < deadCount (u ᵥ* C.G) := tangRandCode_deadCount_pos hkL vs w hu0
        have hlt_m : 2 * L + e - deadCount (u ᵥ* C.G) < 2 * L + e := by
          have : 0 < 2 * L + e := by
            have hk_pos : 0 < k := by
              by_contra hk0
              have hk0' : k = 0 := by omega
              subst hk0'
              exact hu0 (funext fun r => Fin.elim0 r)
            omega
          omega
        obtain ⟨depth', _, hle_child⟩ := childVec_d4Rank_le depth (u ᵥ* C.G)
        have hih := ih (2 * L + e - deadCount (u ᵥ* C.G)) hlt_m depth'
        have hle_r : (d4Rank (childVec depth (u ᵥ* C.G)) : ℝ) ≤
            (d4Rank (pairDepthVec (2 * L + e - deadCount (u ᵥ* C.G)) depth') : ℝ) := by
          exact_mod_cast hle_child
        exact le_trans hle_r hih
      -- Now simplify `6 * y₀^m * ((1 + 2/y₀)^k - 1) * h^(L - k) * j^e ≤ z^2 / D`
      let D : ℝ := (3 : ℝ) ^ (2 * L + e - k)
      have hD_pos : 0 < D := by positivity
      have hsecond_le : 6 * tangY0 ^ (2 * L + e) * ((1 + 2 / tangY0) ^ k - 1) *
          h ^ (L - k) * j ^ e ≤ z ^ 2 / D := by
        have hypos : 0 < tangY0 := tangY0_pos
        have hh_pos : 0 < h := by dsimp only [h]; positivity
        have hj_pos : 0 < j := by dsimp only [j]; positivity
        have hstep1 : (1 + 2 / tangY0) ^ k - 1 ≤ (3 * h) ^ k := by
          have : 1 + 2 / tangY0 = 3 * h := by dsimp only [h]; ring
          rw [this]; linarith
        have hstep2 : 6 * tangY0 ^ (2 * L + e) * ((1 + 2 / tangY0) ^ k - 1) *
            h ^ (L - k) * j ^ e ≤
            6 * tangY0 ^ (2 * L + e) * (3 * h) ^ k * h ^ (L - k) * j ^ e := by
          have hnonneg1 : 0 ≤ 6 * tangY0 ^ (2 * L + e) := by positivity
          have hnonneg2 : 0 ≤ h ^ (L - k) := by positivity
          have hnonneg3 : 0 ≤ j ^ e := by positivity
          have h1' := mul_le_mul_of_nonneg_left hstep1 hnonneg1
          have h2' := mul_le_mul_of_nonneg_right h1' hnonneg2
          exact mul_le_mul_of_nonneg_right h2' hnonneg3
        have h9h : h = tangY0 ^ 2 / 9 := tang_h_eq
        have hcomb : 6 * tangY0 ^ (2 * L + e) * (3 * h) ^ k * h ^ (L - k) * j ^ e =
            6 * tangY0 ^ (2 * (2 * L + e)) * (3 * j / tangY0) ^ e / D := by
          have hhl : h ^ k * h ^ (L - k) = h ^ L := by
            rw [← pow_add, Nat.add_sub_of_le hkL]
          have hrearr : 6 * tangY0 ^ (2 * L + e) * (3 * h) ^ k * h ^ (L - k) * j ^ e =
              6 * tangY0 ^ (2 * L + e) * (3 : ℝ) ^ k * (h ^ k * h ^ (L - k)) * j ^ e := by
            rw [mul_pow]; ring
          rw [hrearr, hhl, h9h, div_pow, ← pow_mul]
          have h9L : (9 : ℝ) ^ L = (3 : ℝ) ^ (2 * L) := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
          rw [h9L]
          have hD_split : D = (3 : ℝ) ^ (2 * L - k) * (3 : ℝ) ^ e := by
            dsimp only [D]
            rw [← pow_add, show 2 * L - k + e = 2 * L + e - k by omega]
          have h3pow : (3 : ℝ) ^ k * (3 : ℝ) ^ (2 * L - k) = (3 : ℝ) ^ (2 * L) := by
            rw [← pow_add, show k + (2 * L - k) = 2 * L by omega]
          have hy_ne : tangY0 ≠ 0 := tangY0_pos.ne'
          rw [hD_split]
          rcases he2 with he0 | he1
          · subst he0
            simp only [add_zero, pow_zero, mul_one]
            rw [show 2 * (2 * L) = 2 * L + 2 * L by omega, pow_add]
            field_simp [hy_ne]
            rw [← h3pow]
            try ring
          · subst he1
            simp only [pow_one]
            rw [show 2 * (2 * L + 1) = (2 * L + 1) + 2 * L + 1 by omega, pow_add, pow_add, pow_one]
            field_simp [hy_ne]
            rw [← h3pow]
            try ring
        have hratio_le : (3 * j / tangY0) ^ e ≤ c := by
          rcases he2 with he0 | he1
          · subst he0; simp [hc_ge1]
          · subst he1; simp [c]
        have hz2 : z ^ 2 = 6 * c * tangY0 ^ (2 * (2 * L + e)) := by
          dsimp only [z]
          rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (2 * L + e) 2]
        rw [hz2]
        refine le_trans hstep2 ?_
        rw [hcomb]
        apply div_le_div_of_nonneg_right _ hD_pos.le
        nlinarith [pow_nonneg tangY0_pos.le (2 * (2 * L + e))]
      -- Finally `D + z^2 / D ≤ z * (√3 + 1 / √3) ≤ 6 * y₀^m`
      have hquad : D + z ^ 2 / D ≤ z * (Real.sqrt 3 + 1 / Real.sqrt 3) := by
        have hsq3 : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
        have hprod : (D - z / Real.sqrt 3) * (z * Real.sqrt 3 - D) ≥ 0 :=
          mul_nonneg (by linarith) (by linarith)
        have hexp : D * (z * (Real.sqrt 3 + 1 / Real.sqrt 3) - (D + z ^ 2 / D)) =
            (D - z / Real.sqrt 3) * (z * Real.sqrt 3 - D) := by
          field_simp [hD_pos.ne', hsq3.ne']
          ring
        have hnonneg : 0 ≤ z * (Real.sqrt 3 + 1 / Real.sqrt 3) - (D + z ^ 2 / D) := by
          by_contra hneg; push Not at hneg
          have : D * (z * (Real.sqrt 3 + 1 / Real.sqrt 3) - (D + z ^ 2 / D)) < 0 :=
            mul_neg_of_pos_of_neg hD_pos hneg
          linarith
        linarith
      have hcoeff : Real.sqrt (6 * c) * (Real.sqrt 3 + 1 / Real.sqrt 3) ≤ 6 := by
        have hsq3 : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
        have h3eq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hsq_rhs : (Real.sqrt (6 * c) * (Real.sqrt 3 + 1 / Real.sqrt 3)) ^ 2 ≤ 36 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hfac : (Real.sqrt 3 + 1 / Real.sqrt 3) ^ 2 = 16 / 3 := by
            field_simp [hsq3.ne']
            nlinarith [h3eq]
          rw [hfac]
          linarith [hc_lt]
        nlinarith [Real.sqrt_nonneg (6 * c), hsq3]
      have hfinal : z * (Real.sqrt 3 + 1 / Real.sqrt 3) ≤ 6 * tangY0 ^ (2 * L + e) := by
        dsimp only [z]
        rw [mul_assoc, mul_comm (tangY0 ^ (2 * L + e)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg tangY0_pos.le _)
      linarith

/-! ### 6. Corollaries for even `2m`, odd `2m + 1`, and all `n : ℕ` -/

theorem d4Rank_norStdVec_even (m : ℕ) :
    (d4Rank (norStdVec (2 * m)) : ℝ) ≤ 6 * tangY0 ^ m := by
  rw [← pairDepthVec_zero_eq_norStdVec m]
  exact d4Rank_pairDepthVec_le_six_mul_y0_pow m (fun _ => 0)

theorem norStdVec_succ_eq_append (n : ℕ) :
    norStdVec (n + 1) = prodVecAppend (norStdVec n) (norStdVec 1) := by
  funext idx
  simp only [norStdVec, prodVecAppend, Equiv.apply_symm_apply, Fin.prod_univ_add,
    Fin.prod_univ_one]

theorem d4Decomp_norStdVec (n : ℕ) :
    (DecompCards (IsD4Prod (n := n)) (norStdVec n)).Nonempty :=
  vPlus_tensor_in_span_D4 (fun _ => norStd1) (fun _ => rfl)

theorem d4Rank_norStdVec_odd (m : ℕ) :
    (d4Rank (norStdVec (2 * m + 1)) : ℝ) ≤ 12 * tangY0 ^ m := by
  rw [norStdVec_succ_eq_append]
  have h1 := d4Rank_append_le (d4Decomp_norStdVec (2 * m)) (d4Decomp_norStdVec 1)
  have h2 := d4Rank_norStd1_le
  have h3 : d4Rank (prodVecAppend (norStdVec (2 * m)) (norStdVec 1)) ≤
      d4Rank (norStdVec (2 * m)) * 2 := le_trans h1 (Nat.mul_le_mul_left _ h2)
  have h3r : (d4Rank (prodVecAppend (norStdVec (2 * m)) (norStdVec 1)) : ℝ) ≤
      (d4Rank (norStdVec (2 * m)) : ℝ) * 2 := by exact_mod_cast h3
  linarith [d4Rank_norStdVec_even m]

/-- **Headline Theorem 3 (Uniform bound for all `n : ℕ`, strictly over 4-atom `D_n`):**
    `χ_{D_n}(|N_std⟩^{⊗ n}) ≤ 8 · y₀^{n/2}` for all `n : ℕ`, with `(1/2) log₃(y₀) < 0.389886729`. -/
theorem d4Rank_norStdVec_all (n : ℕ) :
    (d4Rank (norStdVec n) : ℝ) ≤ 8 * tangY0 ^ ((n : ℝ) / 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hpow : tangY0 ^ ((2 * m : ℕ) / (2 : ℝ)) = tangY0 ^ m := by
      push_cast
      rw [show (2 : ℝ) * m / 2 = (m : ℝ) by ring, Real.rpow_natCast]
    rw [hpow]
    linarith [d4Rank_norStdVec_even m, pow_nonneg tangY0_pos.le m]
  · have hpow : tangY0 ^ (((2 * m + 1 : ℕ) : ℝ) / 2) = tangY0 ^ m * Real.sqrt tangY0 := by
      push_cast
      rw [show (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by ring,
        Real.rpow_add tangY0_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [hpow]
    have h12 : (12 : ℝ) ≤ 8 * Real.sqrt tangY0 := by
      have hsq : (3 / 2 : ℝ) ≤ Real.sqrt tangY0 := by
        rw [Real.le_sqrt (by norm_num) tangY0_pos.le]
        linarith [tangY0_gt_lo]
      linarith
    have hmul : 12 * tangY0 ^ m ≤ 8 * (tangY0 ^ m * Real.sqrt tangY0) := by
      nlinarith [pow_nonneg tangY0_pos.le m]
    exact le_trans (d4Rank_norStdVec_odd m) hmul

/-- Same uniform bound holds for general pure-product stabilizer rank `prodStabRank`
    and full qutrit stabilizer rank `stabRankP 3`. -/
theorem prodStabRank_norStdVec_all (n : ℕ) :
    (prodStabRank (norStdVec n) : ℝ) ≤ 8 * tangY0 ^ ((n : ℝ) / 2) := by
  have h : (prodStabRank (norStdVec n) : ℝ) ≤ (d4Rank (norStdVec n) : ℝ) := by
    exact_mod_cast prodStabRank_le_d4Rank (d4Decomp_norStdVec n)
  exact le_trans h (d4Rank_norStdVec_all n)

theorem stabRankP_norStdVec_all (n : ℕ) :
    (stabRankP 3 (norStdVec n) : ℝ) ≤ 8 * tangY0 ^ ((n : ℝ) / 2) := by
  have h : (stabRankP 3 (norStdVec n) : ℝ) ≤ (d4Rank (norStdVec n) : ℝ) := by
    exact_mod_cast stabRankP_le_d4Rank (d4Decomp_norStdVec n)
  exact le_trans h (d4Rank_norStdVec_all n)

/-- Pure-product exponent `log₃(d4Rank (norStdVec n)) / n` is eventually strictly below
    `389886729 / 10⁹` (explicit threshold for `n ≥ 1` with `C = 8`). -/
theorem d4Rank_norStdVec_three_rpow (n : ℕ) :
    (d4Rank (norStdVec n) : ℝ) ≤ 8 * (3 : ℝ) ^ ((389886729 / 1000000000 : ℝ) * n) := by
  have h1 := d4Rank_norStdVec_all n
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hy_le : tangY0 ^ ((n : ℝ) / 2) ≤ (3 : ℝ) ^ ((389886729 / 1000000000 : ℝ) * n) := by
    rw [Real.rpow_def_of_pos tangY0_pos, Real.rpow_def_of_pos h3pos]
    apply Real.exp_le_exp.mpr
    have hexp := tang_prop6_exponent_lt
    rw [div_lt_iff₀ (by positivity)] at hexp
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  linarith

end VPlusTetra
