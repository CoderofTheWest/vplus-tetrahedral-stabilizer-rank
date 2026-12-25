/-
VPlusTetra.PairCodeMacWilliams
==============================
Complete pure-kernel bridge for Track B (Theorem 4C):
1. Proves the exact Complete Krawtchouk generating-function recurrence `krawPolyFun` equals the
   character sum `krawCharSum` for every `d` and `u : Fin d → ZMod 3`.
2. Proves the Complete MacWilliams Inequality
     `∑_{(p, q) ∈ I_d} M_int[(a, b)][(p, q)] · Y_{(p, q)}(C_perp) = |C_perp| · X_{(a, b)}(C) ≥ 0`
   and the dual weight-enumerator expansion `ZPairReal C_perp y = ∑ c_{(p,q)}(y) · Y_{(p,q)}(C_perp)`
   for EVERY ternary linear code `C_perp ≤ 𝔽₃^d`.
3. Implements a pure-`List` tail-friendly integer Krawtchouk + Farkas verifier `checkFarkasInt`,
   proves its exact soundness against `krawPolyFun` and `farkas_duality_abstract`, and proves the
   base cases `d = 1, 2`.
-/
import VPlusTetra.PairCodeObstruction

namespace VPlusTetra

open scoped BigOperators

section MacWilliams
open Classical in
attribute [local instance] Classical.propDecidable

/-! ### 1. Exact Eisenstein ring lemmas and functional Krawtchouk recurrence `krawPolyFun` -/

theorem Eis.ext_iff {x y : Eis} : x = y ↔ x.a = y.a ∧ x.b = y.b := by
  cases x; cases y; simp

theorem Eis.add_comm (x y : Eis) : x.add y = y.add x := by
  simp only [Eis.add]; congr 1 <;> ring

theorem Eis.add_assoc (x y z : Eis) : (x.add y).add z = x.add (y.add z) := by
  simp only [Eis.add]; congr 1 <;> ring

theorem Eis.zero_add (x : Eis) : Eis.zero.add x = x := by
  cases x; simp [Eis.add, Eis.zero]

theorem Eis.add_zero (x : Eis) : x.add Eis.zero = x := by
  cases x; simp [Eis.add, Eis.zero]

theorem Eis.mul_comm (x y : Eis) : x.mul y = y.mul x := by
  simp only [Eis.mul]; congr 1 <;> ring

theorem Eis.mul_assoc (x y z : Eis) : (x.mul y).mul z = x.mul (y.mul z) := by
  simp only [Eis.mul]; congr 1 <;> ring

theorem Eis.mul_zero (x : Eis) : x.mul Eis.zero = Eis.zero := by
  simp [Eis.mul, Eis.zero]

theorem Eis.zero_mul (x : Eis) : Eis.zero.mul x = Eis.zero := by
  simp [Eis.mul, Eis.zero]

theorem Eis.add_mul (x y z : Eis) : (x.add y).mul z = (x.mul z).add (y.mul z) := by
  simp only [Eis.add, Eis.mul]; congr 1 <;> ring

theorem Eis.toC_zero : Eis.zero.toC = 0 := by simp [Eis.zero, Eis.toC]
theorem Eis.toC_one : Eis.one.toC = 1 := by simp [Eis.one, Eis.toC]
theorem Eis.toC_w : Eis.w.toC = omega3 := by simp [Eis.w, Eis.toC]
theorem Eis.toC_w2 : Eis.w2.toC = omega3 ^ 2 := by
  simp only [Eis.w2, Eis.toC]; push_cast
  linear_combination -omega3_sq_add_omega3_add_one

/-- Functional linear-factor step `P ↦ (c0 + c1 X₁ + c2 X₂) · P`. -/
def mulLinPoly (c0 c1 c2 : Eis) (P : ℕ → ℕ → Eis) (a b : ℕ) : Eis :=
  let t0 := (P a b).mul c0
  let t1 := if a = 0 then Eis.zero else (P (a - 1) b).mul c1
  let t2 := if b = 0 then Eis.zero else (P a (b - 1)).mul c2
  (t0.add t1).add t2

theorem mulLinPoly_comm (c0 c1 c2 d0 d1 d2 : Eis) (P : ℕ → ℕ → Eis) (a b : ℕ) :
    mulLinPoly c0 c1 c2 (mulLinPoly d0 d1 d2 P) a b =
    mulLinPoly d0 d1 d2 (mulLinPoly c0 c1 c2 P) a b := by
  cases a with
  | zero =>
    cases b with
    | zero =>
      simp only [mulLinPoly, ↓reduceIte, Eis.add_zero]
      rw [Eis.mul_assoc, Eis.mul_comm d0 c0, ← Eis.mul_assoc]
    | succ b' =>
      simp only [mulLinPoly, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Eis.add_zero]
      by_cases hb' : b' = 0 <;>
        (simp only [hb', ↓reduceIte, Eis.add_zero]; apply Eis.ext_iff.mpr;
          simp only [Eis.add, Eis.mul]; constructor <;> ring)
  | succ a' =>
    cases b with
    | zero =>
      simp only [mulLinPoly, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Eis.add_zero]
      by_cases ha' : a' = 0 <;>
        (simp only [ha', ↓reduceIte, Eis.add_zero]; apply Eis.ext_iff.mpr;
          simp only [Eis.add, Eis.mul]; constructor <;> ring)
    | succ b' =>
      simp only [mulLinPoly, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      by_cases ha' : a' = 0 <;> by_cases hb' : b' = 0 <;>
        (simp only [ha', hb', ↓reduceIte, Eis.add_zero]; apply Eis.ext_iff.mpr;
          simp only [Eis.add, Eis.mul]; constructor <;> ring)

/-- Exact bivariate polynomial `[X₁^a X₂^b] (1+X₁+X₂)^r (1+ωX₁+ω²X₂)^p (1+ω²X₁+ωX₂)^q ∈ ℤ[ω]`. -/
def krawPolyFun : ℕ → ℕ → ℕ → (ℕ → ℕ → Eis)
  | 0, 0, 0 => fun a b => if a = 0 ∧ b = 0 then Eis.one else Eis.zero
  | r + 1, p, q => mulLinPoly Eis.one Eis.one Eis.one (krawPolyFun r p q)
  | 0, p + 1, q => mulLinPoly Eis.one Eis.w Eis.w2 (krawPolyFun 0 p q)
  | 0, 0, q + 1 => mulLinPoly Eis.one Eis.w2 Eis.w (krawPolyFun 0 0 q)

theorem krawPolyFun_step_r (r p q : ℕ) :
    krawPolyFun (r + 1) p q = mulLinPoly Eis.one Eis.one Eis.one (krawPolyFun r p q) := by
  simp only [krawPolyFun]

theorem krawPolyFun_step_p (r p q : ℕ) :
    krawPolyFun r (p + 1) q = mulLinPoly Eis.one Eis.w Eis.w2 (krawPolyFun r p q) := by
  induction r with
  | zero => simp only [krawPolyFun]
  | succ r ih =>
    funext a b
    rw [krawPolyFun_step_r, krawPolyFun_step_r, ih]
    exact mulLinPoly_comm _ _ _ _ _ _ _ a b

theorem krawPolyFun_step_q (r p q : ℕ) :
    krawPolyFun r p (q + 1) = mulLinPoly Eis.one Eis.w2 Eis.w (krawPolyFun r p q) := by
  induction r with
  | zero =>
    induction p with
    | zero => simp only [krawPolyFun]
    | succ p ihp =>
      funext a b
      rw [krawPolyFun_step_p, krawPolyFun_step_p, ihp]
      exact mulLinPoly_comm _ _ _ _ _ _ _ a b
  | succ r ihr =>
    funext a b
    rw [krawPolyFun_step_r, krawPolyFun_step_r, ihr]
    exact mulLinPoly_comm _ _ _ _ _ _ _ a b

/-- Exact character-sum identity for all `d` and all `u : Fin d → ZMod 3`:
    `(krawPolyFun (d - count1 u - count2 u) (count1 u) (count2 u) a b).toC = krawCharSum d a b u`. -/
theorem krawPolyFun_toC_eq_krawCharSum :
    ∀ {d : ℕ} (u : Fin d → ZMod 3) (a b : ℕ),
      (krawPolyFun (d - count1 u - count2 u) (count1 u) (count2 u) a b).toC =
        krawCharSum d a b u := by
  intro d
  induction d with
  | zero =>
    intro u a b
    have h1 : count1 u = 0 := by simp [count1]
    have h2 : count2 u = 0 := by simp [count2]
    rw [h1, h2]
    simp only [Nat.sub_zero, krawPolyFun, krawCharSum]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      simp [Eis.toC_one, count1, count2]
    · rw [if_neg hab, Eis.toC_zero]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      exfalso
      have hfilt := (Finset.mem_filter.mp hx).2
      have hx1 : count1 x = 0 := by simp [count1]
      have hx2 : count2 x = 0 := by simp [count2]
      exact hab ⟨by omega, by omega⟩
  | succ d ih =>
    intro u a b
    let u0 : ZMod 3 := u 0
    let u' : Fin d → ZMod 3 := Fin.tail u
    have hle : count1 u' + count2 u' ≤ d := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin d => u' i = 1)
          (Finset.univ.filter fun i : Fin d => u' i = 2) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; exact absurd e2 (by decide)
      have hunion := Finset.card_union_of_disjoint hdisj
      have hle' := Finset.card_le_univ ((Finset.univ.filter fun i : Fin d => u' i = 1) ∪
        (Finset.univ.filter fun i : Fin d => u' i = 2))
      rw [Fintype.card_fin] at hle'
      unfold count1 count2; omega
    -- Relate `count1 u`, `count2 u` to `u0` and `u'`
    have hc1 : count1 u = (if u0 = 1 then 1 else 0) + count1 u' := by
      unfold count1
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    have hc2 : count2 u = (if u0 = 2 then 1 else 0) + count2 u' := by
      unfold count2
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    -- Split `krawCharSum (d + 1) a b u` by `x 0 ∈ {0, 1, 2}`
    have hsplit_char : krawCharSum (d + 1) a b u =
        krawCharSum d a b u' +
        (if a = 0 then 0 else krawCharSum d (a - 1) b u' * omega3 ^ (u0 * 1).val) +
        (if b = 0 then 0 else krawCharSum d a (b - 1) u' * omega3 ^ (u0 * 2).val) := by
      unfold krawCharSum
      rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => ZMod 3)),
        Fintype.sum_prod_type, sum_zmod3]
      have hterm : ∀ (x0 : ZMod 3),
          ∑ x' : Fin d → ZMod 3,
            (if count1 (Fin.cons (α := fun _ => ZMod 3) x0 x') = a ∧
                count2 (Fin.cons (α := fun _ => ZMod 3) x0 x') = b then
              omega3 ^ (∑ i : Fin (d + 1), u i * Fin.cons (α := fun _ => ZMod 3) x0 x' i).val else 0) =
          (if (if x0 = 1 then 1 else 0) ≤ a ∧ (if x0 = 2 then 1 else 0) ≤ b then
            krawCharSum d (a - if x0 = 1 then 1 else 0) (b - if x0 = 2 then 1 else 0) u' *
              omega3 ^ (u0 * x0).val
          else 0) := by
        intro x0
        have hxc1 : ∀ (x' : Fin d → ZMod 3),
            count1 (Fin.cons (α := fun _ => ZMod 3) x0 x') = (if x0 = 1 then 1 else 0) + count1 x' := fun x' => by
          unfold count1; rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp
        have hxc2 : ∀ (x' : Fin d → ZMod 3),
            count2 (Fin.cons (α := fun _ => ZMod 3) x0 x') = (if x0 = 2 then 1 else 0) + count2 x' := fun x' => by
          unfold count2; rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp
        have hdot : ∀ (x' : Fin d → ZMod 3),
            omega3 ^ (∑ i : Fin (d + 1), u i * Fin.cons (α := fun _ => ZMod 3) x0 x' i).val =
            omega3 ^ (∑ i : Fin d, u' i * x' i).val * omega3 ^ (u0 * x0).val := fun x' => by
          rw [Fin.sum_univ_succ, omega3_pow_zmod_add, mul_comm]
          rfl
        simp_rw [hxc1, hxc2, hdot]
        by_cases hcond : (if x0 = 1 then 1 else 0) ≤ a ∧ (if x0 = 2 then 1 else 0) ≤ b
        · rw [if_pos hcond, krawCharSum, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x' _ => ?_
          have hiff : ((if x0 = 1 then 1 else 0) + count1 x' = a ∧
              (if x0 = 2 then 1 else 0) + count2 x' = b) ↔
              (count1 x' = a - (if x0 = 1 then 1 else 0) ∧
               count2 x' = b - (if x0 = 2 then 1 else 0)) := by omega
          by_cases h' : count1 x' = a - (if x0 = 1 then 1 else 0) ∧
              count2 x' = b - (if x0 = 2 then 1 else 0)
          · rw [if_pos (hiff.mpr h'), if_pos h']
          · rw [if_neg (mt hiff.mp h'), if_neg h']
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun x' _ => ?_
          rw [if_neg]
          intro h; apply hcond; omega
      dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
      erw [hterm 0, hterm 1, hterm 2]
      simp only [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte,
        Nat.zero_le, and_self, Nat.sub_zero, mul_zero, ZMod.val_zero, pow_zero, mul_one,
        and_true, true_and]
      congr 1
      · congr 1
        by_cases ha : a = 0
        · subst ha; simp
        · rw [if_neg ha, if_pos (by omega)]; rfl
      · by_cases hb : b = 0
        · subst hb; simp
        · rw [if_neg hb, if_pos (by omega)]; rfl
    rw [hsplit_char]
    -- Match with `krawPolyFun` by cases on `u0 ∈ {0, 1, 2}`
    rcases zmod3_cases u0 with hu0 | hu0 | hu0
    · have h1 : count1 u = count1 u' := by rw [hc1, hu0]; simp [show (0 : ZMod 3) ≠ 1 by decide]
      have h2 : count2 u = count2 u' := by rw [hc2, hu0]; simp [show (0 : ZMod 3) ≠ 2 by decide]
      have hr : d + 1 - count1 u - count2 u = (d - count1 u' - count2 u') + 1 := by omega
      rw [hr, h1, h2, krawPolyFun_step_r]
      simp only [mulLinPoly, Eis.toC_add, hu0, zero_mul, ZMod.val_zero, pow_zero, mul_one]
      have hih0 := ih u' a b
      have hih1 : (if a = 0 then Eis.zero else (krawPolyFun (d - count1 u' - count2 u') (count1 u') (count2 u') (a - 1) b).mul Eis.one).toC =
          if a = 0 then 0 else krawCharSum d (a - 1) b u' := by
        by_cases ha : a = 0
        · simp [ha, Eis.toC_zero]
        · simp [ha, Eis.toC_mul, Eis.toC_one, ih u' (a - 1) b]
      have hih2 : (if b = 0 then Eis.zero else (krawPolyFun (d - count1 u' - count2 u') (count1 u') (count2 u') a (b - 1)).mul Eis.one).toC =
          if b = 0 then 0 else krawCharSum d a (b - 1) u' := by
        by_cases hb : b = 0
        · simp [hb, Eis.toC_zero]
        · simp [hb, Eis.toC_mul, Eis.toC_one, ih u' a (b - 1)]
      rw [Eis.toC_mul, Eis.toC_one, mul_one, hih0, hih1, hih2]
    · have h1 : count1 u = count1 u' + 1 := by rw [hc1, hu0]; simp; omega
      have h2 : count2 u = count2 u' := by rw [hc2, hu0]; simp [show (1 : ZMod 3) ≠ 2 by decide]
      have hr : d + 1 - count1 u - count2 u = d - count1 u' - count2 u' := by omega
      rw [hr, h1, h2, krawPolyFun_step_p]
      simp only [mulLinPoly, Eis.toC_add, hu0, one_mul, ZMod.val_one, pow_one,
        show (2 : ZMod 3).val = 2 from rfl]
      have hih0 := ih u' a b
      have hih1 : (if a = 0 then Eis.zero else (krawPolyFun (d - count1 u' - count2 u') (count1 u') (count2 u') (a - 1) b).mul Eis.w).toC =
          if a = 0 then 0 else krawCharSum d (a - 1) b u' * omega3 := by
        by_cases ha : a = 0
        · simp [ha, Eis.toC_zero]
        · simp [ha, Eis.toC_mul, Eis.toC_w, ih u' (a - 1) b]
      have hih2 : (if b = 0 then Eis.zero else (krawPolyFun (d - count1 u' - count2 u') (count1 u') (count2 u') a (b - 1)).mul Eis.w2).toC =
          if b = 0 then 0 else krawCharSum d a (b - 1) u' * omega3 ^ 2 := by
        by_cases hb : b = 0
        · simp [hb, Eis.toC_zero]
        · simp [hb, Eis.toC_mul, Eis.toC_w2, ih u' a (b - 1)]
      rw [Eis.toC_mul, Eis.toC_one, mul_one, hih0, hih1, hih2]
    · have h1 : count1 u = count1 u' := by rw [hc1, hu0]; simp [show (2 : ZMod 3) ≠ 1 by decide]
      have h2 : count2 u = count2 u' + 1 := by rw [hc2, hu0]; simp; omega
      have hr : d + 1 - count1 u - count2 u = d - count1 u' - count2 u' := by omega
      rw [hr, h1, h2, krawPolyFun_step_q]
      simp only [mulLinPoly, Eis.toC_add, hu0, mul_one, show (2 : ZMod 3) * 2 = 1 by decide,
        ZMod.val_one, pow_one, show (2 : ZMod 3).val = 2 from rfl]
      have hih0 := ih u' a b
      have hih1 : (if a = 0 then Eis.zero else (krawPolyFun (d - count1 u' - count2 u') (count1 u') (count2 u') (a - 1) b).mul Eis.w2).toC =
          if a = 0 then 0 else krawCharSum d (a - 1) b u' * omega3 ^ 2 := by
        by_cases ha : a = 0
        · simp [ha, Eis.toC_zero]
        · simp [ha, Eis.toC_mul, Eis.toC_w2, ih u' (a - 1) b]
      have hih2 : (if b = 0 then Eis.zero else (krawPolyFun (d - count1 u' - count2 u') (count1 u') (count2 u') a (b - 1)).mul Eis.w).toC =
          if b = 0 then 0 else krawCharSum d a (b - 1) u' * omega3 := by
        by_cases hb : b = 0
        · simp [hb, Eis.toC_zero]
        · simp [hb, Eis.toC_mul, Eis.toC_w, ih u' a (b - 1)]
      rw [Eis.toC_mul, Eis.toC_one, mul_one, hih0, hih1, hih2]

/-- Exact integer symmetrized Krawtchouk entry `M_int[(a, b)][(p, q)]` from `krawPolyFun`. -/
def krawEntryFun (d a b p q : ℕ) : ℤ :=
  let e := krawPolyFun (d - p - q) p q a b
  if p = q then e.a else 2 * e.a - e.b

theorem krawCharSum_neg {d : ℕ} (a b : ℕ) (u : Fin d → ZMod 3) :
    krawCharSum d a b (-u) = starRingEnd ℂ (krawCharSum d a b u) := by
  unfold krawCharSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_pow, star_omega3, ← pow_mul]
  apply omega3_pow_eq_of_mod
  have hneg : ∑ i : Fin d, (-u) i * x i = -(∑ i : Fin d, u i * x i) := by
    simp [Finset.sum_neg_distrib]
  rw [hneg]
  generalize ∑ i : Fin d, u i * x i = s
  rcases zmod3_cases s with rfl | rfl | rfl <;> decide

private theorem eis_imag_zero_of_self_conj (e : Eis) (h : e.toC = starRingEnd ℂ e.toC) :
    e.b = 0 := by
  simp only [Eis.toC, map_add, map_mul, map_intCast, star_omega3] at h
  have hmul : (e.b : ℂ) * (omega3 * (1 - omega3)) = 0 := by
    linear_combination h
  have hne : omega3 * (1 - omega3) ≠ 0 := mul_ne_zero omega3_ne_zero one_sub_omega3_ne_zero
  have hb0 : (e.b : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hne
  exact_mod_cast hb0

theorem krawEntryFun_cast_eq_diag {d a b p : ℕ} (hp : p + p ≤ d) :
    (krawEntryFun d a b p p : ℂ) = (krawPolyFun (d - p - p) p p a b).toC := by
  -- Construct an explicit `u : Fin d → ZMod 3` with `count1 u = p` and `count2 u = p`
  let u : Fin d → ZMod 3 := fun i =>
    if i.val < p then 1 else if i.val < 2 * p then 2 else 0
  have hu1 : count1 u = p := by
    unfold count1
    have hset : (Finset.univ.filter fun i : Fin d => u i = 1) =
        Finset.univ.filter fun i : Fin d => i.val < p := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
      split_ifs with h1 h2
      · simp [h1]
      · simp [show (2 : ZMod 3) ≠ 1 by decide, h1]
      · simp [show (0 : ZMod 3) ≠ 1 by decide, h1]
    rw [hset]
    have hbij : (Finset.univ.filter fun i : Fin d => i.val < p).card = (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hu2 : count2 u = p := by
    unfold count2
    have hset : (Finset.univ.filter fun i : Fin d => u i = 2) =
        Finset.univ.filter fun i : Fin d => p ≤ i.val ∧ i.val < 2 * p := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
      split_ifs with h1 h2
      · simp [show (1 : ZMod 3) ≠ 2 by decide]; omega
      · simp; omega
      · simp [show (0 : ZMod 3) ≠ 2 by decide]; omega
    rw [hset]
    have hbij : (Finset.univ.filter fun i : Fin d => p ≤ i.val ∧ i.val < 2 * p).card =
        (Finset.univ : Finset (Fin p)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - p, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h1 i₂ h2 h => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          have hv : i₁.val - p = i₂.val - p := by simpa using h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨p + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by have := j.isLt; dsimp; omega⟩,
          Fin.ext (by simp)⟩)
    simpa using hbij
  have heq : (krawPolyFun (d - p - p) p p a b).toC = krawCharSum d a b u := by
    have := krawPolyFun_toC_eq_krawCharSum u a b
    rwa [hu1, hu2] at this
  have hneg1 : count1 (-u) = p := by
    have : count1 (-u) = count2 u := by
      unfold count1 count2; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
      rcases zmod3_cases (u i) with h | h | h <;> rw [h] <;> decide
    rw [this, hu2]
  have hneg2 : count2 (-u) = p := by
    have : count2 (-u) = count1 u := by
      unfold count1 count2; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
      rcases zmod3_cases (u i) with h | h | h <;> rw [h] <;> decide
    rw [this, hu1]
  have heq_neg : (krawPolyFun (d - p - p) p p a b).toC = krawCharSum d a b (-u) := by
    have := krawPolyFun_toC_eq_krawCharSum (-u) a b
    rwa [hneg1, hneg2] at this
  have hconj : (krawPolyFun (d - p - p) p p a b).toC =
      starRingEnd ℂ (krawPolyFun (d - p - p) p p a b).toC := by
    calc (krawPolyFun (d - p - p) p p a b).toC
        = krawCharSum d a b (-u) := heq_neg
      _ = starRingEnd ℂ (krawCharSum d a b u) := krawCharSum_neg a b u
      _ = starRingEnd ℂ (krawPolyFun (d - p - p) p p a b).toC := by rw [heq]
  have hb0 := eis_imag_zero_of_self_conj _ hconj
  simp [krawEntryFun, Eis.toC, hb0]

/-- **Complete MacWilliams Nonnegativity for EVERY linear code `C_perp ≤ 𝔽₃^d`:**
    `∑_{(p, q) ∈ I_d} M_int[(a, b)][(p, q)] · Y_{(p, q)}(C_perp) = |C_perp| · X_{(a, b)}(C) ≥ 0`. -/
theorem krawEntryFun_macwilliams_nonneg {d : ℕ}
    (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (a b : ℕ) :
    0 ≤ ∑ pq ∈ (pairIndices d).toFinset,
      (krawEntryFun d a b pq.1 pq.2 : ℝ) * (dualWeightCount C_perp pq.1 pq.2 : ℝ) := by
  -- Show in `ℂ` that the sum equals `|C_perp| * primalWeightCount C_perp a b`
  have hId_mem : ∀ pq : ℕ × ℕ, pq ∈ (pairIndices d).toFinset ↔ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 ≤ d := by
    intro ⟨p, q⟩
    simp only [List.mem_toFinset, pairIndices, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq]
    constructor
    · rintro ⟨p', hp', off, hoff, rfl, rfl⟩; omega
    · rintro ⟨hpq, hsum⟩; exact ⟨p, by omega, q - p, by omega, rfl, by omega⟩
  have hcomplex : (∑ pq ∈ (pairIndices d).toFinset,
      (krawEntryFun d a b pq.1 pq.2 : ℂ) * (dualWeightCount C_perp pq.1 pq.2 : ℂ)) =
      (Fintype.card C_perp : ℂ) * (primalWeightCount C_perp a b : ℂ) := by
    -- Compute `∑_{u : C_perp} krawCharSum d a b u.1` two ways
    have hway1 : ∑ u : C_perp, krawCharSum d a b u.1 =
        (Fintype.card C_perp : ℂ) * (primalWeightCount C_perp a b : ℂ) := by
      unfold krawCharSum primalWeightCount
      rw [Finset.sum_comm]
      simp_rw [sum_omega3_subspace]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      -- Card equality between filtered `Fin d → ZMod 3` and filtered `orthoCode C_perp`
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, x.2⟩, Subtype.ext rfl⟩
    rw [← hway1]
    -- Group `∑_{u : C_perp} krawCharSum d a b u.1` by unordered pair `(min p q, max p q) ∈ I_d`
    let key : C_perp → ℕ × ℕ := fun u =>
      if count1 u.1 ≤ count2 u.1 then (count1 u.1, count2 u.1) else (count2 u.1, count1 u.1)
    have hkey_mem : ∀ u : C_perp, key u ∈ (pairIndices d).toFinset := by
      intro u
      rw [hId_mem]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin d => u.1 i = 1)
          (Finset.univ.filter fun i : Fin d => u.1 i = 2) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; exact absurd e2 (by decide)
      have hle : count1 u.1 + count2 u.1 ≤ d := by
        have := Finset.card_union_of_disjoint hdisj
        have hle' := Finset.card_le_univ ((Finset.univ.filter fun i : Fin d => u.1 i = 1) ∪
          (Finset.univ.filter fun i : Fin d => u.1 i = 2))
        rw [Fintype.card_fin] at hle'
        unfold count1 count2; omega
      dsimp only [key]
      split_ifs <;> constructor <;> omega
    rw [← Finset.sum_fiberwise_of_maps_to (fun u _ => hkey_mem u)]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rcases pq with ⟨p, q⟩
    have hpq' := (hId_mem (p, q)).mp hpq
    by_cases hpeq : p = q
    · subst hpeq
      have hfilt : Finset.univ.filter (fun u : C_perp => key u = (p, p)) =
          Finset.univ.filter (fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = p) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]
        split_ifs <;> simp [and_comm]
      rw [hfilt]
      have hval : ∀ u ∈ Finset.univ.filter (fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = p),
          krawCharSum d a b u.1 = (krawEntryFun d a b p p : ℂ) := by
        intro u hu
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
        rw [← krawPolyFun_toC_eq_krawCharSum u.1 a b, h1, h2, krawEntryFun_cast_eq_diag hpq'.2]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    · have hlt : p < q := lt_of_le_of_ne hpq'.1 hpeq
      let S1 := Finset.univ.filter (fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = q)
      let S2 := Finset.univ.filter (fun u : C_perp => count1 u.1 = q ∧ count2 u.1 = p)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1
        have e2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hunion : Finset.univ.filter (fun u : C_perp => key u = (p, q)) = S1 ∪ S2 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2, key]
        split_ifs with h
        · simp only [Prod.mk.injEq]; constructor <;> intro h' <;> omega
        · simp only [Prod.mk.injEq]; constructor <;> intro h' <;> omega
      rw [hunion, Finset.sum_union hdisj]
      have hs1 : ∑ u ∈ S1, krawCharSum d a b u.1 =
          (dualWeightCount C_perp p q : ℂ) * (krawPolyFun (d - p - q) p q a b).toC := by
        have hv : ∀ u ∈ S1, krawCharSum d a b u.1 = (krawPolyFun (d - p - q) p q a b).toC := by
          intro u hu
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
          rw [← krawPolyFun_toC_eq_krawCharSum u.1 a b, h1, h2]
        rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]; rfl
      have hs2 : ∑ u ∈ S2, krawCharSum d a b u.1 =
          (dualWeightCount C_perp p q : ℂ) * starRingEnd ℂ (krawPolyFun (d - p - q) p q a b).toC := by
        have hv : ∀ u ∈ S2, krawCharSum d a b u.1 =
            starRingEnd ℂ (krawPolyFun (d - p - q) p q a b).toC := by
          intro u hu
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
          have hneg : u.1 = -(-u.1) := (neg_neg u.1).symm
          have hc1_neg : count1 (-u.1) = p := by
            have : count1 (-u.1) = count2 u.1 := by
              unfold count1 count2; congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
              rcases zmod3_cases (u.1 i) with h | h | h <;> rw [h] <;> decide
            omega
          have hc2_neg : count2 (-u.1) = q := by
            have : count2 (-u.1) = count1 u.1 := by
              unfold count1 count2; congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
              rcases zmod3_cases (u.1 i) with h | h | h <;> rw [h] <;> decide
            omega
          rw [hneg, krawCharSum_neg, ← krawPolyFun_toC_eq_krawCharSum (-u.1) a b, hc1_neg, hc2_neg]
        rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
        change (dualWeightCount C_perp q p : ℂ) * _ = _
        rw [dualWeightCount_symm]
      rw [hs1, hs2, ← mul_add, Eis.toC_add_conj]
      simp only [krawEntryFun, if_neg hpeq]
      ring
  have hreal : ∑ pq ∈ (pairIndices d).toFinset,
      (krawEntryFun d a b pq.1 pq.2 : ℝ) * (dualWeightCount C_perp pq.1 pq.2 : ℝ) =
      (Fintype.card C_perp : ℝ) * (primalWeightCount C_perp a b : ℝ) := by
    exact_mod_cast hcomplex
  rw [hreal]
  positivity

/-! ### 2. Exact `ZPairReal` weight-enumerator expansion and rational lower bounds -/

/-- Exact real coefficient `c_{(p, q)}(y)` in `ZPairReal C_perp y = ∑_{(p,q) ∈ I_d} c_{(p,q)}(y) Y_{(p,q)}`. -/
noncomputable def cPair (d p q : ℕ) (y : ℝ) : ℝ :=
  (if p = q then (1 : ℝ) else 2) *
  (2 * y + 1) ^ (d - p - q) * (-(y - 1)) ^ (p + q) *
  (if 3 ∣ (q - p) then (1 : ℝ) else -(1 / 2 : ℝ))

private theorem omega3_pair_sum_eq_tau (p q : ℕ) (hpq : p ≤ q) :
    omega3 ^ (p + 2 * q) + omega3 ^ (q + 2 * p) =
      (2 : ℂ) * ((if 3 ∣ (q - p) then (1 : ℝ) else -(1 / 2 : ℝ)) : ℂ) := by
  have h1 : (p + 2 * q) % 3 = (2 * (q - p)) % 3 := by omega
  have h2 : (q + 2 * p) % 3 = (q - p) % 3 := by omega
  rw [omega3_pow_mod (p + 2 * q), omega3_pow_mod (q + 2 * p), h1, h2]
  have hmod : (q - p) % 3 = 0 ∨ (q - p) % 3 = 1 ∨ (q - p) % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have hdvd : 3 ∣ (q - p) := Nat.dvd_of_mod_eq_zero h
    have h2m : (2 * (q - p)) % 3 = 0 := by omega
    rw [if_pos hdvd, h, h2m]; simp; ring
  · have hndvd : ¬ 3 ∣ (q - p) := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
    have h2m : (2 * (q - p)) % 3 = 2 := by omega
    rw [if_neg hndvd, h, h2m]
    push_cast
    linear_combination omega3_sq_add_omega3_add_one
  · have hndvd : ¬ 3 ∣ (q - p) := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
    have h2m : (2 * (q - p)) % 3 = 1 := by omega
    rw [if_neg hndvd, h, h2m]
    push_cast
    linear_combination omega3_sq_add_omega3_add_one

/-- Exact dual weight-enumerator expansion of `ZPairReal C_perp y`. -/
theorem ZPairReal_eq_sum_cPair {d : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)) (y : ℝ) :
    ZPairReal C_perp y =
      ∑ pq ∈ (pairIndices d).toFinset,
        cPair d pq.1 pq.2 y * (dualWeightCount C_perp pq.1 pq.2 : ℝ) := by
  have hId_mem : ∀ pq : ℕ × ℕ, pq ∈ (pairIndices d).toFinset ↔ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 ≤ d := by
    intro ⟨p, q⟩
    simp only [List.mem_toFinset, pairIndices, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq]
    constructor
    · rintro ⟨p', hp', off, hoff, rfl, rfl⟩; omega
    · rintro ⟨hpq, hsum⟩; exact ⟨p, by omega, q - p, by omega, rfl, by omega⟩
  have hprod_u : ∀ u : Fin d → ZMod 3,
      ∏ i : Fin d, fPair y (u i) =
        ((2 * y + 1 : ℂ) ^ (d - count1 u - count2 u)) *
        ((-((y - 1 : ℝ) : ℂ)) ^ (count1 u + count2 u)) *
        omega3 ^ (count1 u + 2 * count2 u) := by
    intro u
    let S0 := Finset.univ.filter fun i : Fin d => u i = 0
    let S1 := Finset.univ.filter fun i : Fin d => u i = 1
    let S2 := Finset.univ.filter fun i : Fin d => u i = 2
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro i h0 h1
      have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
    have hd01_2 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro i h01 h2
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have e0 := (Finset.mem_filter.mp h0).2; rw [e0] at e2; exact absurd e2 (by decide)
      · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; exact absurd e2 (by decide)
    have hunion : (Finset.univ : Finset (Fin d)) = (S0 ∪ S1) ∪ S2 := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S0, S1, S2]
      rcases zmod3_cases (u i) with h | h | h <;> simp [h]
    have hcard0 : S0.card = d - count1 u - count2 u := by
      have ht := congrArg Finset.card hunion
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd01_2,
        Finset.card_union_of_disjoint hd01] at ht
      change d = S0.card + count1 u + count2 u at ht; omega
    have hp0 : ∏ i ∈ S0, fPair y (u i) = (2 * y + 1 : ℂ) ^ (d - count1 u - count2 u) := by
      have : ∀ i ∈ S0, fPair y (u i) = (2 * y + 1 : ℂ) := fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, hcard0]
    have hp1 : ∏ i ∈ S1, fPair y (u i) = (-((y - 1 : ℝ) : ℂ)) ^ count1 u * omega3 ^ count1 u := by
      have : ∀ i ∈ S1, fPair y (u i) = -((y - 1 : ℝ) : ℂ) * omega3 := fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, mul_pow]; rfl
    have hp2 : ∏ i ∈ S2, fPair y (u i) = (-((y - 1 : ℝ) : ℂ)) ^ count2 u * omega3 ^ (2 * count2 u) := by
      have : ∀ i ∈ S2, fPair y (u i) = -((y - 1 : ℝ) : ℂ) * omega3 ^ 2 := fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; rfl
      rw [Finset.prod_congr rfl this, Finset.prod_const, mul_pow, ← pow_mul]; rfl
    conv_lhs => rw [hunion]
    rw [Finset.prod_union hd01_2, Finset.prod_union hd01, hp0, hp1, hp2, pow_add, pow_add]
    ring
  have hcomplex : ZPair C_perp y =
      ∑ pq ∈ (pairIndices d).toFinset,
        (cPair d pq.1 pq.2 y : ℂ) * (dualWeightCount C_perp pq.1 pq.2 : ℂ) := by
    unfold ZPair
    let key : C_perp → ℕ × ℕ := fun u =>
      if count1 u.1 ≤ count2 u.1 then (count1 u.1, count2 u.1) else (count2 u.1, count1 u.1)
    have hkey_mem : ∀ u : C_perp, key u ∈ (pairIndices d).toFinset := by
      intro u; rw [hId_mem]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin d => u.1 i = 1)
          (Finset.univ.filter fun i : Fin d => u.1 i = 2) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; exact absurd e2 (by decide)
      have hle : count1 u.1 + count2 u.1 ≤ d := by
        have := Finset.card_union_of_disjoint hdisj
        have hle' := Finset.card_le_univ ((Finset.univ.filter fun i : Fin d => u.1 i = 1) ∪
          (Finset.univ.filter fun i : Fin d => u.1 i = 2))
        rw [Fintype.card_fin] at hle'; unfold count1 count2; omega
      dsimp only [key]; split_ifs <;> constructor <;> omega
    rw [← Finset.sum_fiberwise_of_maps_to (fun u _ => hkey_mem u)]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rcases pq with ⟨p, q⟩
    have hpq' := (hId_mem (p, q)).mp hpq
    by_cases hpeq : p = q
    · subst hpeq
      have hfilt : Finset.univ.filter (fun u : C_perp => key u = (p, p)) =
          Finset.univ.filter (fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = p) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]; split_ifs <;> simp [and_comm]
      rw [hfilt]
      have hval : ∀ u ∈ Finset.univ.filter (fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = p),
          ∏ i : Fin d, fPair y (u.1 i) = (cPair d p p y : ℂ) := by
        intro u hu
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
        rw [hprod_u, h1, h2]
        have hw : omega3 ^ (p + 2 * p) = 1 := by
          rw [show p + 2 * p = 3 * p by omega, pow_mul, omega3_pow_three, one_pow]
        rw [hw, mul_one]
        simp only [cPair, ↓reduceIte, Nat.sub_self, dvd_zero, one_mul, mul_one]
        push_cast; rfl
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    · have hlt : p < q := lt_of_le_of_ne hpq'.1 hpeq
      let S1 := Finset.univ.filter (fun u : C_perp => count1 u.1 = p ∧ count2 u.1 = q)
      let S2 := Finset.univ.filter (fun u : C_perp => count1 u.1 = q ∧ count2 u.1 = p)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1; have e2 := (Finset.mem_filter.mp h2).2.1; omega
      have hunion : Finset.univ.filter (fun u : C_perp => key u = (p, q)) = S1 ∪ S2 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2, key]
        split_ifs with h
        · simp only [Prod.mk.injEq]; constructor <;> intro h' <;> omega
        · simp only [Prod.mk.injEq]; constructor <;> intro h' <;> omega
      rw [hunion, Finset.sum_union hdisj]
      have hs1 : ∑ u ∈ S1, ∏ i : Fin d, fPair y (u.1 i) =
          (dualWeightCount C_perp p q : ℂ) *
            (((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) *
              omega3 ^ (p + 2 * q)) := by
        have hv : ∀ u ∈ S1, ∏ i : Fin d, fPair y (u.1 i) =
            ((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) *
              omega3 ^ (p + 2 * q) := fun u hu => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2; rw [hprod_u, h1, h2]
        rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]; rfl
      have hs2 : ∑ u ∈ S2, ∏ i : Fin d, fPair y (u.1 i) =
          (dualWeightCount C_perp p q : ℂ) *
            (((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) *
              omega3 ^ (q + 2 * p)) := by
        have hv : ∀ u ∈ S2, ∏ i : Fin d, fPair y (u.1 i) =
            ((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) *
              omega3 ^ (q + 2 * p) := fun u hu => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
          rw [hprod_u, h1, h2, show d - q - p = d - p - q by omega, show q + p = p + q by omega]
        rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
        change (dualWeightCount C_perp q p : ℂ) * _ = _
        rw [dualWeightCount_symm]
      rw [hs1, hs2]
      have hfact : (dualWeightCount C_perp p q : ℂ) *
            (((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) * omega3 ^ (p + 2 * q)) +
          (dualWeightCount C_perp p q : ℂ) *
            (((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) * omega3 ^ (q + 2 * p)) =
          (dualWeightCount C_perp p q : ℂ) *
            (((2 * y + 1 : ℂ) ^ (d - p - q)) * ((-((y - 1 : ℝ) : ℂ)) ^ (p + q)) *
              (omega3 ^ (p + 2 * q) + omega3 ^ (q + 2 * p))) := by ring
      rw [hfact, omega3_pair_sum_eq_tau p q hpq'.1]
      by_cases h3 : 3 ∣ q - p <;> simp [cPair, hpeq, h3] <;> ring
  rw [ZPair_eq_ZPairReal] at hcomplex
  exact_mod_cast hcomplex

end MacWilliams

/-! ### 3. Pure-`List` integer Krawtchouk table + pure-kernel Farkas dual checker -/

/-- Pure-`List` linear-factor multiplication `P ↦ (c0 + c1 X₁ + c2 X₂) · P` on triangular rows. -/
def addRowEis : List Eis → List Eis → List Eis
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.add y :: addRowEis xs ys

def shiftRowEis (c : Eis) (xs : List Eis) : List Eis :=
  Eis.zero :: xs.map (fun x => x.mul c)

def scaleRowEis (c : Eis) (xs : List Eis) : List Eis :=
  xs.map (fun x => x.mul c)

def mulLinRow (c0 c1 c2 : Eis) (prev cur : List Eis) : List Eis :=
  addRowEis (addRowEis (scaleRowEis c0 cur) (shiftRowEis c2 cur)) (scaleRowEis c1 prev)

def mulLinTableAux (c0 c1 c2 : Eis) : List Eis → List (List Eis) → List (List Eis)
  | prev, [] => [scaleRowEis c1 prev]
  | prev, row :: rest => mulLinRow c0 c1 c2 prev row :: mulLinTableAux c0 c1 c2 row rest

def mulLinTable (c0 c1 c2 : Eis) (T : List (List Eis)) : List (List Eis) :=
  mulLinTableAux c0 c1 c2 [] T

def iterMulLin (c0 c1 c2 : Eis) : ℕ → List (List Eis) → List (List Eis)
  | 0, T => T
  | k + 1, T => mulLinTable c0 c1 c2 (iterMulLin c0 c1 c2 k T)

def krawTable (r p q : ℕ) : List (List Eis) :=
  iterMulLin Eis.one Eis.one Eis.one r
    (iterMulLin Eis.one Eis.w Eis.w2 p
      (iterMulLin Eis.one Eis.w2 Eis.w q [[Eis.one]]))

def tableGet (T : List (List Eis)) (a b : ℕ) : Eis :=
  (T.getD a []).getD b Eis.zero

private theorem getD_addRowEis : ∀ (xs ys : List Eis) (b : ℕ),
    (addRowEis xs ys).getD b Eis.zero = (xs.getD b Eis.zero).add (ys.getD b Eis.zero)
  | [], ys, b => by simp [addRowEis, Eis.zero_add]
  | x :: xs, [], b => by simp [addRowEis, Eis.add_zero]
  | x :: xs, y :: ys, 0 => by simp [addRowEis]
  | x :: xs, y :: ys, b + 1 => by
    simp only [addRowEis, List.getD_cons_succ]
    exact getD_addRowEis xs ys b

private theorem getD_scaleRowEis (c : Eis) : ∀ (xs : List Eis) (b : ℕ),
    (scaleRowEis c xs).getD b Eis.zero = (xs.getD b Eis.zero).mul c
  | [], b => by simp [scaleRowEis, Eis.zero_mul]
  | x :: xs, 0 => by simp [scaleRowEis]
  | x :: xs, b + 1 => by
    simp only [scaleRowEis, List.map_cons, List.getD_cons_succ]
    exact getD_scaleRowEis c xs b

private theorem getD_shiftRowEis (c : Eis) (xs : List Eis) : ∀ (b : ℕ),
    (shiftRowEis c xs).getD b Eis.zero = if b = 0 then Eis.zero else (xs.getD (b - 1) Eis.zero).mul c
  | 0 => by simp [shiftRowEis]
  | b + 1 => by
    simp only [shiftRowEis, List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    exact getD_scaleRowEis c xs b

private theorem getD_mulLinTableAux (c0 c1 c2 : Eis) :
    ∀ (prev : List Eis) (T : List (List Eis)) (a b : ℕ),
      ((mulLinTableAux c0 c1 c2 prev T).getD a []).getD b Eis.zero =
        ((((T.getD a []).getD b Eis.zero).mul c0).add
          (if a = 0 then (prev.getD b Eis.zero).mul c1 else ((T.getD (a - 1) []).getD b Eis.zero).mul c1)).add
          (if b = 0 then Eis.zero else ((T.getD a []).getD (b - 1) Eis.zero).mul c2)
  | prev, [], 0, b => by
    simp only [mulLinTableAux, List.getD_cons_zero, List.getD_nil, ↓reduceIte,
      getD_scaleRowEis, Eis.zero_mul, Eis.zero_add]
    by_cases hb : b = 0
    · simp [hb, Eis.add_zero]
    · simp [hb, Eis.add_zero]
  | prev, [], a + 1, b => by
    simp only [mulLinTableAux, List.getD_cons_succ, List.getD_nil, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Eis.zero_mul, Eis.zero_add]
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]
  | prev, row :: rest, 0, b => by
    simp only [mulLinTableAux, List.getD_cons_zero, ↓reduceIte, mulLinRow,
      getD_addRowEis, getD_scaleRowEis, getD_shiftRowEis]
    rw [Eis.add_assoc, Eis.add_comm (if b = 0 then Eis.zero else (row.getD (b - 1) Eis.zero).mul c2),
      ← Eis.add_assoc]
  | prev, row :: rest, a + 1, b => by
    simp only [mulLinTableAux, List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [getD_mulLinTableAux c0 c1 c2 row rest a b]
    cases a <;> rfl

theorem tableGet_mulLinTable (c0 c1 c2 : Eis) (T : List (List Eis)) (a b : ℕ) :
    tableGet (mulLinTable c0 c1 c2 T) a b = mulLinPoly c0 c1 c2 (tableGet T) a b := by
  unfold tableGet mulLinTable mulLinPoly
  rw [getD_mulLinTableAux]
  simp only [List.getD_nil, Eis.zero_mul]

/-- Exact correctness of the computable `List`-based Krawtchouk table:
    `tableGet (krawTable r p q) a b = krawPolyFun r p q a b`. -/
theorem tableGet_krawTable (r p q a b : ℕ) :
    tableGet (krawTable r p q) a b = krawPolyFun r p q a b := by
  unfold krawTable
  induction r generalizing a b with
  | zero =>
    simp only [iterMulLin]
    induction p generalizing a b with
    | zero =>
      simp only [iterMulLin]
      induction q generalizing a b with
      | zero =>
        simp only [iterMulLin, tableGet, krawPolyFun]
        cases a <;> cases b <;> simp
      | succ q ihq =>
        rw [iterMulLin, tableGet_mulLinTable, krawPolyFun_step_q]
        unfold mulLinPoly
        simp_rw [ihq]
    | succ p ihp =>
      rw [iterMulLin, tableGet_mulLinTable, krawPolyFun_step_p]
      unfold mulLinPoly
      simp_rw [ihp]
  | succ r ihr =>
    rw [iterMulLin, tableGet_mulLinTable, krawPolyFun_step_r]
    unfold mulLinPoly
    simp_rw [ihr]

/-- Exact integer scaled lower bound `2 * (y_den)^d * c_lo(p, q)` for `y ∈ [yl_n/yd, yh_n/yd]`. -/
def cLoScaledInt (d p q : ℕ) (yl_n yh_n yd : ℕ) : ℤ :=
  let al : ℤ := 2 * (yl_n : ℤ) + (yd : ℤ)
  let ah : ℤ := 2 * (yh_n : ℤ) + (yd : ℤ)
  let bl : ℤ := (yl_n : ℤ) - (yd : ℤ)
  let bh : ℤ := (yh_n : ℤ) - (yd : ℤ)
  let mult : ℤ := if p == q then 1 else 2
  let twoTauAbs : ℤ := if (q - p) % 3 == 0 then 2 else 1
  let tauPos : Bool := (q - p) % 3 == 0
  let bPos : Bool := (p + q) % 2 == 0
  let sgnPos : Bool := (tauPos == bPos)
  if sgnPos then
    mult * twoTauAbs * al ^ (d - p - q) * bl ^ (p + q)
  else
    -(mult * twoTauAbs * ah ^ (d - p - q) * bh ^ (p + q))

theorem cLoScaledInt_le_cPair {d p q yl_n yh_n yd : ℕ}
    (_hpq : p ≤ q) (hsum : p + q ≤ d) (hyd : 0 < yd)
    (hl : (2 : ℝ) < (yl_n : ℝ) / yd) (hly : (yl_n : ℝ) / yd ≤ tangY0)
    (hyh : tangY0 ≤ (yh_n : ℝ) / yd) :
    (cLoScaledInt d p q yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) ≤ cPair d p q tangY0 := by
  have hyd_r : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
  have hden_pos : (0 : ℝ) < 2 * (yd : ℝ) ^ d := by positivity
  have hal_pos : (0 : ℝ) < 2 * ((yl_n : ℝ) / yd) + 1 := by linarith
  have hbl_pos : (0 : ℝ) < (yl_n : ℝ) / yd - 1 := by linarith
  have ha_le : 2 * ((yl_n : ℝ) / yd) + 1 ≤ 2 * tangY0 + 1 := by linarith
  have ha_ge : 2 * tangY0 + 1 ≤ 2 * ((yh_n : ℝ) / yd) + 1 := by linarith
  have hb_le : (yl_n : ℝ) / yd - 1 ≤ tangY0 - 1 := by linarith
  have hb_ge : tangY0 - 1 ≤ (yh_n : ℝ) / yd - 1 := by linarith
  have hdiv_al : ((2 * (yl_n : ℤ) + (yd : ℤ) : ℤ) : ℝ) / yd = 2 * ((yl_n : ℝ) / yd) + 1 := by
    push_cast; field_simp [hyd_r.ne']
  have hdiv_ah : ((2 * (yh_n : ℤ) + (yd : ℤ) : ℤ) : ℝ) / yd = 2 * ((yh_n : ℝ) / yd) + 1 := by
    push_cast; field_simp [hyd_r.ne']
  have hdiv_bl : (((yl_n : ℤ) - (yd : ℤ) : ℤ) : ℝ) / yd = (yl_n : ℝ) / yd - 1 := by
    push_cast; field_simp [hyd_r.ne']
  have hdiv_bh : (((yh_n : ℤ) - (yd : ℤ) : ℤ) : ℝ) / yd = (yh_n : ℝ) / yd - 1 := by
    push_cast; field_simp [hyd_r.ne']
  have hpow_d : (yd : ℝ) ^ (d - p - q) * (yd : ℝ) ^ (p + q) = (yd : ℝ) ^ d := by
    rw [← pow_add, show d - p - q + (p + q) = d by omega]
  have hneg_pow : (-(tangY0 - 1)) ^ (p + q) =
      (if (p + q) % 2 = 0 then (1 : ℝ) else -1) * (tangY0 - 1) ^ (p + q) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    rcases Nat.even_or_odd' (p + q) with ⟨k, hk | hk⟩
    · rw [hk, if_pos (by omega)]; simp [pow_mul]
    · rw [hk, if_neg (by omega)]; simp [pow_add, pow_mul]
  have hmult_eq : ((if p == q then (1 : ℤ) else 2 : ℤ) : ℝ) = if p = q then (1 : ℝ) else 2 := by
    by_cases h : p = q <;> simp [h]
  have htau_eq : (if 3 ∣ (q - p) then (1 : ℝ) else -(1 / 2 : ℝ)) =
      (if (q - p) % 3 = 0 then (1 : ℝ) else -1) *
      ((if (q - p) % 3 == 0 then (2 : ℤ) else 1 : ℤ) : ℝ) / 2 := by
    by_cases h : (q - p) % 3 = 0
    · have hd : 3 ∣ (q - p) := Nat.dvd_of_mod_eq_zero h
      simp [h, hd]
    · have hd : ¬ 3 ∣ (q - p) := fun hh => h (Nat.mod_eq_zero_of_dvd hh)
      simp [h, hd]; ring
  unfold cPair cLoScaledInt
  rw [hneg_pow, htau_eq]
  have hpow_lo : (2 * ((yl_n : ℝ) / yd) + 1) ^ (d - p - q) * ((yl_n : ℝ) / yd - 1) ^ (p + q) ≤
      (2 * tangY0 + 1) ^ (d - p - q) * (tangY0 - 1) ^ (p + q) :=
    mul_le_mul (pow_le_pow_left₀ hal_pos.le ha_le _) (pow_le_pow_left₀ hbl_pos.le hb_le _)
      (pow_nonneg hbl_pos.le _) (pow_nonneg (by linarith) _)
  have hpow_hi : (2 * tangY0 + 1) ^ (d - p - q) * (tangY0 - 1) ^ (p + q) ≤
      (2 * ((yh_n : ℝ) / yd) + 1) ^ (d - p - q) * ((yh_n : ℝ) / yd - 1) ^ (p + q) :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) ha_ge _) (pow_le_pow_left₀ (by linarith) hb_ge _)
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hscale_lo : (((2 * (yl_n : ℤ) + (yd : ℤ) : ℤ) : ℝ) ^ (d - p - q) *
      (((yl_n : ℤ) - (yd : ℤ) : ℤ) : ℝ) ^ (p + q)) / (yd : ℝ) ^ d =
      (2 * ((yl_n : ℝ) / yd) + 1) ^ (d - p - q) * ((yl_n : ℝ) / yd - 1) ^ (p + q) := by
    rw [← hpow_d, ← div_mul_div_comm, ← div_pow, ← div_pow, hdiv_al, hdiv_bl]
  have hscale_hi : (((2 * (yh_n : ℤ) + (yd : ℤ) : ℤ) : ℝ) ^ (d - p - q) *
      (((yh_n : ℤ) - (yd : ℤ) : ℤ) : ℝ) ^ (p + q)) / (yd : ℝ) ^ d =
      (2 * ((yh_n : ℝ) / yd) + 1) ^ (d - p - q) * ((yh_n : ℝ) / yd - 1) ^ (p + q) := by
    rw [← hpow_d, ← div_mul_div_comm, ← div_pow, ← div_pow, hdiv_ah, hdiv_bh]
  have hM : (0 : ℝ) ≤ if p = q then (1 : ℝ) else 2 := by split_ifs <;> norm_num
  by_cases ht : (q - p) % 3 = 0 <;> by_cases hb : (p + q) % 2 = 0
  · have htb : ((q - p) % 3 == 0) = true := beq_iff_eq.mpr ht
    have hbb : ((p + q) % 2 == 0) = true := beq_iff_eq.mpr hb
    rw [htb, hbb]
    simp only [ht, hb, ↓reduceIte, beq_self_eq_true, one_mul]
    have hrew : ((((if p == q then (1 : ℤ) else 2) * 2 * (2 * (yl_n : ℤ) + yd) ^ (d - p - q) *
        ((yl_n : ℤ) - yd) ^ (p + q) : ℤ) : ℝ)) / (2 * (yd : ℝ) ^ d) =
      (if p = q then (1 : ℝ) else 2) *
        ((((2 * (yl_n : ℤ) + yd : ℤ) : ℝ) ^ (d - p - q) * (((yl_n : ℤ) - yd : ℤ) : ℝ) ^ (p + q)) / (yd : ℝ) ^ d) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hmult_eq]; push_cast; ring
    rw [hrew, hscale_lo]
    by_cases hpq_eq : p = q
    · rw [if_pos hpq_eq]; norm_num; linarith
    · rw [if_neg hpq_eq]; norm_num; linarith
  · have htb : ((q - p) % 3 == 0) = true := beq_iff_eq.mpr ht
    have hbb : ((p + q) % 2 == 0) = false := beq_false_of_ne hb
    rw [htb, hbb]
    simp only [ht, hb, show (true == false) = false from rfl, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg]
    have hrew : ((-((if p == q then (1 : ℤ) else 2) * 2 * (2 * (yh_n : ℤ) + yd) ^ (d - p - q) *
        ((yh_n : ℤ) - yd) ^ (p + q) : ℤ) : ℤ) : ℝ) / (2 * (yd : ℝ) ^ d) =
      -((if p = q then (1 : ℝ) else 2) *
        ((((2 * (yh_n : ℤ) + yd : ℤ) : ℝ) ^ (d - p - q) * (((yh_n : ℤ) - yd : ℤ) : ℝ) ^ (p + q)) / (yd : ℝ) ^ d)) := by
      rw [Int.cast_neg, Int.cast_mul, Int.cast_mul, Int.cast_mul, hmult_eq]; push_cast; ring
    rw [hrew, hscale_hi]
    by_cases hpq_eq : p = q
    · rw [if_pos hpq_eq]; norm_num; linarith
    · rw [if_neg hpq_eq]; norm_num; linarith
  · have htb : ((q - p) % 3 == 0) = false := beq_false_of_ne ht
    have hbb : ((p + q) % 2 == 0) = true := beq_iff_eq.mpr hb
    rw [htb, hbb]
    simp only [ht, hb, show (false == true) = false from rfl, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    have hrew : ((-((if p == q then (1 : ℤ) else 2) * 1 * (2 * (yh_n : ℤ) + yd) ^ (d - p - q) *
        ((yh_n : ℤ) - yd) ^ (p + q) : ℤ) : ℤ) : ℝ) / (2 * (yd : ℝ) ^ d) =
      -((if p = q then (1 : ℝ) else 2) * (1 / 2) *
        ((((2 * (yh_n : ℤ) + yd : ℤ) : ℝ) ^ (d - p - q) * (((yh_n : ℤ) - yd : ℤ) : ℝ) ^ (p + q)) / (yd : ℝ) ^ d)) := by
      rw [Int.cast_neg, Int.cast_mul, Int.cast_mul, Int.cast_mul, hmult_eq]; push_cast; ring
    rw [hrew, hscale_hi]
    by_cases hpq_eq : p = q
    · rw [if_pos hpq_eq]; norm_num; linarith
    · rw [if_neg hpq_eq]; norm_num; linarith
  · have htb : ((q - p) % 3 == 0) = false := beq_false_of_ne ht
    have hbb : ((p + q) % 2 == 0) = false := beq_false_of_ne hb
    rw [htb, hbb]
    simp only [ht, hb, show (false == false) = true from rfl, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg]
    have hrew : ((((if p == q then (1 : ℤ) else 2) * 1 * (2 * (yl_n : ℤ) + yd) ^ (d - p - q) *
        ((yl_n : ℤ) - yd) ^ (p + q) : ℤ) : ℝ)) / (2 * (yd : ℝ) ^ d) =
      (if p = q then (1 : ℝ) else 2) * (1 / 2) *
        ((((2 * (yl_n : ℤ) + yd : ℤ) : ℝ) ^ (d - p - q) * (((yl_n : ℤ) - yd : ℤ) : ℝ) ^ (p + q)) / (yd : ℝ) ^ d) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hmult_eq]; push_cast; ring
    rw [hrew, hscale_lo]
    by_cases hpq_eq : p = q
    · rw [if_pos hpq_eq]; norm_num; linarith
    · rw [if_neg hpq_eq]; norm_num; linarith

/-- Fast pure-kernel integer Farkas dual checker for a sparse scaled dual vector
    `lam : List ((ℕ × ℕ) × ℕ)` (representing `λ_{(a, b)} = w / L ≥ 0`) at length `d`:
    checks:
    1. For every `(p, q) ∈ I_d \ {(0,0), (0,1), (0,2)}`:
       `L * cLoScaledInt(p, q) ≥ (2 * yd^d) * ∑_{((a, b), w) ∈ lam} w * M_int[(a, b)][(p, q)]`.
    2. At `(0, 0)`:
       `(L * cLoScaledInt(0, 0) - (2 * yd^d) * ∑ w * M_int[(a, b)][(0, 0)]) * yd^d > 2 * L * yh_n^(2*d)`. -/
def dotLamCol (T : List (List Eis)) (isDiag : Bool) (lam : List ((ℕ × ℕ) × ℕ)) : ℤ :=
  lam.foldl (fun acc ⟨⟨a, b⟩, w⟩ =>
    let e := tableGet T a b
    let m : ℤ := if isDiag then e.a else 2 * e.a - e.b
    acc + (w : ℤ) * m) 0

def checkColsAux (d yl_n yh_n yd L : ℕ) (scale2 : ℤ) (lam : List ((ℕ × ℕ) × ℕ)) :
    List (ℕ × ℕ) → Bool
  | [] => true
  | (p, q) :: rest =>
    let T := krawTable (d - p - q) p q
    let dSum := dotLamCol T (p == q) lam
    let cInt := cLoScaledInt d p q yl_n yh_n yd
    let ok : Bool :=
      if p == 0 && q == 0 then
        decide (((L : ℤ) * cInt - scale2 * dSum) * (yd : ℤ) ^ d > 2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d))
      else if p == 0 && (q == 1 || q == 2) then
        true
      else
        decide ((L : ℤ) * cInt ≥ scale2 * dSum)
    if ok then checkColsAux d yl_n yh_n yd L scale2 lam rest else false

def checkFarkasInt (d yl_n yh_n yd L : ℕ) (lam : List ((ℕ × ℕ) × ℕ)) : Bool :=
  let scale2 : ℤ := 2 * (yd : ℤ) ^ d
  checkColsAux d yl_n yh_n yd L scale2 lam (pairIndices d)

/-! ### 3b. Zero-multiplication divide-and-conquer fast kernel verifier `checkFarkasFast` -/

def Eis.mulW (x : Eis) : Eis := ⟨-x.b, x.a - x.b⟩
def Eis.mulW2 (x : Eis) : Eis := ⟨x.b - x.a, -x.a⟩

theorem Eis.mul_one_eq (x : Eis) : x.mul Eis.one = x := by
  cases x; simp [Eis.mul, Eis.one]

theorem Eis.mulW_eq (x : Eis) : x.mulW = x.mul Eis.w := by
  cases x; simp [Eis.mulW, Eis.mul, Eis.w]

theorem Eis.mulW2_eq (x : Eis) : x.mulW2 = x.mul Eis.w2 := by
  cases x; simp [Eis.mulW2, Eis.mul, Eis.w2]; ring

def mulLinRowR (prev cur : List Eis) : List Eis :=
  addRowEis (addRowEis cur (Eis.zero :: cur)) prev

def mulLinTableAuxR : List Eis → List (List Eis) → List (List Eis)
  | prev, [] => [prev]
  | prev, row :: rest => mulLinRowR prev row :: mulLinTableAuxR row rest

def mulLinTableR (T : List (List Eis)) : List (List Eis) :=
  mulLinTableAuxR [] T

def mulLinRowFn (f1 f2 : Eis → Eis) (prev cur : List Eis) : List Eis :=
  addRowEis (addRowEis cur (Eis.zero :: cur.map f2)) (prev.map f1)

def mulLinTableAuxFn (f1 f2 : Eis → Eis) : List Eis → List (List Eis) → List (List Eis)
  | prev, [] => [prev.map f1]
  | prev, row :: rest => mulLinRowFn f1 f2 prev row :: mulLinTableAuxFn f1 f2 row rest

def mulLinTableFn (f1 f2 : Eis → Eis) (T : List (List Eis)) : List (List Eis) :=
  mulLinTableAuxFn f1 f2 [] T

def iterR : ℕ → List (List Eis) → List (List Eis)
  | 0, T => T
  | k + 1, T => iterR k (mulLinTableR T)

def iterQ : ℕ → List (List Eis) → List (List Eis)
  | 0, T => T
  | k + 1, T => iterQ k (mulLinTableFn Eis.mulW2 Eis.mulW T)

private theorem scaleRowEis_one (xs : List Eis) : scaleRowEis Eis.one xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs _ => simp [scaleRowEis, Eis.mul_one_eq]

private theorem mulLinTableAuxR_eq : ∀ (prev : List Eis) (T : List (List Eis)),
    mulLinTableAuxR prev T = mulLinTableAux Eis.one Eis.one Eis.one prev T
  | prev, [] => by simp [mulLinTableAuxR, mulLinTableAux, scaleRowEis_one]
  | prev, row :: rest => by
    simp only [mulLinTableAuxR, mulLinTableAux, mulLinRowR, mulLinRow, shiftRowEis,
      scaleRowEis_one, mulLinTableAuxR_eq]
    have hmap : row.map (fun x => x.mul Eis.one) = row := scaleRowEis_one row
    rw [hmap]

theorem mulLinTableR_eq (T : List (List Eis)) :
    mulLinTableR T = mulLinTable Eis.one Eis.one Eis.one T :=
  mulLinTableAuxR_eq [] T

private theorem mulLinTableAuxFn_eq (c1 c2 : Eis) (f1 f2 : Eis → Eis)
    (h1 : ∀ x, f1 x = x.mul c1) (h2 : ∀ x, f2 x = x.mul c2) :
    ∀ (prev : List Eis) (T : List (List Eis)),
      mulLinTableAuxFn f1 f2 prev T = mulLinTableAux Eis.one c1 c2 prev T
  | prev, [] => by
    simp only [mulLinTableAuxFn, mulLinTableAux, scaleRowEis]
    congr 1; exact List.map_congr_left fun x _ => h1 x
  | prev, row :: rest => by
    simp only [mulLinTableAuxFn, mulLinTableAux, mulLinRowFn, mulLinRow, shiftRowEis,
      scaleRowEis, mulLinTableAuxFn_eq c1 c2 f1 f2 h1 h2]
    congr 1
    have hmap1 : row.map (fun x => x.mul Eis.one) = row := scaleRowEis_one row
    rw [hmap1, List.map_congr_left fun x _ => h2 x, List.map_congr_left fun x _ => h1 x]

theorem mulLinTableFn_eq (c1 c2 : Eis) (f1 f2 : Eis → Eis)
    (h1 : ∀ x, f1 x = x.mul c1) (h2 : ∀ x, f2 x = x.mul c2) (T : List (List Eis)) :
    mulLinTableFn f1 f2 T = mulLinTable Eis.one c1 c2 T :=
  mulLinTableAuxFn_eq c1 c2 f1 f2 h1 h2 [] T

theorem tableGet_mulLinTableR {T : List (List Eis)} {r p q : ℕ}
    (hT : ∀ a b, tableGet T a b = krawPolyFun r p q a b) (a b : ℕ) :
    tableGet (mulLinTableR T) a b = krawPolyFun (r + 1) p q a b := by
  rw [mulLinTableR_eq, tableGet_mulLinTable, krawPolyFun_step_r]
  unfold mulLinPoly; simp_rw [hT]

theorem tableGet_mulLinTableP {T : List (List Eis)} {r p q : ℕ}
    (hT : ∀ a b, tableGet T a b = krawPolyFun r p q a b) (a b : ℕ) :
    tableGet (mulLinTableFn Eis.mulW Eis.mulW2 T) a b = krawPolyFun r (p + 1) q a b := by
  rw [mulLinTableFn_eq Eis.w Eis.w2 Eis.mulW Eis.mulW2 Eis.mulW_eq Eis.mulW2_eq,
    tableGet_mulLinTable, krawPolyFun_step_p]
  unfold mulLinPoly; simp_rw [hT]

theorem tableGet_mulLinTableQ {T : List (List Eis)} {r p q : ℕ}
    (hT : ∀ a b, tableGet T a b = krawPolyFun r p q a b) (a b : ℕ) :
    tableGet (mulLinTableFn Eis.mulW2 Eis.mulW T) a b = krawPolyFun r p (q + 1) a b := by
  rw [mulLinTableFn_eq Eis.w2 Eis.w Eis.mulW2 Eis.mulW Eis.mulW2_eq Eis.mulW_eq,
    tableGet_mulLinTable, krawPolyFun_step_q]
  unfold mulLinPoly; simp_rw [hT]

theorem tableGet_iterR : ∀ (k : ℕ) {T : List (List Eis)} {r p q : ℕ},
    (∀ a b, tableGet T a b = krawPolyFun r p q a b) →
    ∀ a b, tableGet (iterR k T) a b = krawPolyFun (r + k) p q a b
  | 0, _, _, _, _, hT, a, b => by simpa [iterR] using hT a b
  | k + 1, T, r, p, q, hT, a, b => by
    simp only [iterR]
    have h1 := tableGet_iterR k (tableGet_mulLinTableR hT) a b
    rwa [show r + 1 + k = r + (k + 1) by omega] at h1

theorem tableGet_iterQ : ∀ (k : ℕ) {T : List (List Eis)} {r p q : ℕ},
    (∀ a b, tableGet T a b = krawPolyFun r p q a b) →
    ∀ a b, tableGet (iterQ k T) a b = krawPolyFun r p (q + k) a b
  | 0, _, _, _, _, hT, a, b => by simpa [iterQ] using hT a b
  | k + 1, T, r, p, q, hT, a, b => by
    simp only [iterQ]
    have h1 := tableGet_iterQ k (tableGet_mulLinTableQ hT) a b
    rwa [show q + 1 + k = q + (k + 1) by omega] at h1

def checkOneCol (d yl_n yh_n yd L : ℕ) (scale2 : ℤ) (lam : List ((ℕ × ℕ) × ℕ))
    (p q : ℕ) (T : List (List Eis)) : Bool :=
  let dSum := dotLamCol T (p == q) lam
  let cInt := cLoScaledInt d p q yl_n yh_n yd
  if p == 0 && q == 0 then
    decide (((L : ℤ) * cInt - scale2 * dSum) * (yd : ℤ) ^ d > 2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d))
  else if p == 0 && (q == 1 || q == 2) then
    true
  else
    decide ((L : ℤ) * cInt ≥ scale2 * dSum)

def checkRowDC (d yl_n yh_n yd L : ℕ) (scale2 : ℤ) (lam : List ((ℕ × ℕ) × ℕ))
    (p : ℕ) : ℕ → ℕ → ℕ → List (List Eis) → Bool
  | 0, _, _, _ => false
  | fuel + 1, off, len, T =>
    match len with
    | 0 => true
    | 1 => checkOneCol d yl_n yh_n yd L scale2 lam p (p + off) T
    | m + 2 =>
      let total := m + 2
      let mid := total / 2
      let right := total - mid
      let TL := iterR right T
      if checkRowDC d yl_n yh_n yd L scale2 lam p fuel off mid TL then
        let TR := iterQ mid T
        checkRowDC d yl_n yh_n yd L scale2 lam p fuel (off + mid) right TR
      else false

def checkAllRowsDC (d yl_n yh_n yd L : ℕ) (scale2 : ℤ) (lam : List ((ℕ × ℕ) × ℕ)) :
    ℕ → ℕ → List (List Eis) → Bool
  | 0, _, _ => true
  | rem + 1, p, Tp =>
    let len := d - 2 * p + 1
    if checkRowDC d yl_n yh_n yd L scale2 lam p len 0 len Tp then
      checkAllRowsDC d yl_n yh_n yd L scale2 lam rem (p + 1)
        (mulLinTableFn Eis.mulW2 Eis.mulW (mulLinTableFn Eis.mulW Eis.mulW2 Tp))
    else false

def checkFarkasFast (d yl_n yh_n yd L : ℕ) (lam : List ((ℕ × ℕ) × ℕ)) : Bool :=
  let scale2 : ℤ := 2 * (yd : ℤ) ^ d
  checkAllRowsDC d yl_n yh_n yd L scale2 lam (d / 2 + 1) 0 [[Eis.one]]

private theorem dotLamCol_eq_sum_of_table {T : List (List Eis)} {r p q : ℕ}
    (hT : ∀ a b, tableGet T a b = krawPolyFun r p q a b) (lam : List ((ℕ × ℕ) × ℕ)) :
    ∀ acc : ℤ,
      lam.foldl (fun a ⟨⟨i, j⟩, w⟩ =>
        let e := tableGet T i j
        let m : ℤ := if (p == q) then e.a else 2 * e.a - e.b
        a + (w : ℤ) * m) acc =
      acc + (lam.map fun ⟨⟨i, j⟩, w⟩ =>
        (w : ℤ) * (if p = q then (krawPolyFun r p q i j).a
          else 2 * (krawPolyFun r p q i j).a - (krawPolyFun r p q i j).b)).sum := by
  induction lam with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨⟨i, j⟩, w⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, hT]
    by_cases h : p = q <;> simp [h] <;> ring

private theorem checkOneCol_spec {d yl_n yh_n yd L p q : ℕ} {lam : List ((ℕ × ℕ) × ℕ)}
    {T : List (List Eis)}
    (hT : ∀ a b, tableGet T a b = krawPolyFun (d - p - q) p q a b)
    (hok : checkOneCol d yl_n yh_n yd L (2 * (yd : ℤ) ^ d) lam p q T = true) :
    let dSum := (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j p q).sum
    let cInt := cLoScaledInt d p q yl_n yh_n yd
    ((p, q) = (0, 0) →
      ((L : ℤ) * cInt - 2 * (yd : ℤ) ^ d * dSum) * (yd : ℤ) ^ d >
        2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d)) ∧
    ((p, q) ≠ (0, 0) → (p, q) ≠ (0, 1) → (p, q) ≠ (0, 2) →
      (L : ℤ) * cInt ≥ 2 * (yd : ℤ) ^ d * dSum) := by
  unfold checkOneCol at hok
  have hdot : dotLamCol T (p == q) lam =
      (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j p q).sum := by
    unfold dotLamCol krawEntryFun
    simpa using dotLamCol_eq_sum_of_table hT lam 0
  rw [hdot] at hok
  constructor
  · intro h00
    have hp0 : p = 0 := congrArg Prod.fst h00
    have hq0 : q = 0 := congrArg Prod.snd h00
    subst hp0; subst hq0
    simpa using hok
  · intro h00 h01 h02
    have h1 : (p == 0 && q == 0) = false := by
      cases hb : (p == 0 && q == 0)
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact h00 (Prod.ext hb.1 hb.2)
    have h2 : (p == 0 && (q == 1 || q == 2)) = false := by
      cases hb : (p == 0 && (q == 1 || q == 2))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb.2 with hq1 | hq2
        · exact h01 (Prod.ext hb.1 hq1)
        · exact h02 (Prod.ext hb.1 hq2)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    exact hok

private theorem checkRowDC_spec (d yl_n yh_n yd L : ℕ) (lam : List ((ℕ × ℕ) × ℕ)) (p : ℕ) :
    ∀ (fuel len off : ℕ) (T : List (List Eis)),
      off + len ≤ d - 2 * p + 1 →
      (∀ a b, tableGet T a b = krawPolyFun (d - 2 * p - (off + len - 1)) p (p + off) a b) →
      checkRowDC d yl_n yh_n yd L (2 * (yd : ℤ) ^ d) lam p fuel off len T = true →
      ∀ k, off ≤ k → k < off + len →
        let q := p + k
        let dSum := (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j p q).sum
        let cInt := cLoScaledInt d p q yl_n yh_n yd
        ((p, q) = (0, 0) →
          ((L : ℤ) * cInt - 2 * (yd : ℤ) ^ d * dSum) * (yd : ℤ) ^ d >
            2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d)) ∧
        ((p, q) ≠ (0, 0) → (p, q) ≠ (0, 1) → (p, q) ≠ (0, 2) →
          (L : ℤ) * cInt ≥ 2 * (yd : ℤ) ^ d * dSum) := by
  intro fuel
  induction fuel with
  | zero => intro len off T _ _ hcheck; simp [checkRowDC] at hcheck
  | succ fuel ih =>
    intro len off T hbound hT hcheck k hklo hkhi
    match len with
    | 0 => omega
    | 1 =>
      have hkeq : k = off := by omega
      subst hkeq
      have hT' : ∀ a b, tableGet T a b = krawPolyFun (d - p - (p + k)) p (p + k) a b := by
        intro a b; rw [hT a b]
        have : d - 2 * p - (k + 1 - 1) = d - p - (p + k) := by omega
        rw [this]
      exact checkOneCol_spec hT' (by simpa [checkRowDC] using hcheck)
    | m + 2 =>
      dsimp only [checkRowDC] at hcheck
      have hbool : ∀ (b c : Bool), (if b = true then c else false) = true → b = true ∧ c = true := by
        intro b c; cases b <;> simp
      obtain ⟨hL, hR⟩ := hbool _ _ hcheck
      set total := m + 2
      set mid := total / 2
      set right := total - mid
      by_cases hk : k < off + mid
      · have hTL : ∀ a b, tableGet (iterR right T) a b =
            krawPolyFun (d - 2 * p - (off + mid - 1)) p (p + off) a b := by
          intro a b
          rw [tableGet_iterR right hT a b]
          have : d - 2 * p - (off + total - 1) + right = d - 2 * p - (off + mid - 1) := by omega
          rw [this]
        exact ih mid off (iterR right T) (by omega) hTL hL k hklo hk
      · have hTR : ∀ a b, tableGet (iterQ mid T) a b =
            krawPolyFun (d - 2 * p - (off + mid + right - 1)) p (p + (off + mid)) a b := by
          intro a b
          rw [tableGet_iterQ mid hT a b]
          have h1 : off + total - 1 = off + mid + right - 1 := by omega
          have h2 : p + off + mid = p + (off + mid) := by omega
          rw [h1, h2]
        exact ih right (off + mid) (iterQ mid T) (by omega) hTR hR k (by omega) (by omega)

private theorem checkAllRowsDC_spec (d yl_n yh_n yd L : ℕ) (lam : List ((ℕ × ℕ) × ℕ)) :
    ∀ (rem p0 : ℕ) (Tp : List (List Eis)),
      (∀ a b, tableGet Tp a b = krawPolyFun 0 p0 p0 a b) →
      checkAllRowsDC d yl_n yh_n yd L (2 * (yd : ℤ) ^ d) lam rem p0 Tp = true →
      ∀ p q, p0 ≤ p → p < p0 + rem → p ≤ q → p + q ≤ d →
        let dSum := (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j p q).sum
        let cInt := cLoScaledInt d p q yl_n yh_n yd
        ((p, q) = (0, 0) →
          ((L : ℤ) * cInt - 2 * (yd : ℤ) ^ d * dSum) * (yd : ℤ) ^ d >
            2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d)) ∧
        ((p, q) ≠ (0, 0) → (p, q) ≠ (0, 1) → (p, q) ≠ (0, 2) →
          (L : ℤ) * cInt ≥ 2 * (yd : ℤ) ^ d * dSum) := by
  intro rem
  induction rem with
  | zero => intro p0 Tp _ _ p q hlo hhi _ _; omega
  | succ rem ih =>
    intro p0 Tp hTp hcheck p q hlo hhi hpq hsum
    unfold checkAllRowsDC at hcheck
    have hbool : ∀ (b c : Bool), (if b = true then c else false) = true → b = true ∧ c = true := by
      intro b c; cases b <;> simp
    obtain ⟨hrow, hnext⟩ := hbool _ _ hcheck
    by_cases hp : p = p0
    · subst hp
      have hTp' : ∀ a b, tableGet Tp a b =
          krawPolyFun (d - 2 * p - (0 + (d - 2 * p + 1) - 1)) p (p + 0) a b := by
        intro a b; rw [hTp a b]
        have h1 : d - 2 * p - (0 + (d - 2 * p + 1) - 1) = 0 := by omega
        rw [h1, Nat.add_zero]
      have hres := checkRowDC_spec d yl_n yh_n yd L lam p (d - 2 * p + 1) (d - 2 * p + 1) 0 Tp (by omega) hTp' hrow
        (q - p) (by omega) (by omega)
      have hqp : p + (q - p) = q := by omega
      simpa [hqp] using hres
    · have hTp1 : ∀ a b,
          tableGet (mulLinTableFn Eis.mulW2 Eis.mulW (mulLinTableFn Eis.mulW Eis.mulW2 Tp)) a b =
          krawPolyFun 0 (p0 + 1) (p0 + 1) a b :=
        fun a b => tableGet_mulLinTableQ (tableGet_mulLinTableP hTp) a b
      exact ih (p0 + 1) _ hTp1 hnext p q (by omega) (by omega) hpq hsum

private theorem checkFarkasFast_spec (d yl_n yh_n yd L : ℕ) (lam : List ((ℕ × ℕ) × ℕ))
    (hcert : checkFarkasFast d yl_n yh_n yd L lam = true) :
    ∀ pq ∈ pairIndices d,
      let dSum := (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j pq.1 pq.2).sum
      let cInt := cLoScaledInt d pq.1 pq.2 yl_n yh_n yd
      (pq = (0, 0) →
        ((L : ℤ) * cInt - 2 * (yd : ℤ) ^ d * dSum) * (yd : ℤ) ^ d >
          2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d)) ∧
      (pq ≠ (0, 0) → pq ≠ (0, 1) → pq ≠ (0, 2) →
        (L : ℤ) * cInt ≥ 2 * (yd : ℤ) ^ d * dSum) := by
  intro ⟨p, q⟩ hpq
  have hmem : p ≤ q ∧ p + q ≤ d := by
    simp only [pairIndices, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hpq
    rcases hpq with ⟨p', hp', off, hoff, rfl, rfl⟩; omega
  have hbase : ∀ a b, tableGet [[Eis.one]] a b = krawPolyFun 0 0 0 a b := by
    intro a b; simp only [tableGet, krawPolyFun]; cases a <;> cases b <;> simp
  exact checkAllRowsDC_spec d yl_n yh_n yd L lam (d / 2 + 1) 0 [[Eis.one]] hbase hcert
    p q (Nat.zero_le p) (by omega) hmem.1 hmem.2

private theorem dotLamCol_eq_sum (r p q : ℕ) (lam : List ((ℕ × ℕ) × ℕ)) :
    ∀ acc : ℤ,
      lam.foldl (fun a ⟨⟨i, j⟩, w⟩ =>
        let e := tableGet (krawTable r p q) i j
        let m : ℤ := if (p == q) then e.a else 2 * e.a - e.b
        a + (w : ℤ) * m) acc =
      acc + (lam.map fun ⟨⟨i, j⟩, w⟩ =>
        (w : ℤ) * (if p = q then (krawPolyFun r p q i j).a
          else 2 * (krawPolyFun r p q i j).a - (krawPolyFun r p q i j).b)).sum := by
  induction lam with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨⟨i, j⟩, w⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, tableGet_krawTable]
    by_cases h : p = q <;> simp [h] <;> ring

private theorem checkColsAux_spec (d yl_n yh_n yd L : ℕ) (lam : List ((ℕ × ℕ) × ℕ)) :
    ∀ (ps : List (ℕ × ℕ)),
      checkColsAux d yl_n yh_n yd L (2 * (yd : ℤ) ^ d) lam ps = true →
      ∀ pq ∈ ps,
        let dSum := (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j pq.1 pq.2).sum
        let cInt := cLoScaledInt d pq.1 pq.2 yl_n yh_n yd
        (pq = (0, 0) →
          ((L : ℤ) * cInt - 2 * (yd : ℤ) ^ d * dSum) * (yd : ℤ) ^ d >
            2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d)) ∧
        (pq ≠ (0, 0) → pq ≠ (0, 1) → pq ≠ (0, 2) →
          (L : ℤ) * cInt ≥ 2 * (yd : ℤ) ^ d * dSum) := by
  intro ps
  induction ps with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨p, q⟩
    intro hcheck pq hpq
    dsimp only [checkColsAux] at hcheck
    have hbool : ∀ (b c : Bool), (if b = true then c else false) = true → b = true ∧ c = true := by
      intro b c; cases b <;> simp
    obtain ⟨hok_def, hcheck_tl⟩ := hbool _ _ hcheck
    have htl := ih hcheck_tl
    rcases List.mem_cons.mp hpq with rfl | hmem
    · have hdot : dotLamCol (krawTable (d - p - q) p q) (p == q) lam =
          (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j p q).sum := by
        unfold dotLamCol krawEntryFun
        simpa using dotLamCol_eq_sum (d - p - q) p q lam 0
      rw [hdot] at hok_def
      constructor
      · intro h00
        have hp0 : p = 0 := congrArg Prod.fst h00
        have hq0 : q = 0 := congrArg Prod.snd h00
        subst hp0; subst hq0
        simpa using hok_def
      · intro h00 h01 h02
        have h1 : (p == 0 && q == 0) = false := by
          cases hb : (p == 0 && q == 0)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hb
            exact h00 (Prod.ext hb.1 hb.2)
        have h2 : (p == 0 && (q == 1 || q == 2)) = false := by
          cases hb : (p == 0 && (q == 1 || q == 2))
          · rfl
          · exfalso; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
            rcases hb.2 with hq1 | hq2
            · exact h01 (Prod.ext hb.1 hq1)
            · exact h02 (Prod.ext hb.1 hq2)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok_def
        exact hok_def
    · exact htl pq hmem

section Soundness
open Classical in
attribute [local instance] Classical.propDecidable

private theorem sum_lam_swap {d L : ℕ} (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (lam : List ((ℕ × ℕ) × ℕ)) :
    (lam.map fun ⟨⟨a, b⟩, w⟩ =>
      ((w : ℝ) / L) * ∑ pq ∈ (pairIndices d).toFinset,
        (krawEntryFun d a b pq.1 pq.2 : ℝ) * (dualWeightCount C_perp pq.1 pq.2 : ℝ)).sum =
    ∑ pq ∈ (pairIndices d).toFinset,
      (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) / (L : ℝ) *
        (dualWeightCount C_perp pq.1 pq.2 : ℝ) := by
  induction lam with
  | nil => simp
  | cons hd_l tl_l ih =>
    rcases hd_l with ⟨⟨a, b⟩, w⟩
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pq _ => ?_
    push_cast
    ring

/-- **Master Soundness Theorem for Track B (Theorem 4C):**
    If `checkFarkasInt d yl_n yh_n yd L lam = true` (pure-kernel `rfl`), then EVERY linear code
    `C_perp ≤ 𝔽₃^d` with `Y_(0,1) = 0` and `Y_(0,2) = 0` satisfies `tangY0 ^ (2 * d) < ZPairReal C_perp tangY0`. -/
theorem pair_code_obstruction_of_spec
    {d yl_n yh_n yd L : ℕ} {lam : List ((ℕ × ℕ) × ℕ)}
    (hd : 2 ≤ d) (hyd : 0 < yd) (hL : 0 < L)
    (hl2 : (2 : ℝ) < (yl_n : ℝ) / yd)
    (hly : (yl_n : ℝ) / yd ≤ tangY0)
    (hyh : tangY0 ≤ (yh_n : ℝ) / yd)
    (hspec : ∀ pq ∈ pairIndices d,
      let dSum := (lam.map fun ⟨⟨i, j⟩, w⟩ => (w : ℤ) * krawEntryFun d i j pq.1 pq.2).sum
      let cInt := cLoScaledInt d pq.1 pq.2 yl_n yh_n yd
      (pq = (0, 0) →
        ((L : ℤ) * cInt - 2 * (yd : ℤ) ^ d * dSum) * (yd : ℤ) ^ d >
          2 * (L : ℤ) * (yh_n : ℤ) ^ (2 * d)) ∧
      (pq ≠ (0, 0) → pq ≠ (0, 1) → pq ≠ (0, 2) →
        (L : ℤ) * cInt ≥ 2 * (yd : ℤ) ^ d * dSum))
    (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (hY01 : dualWeightCount C_perp 0 1 = 0)
    (hY02 : dualWeightCount C_perp 0 2 = 0) :
    tangY0 ^ (2 * d) < ZPairReal C_perp tangY0 := by
  have hId_mem : ∀ pq : ℕ × ℕ, pq ∈ (pairIndices d).toFinset ↔ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 ≤ d := by
    intro ⟨p, q⟩
    simp only [List.mem_toFinset, pairIndices, List.mem_flatMap, List.mem_range, List.mem_map,
      Prod.mk.injEq]
    constructor
    · rintro ⟨p', hp', off, hoff, rfl, rfl⟩; omega
    · rintro ⟨hpq, hsum⟩; exact ⟨p, by omega, q - p, by omega, rfl, by omega⟩
  have h00_mem : (0, 0) ∈ (pairIndices d).toFinset := (hId_mem (0, 0)).mpr ⟨le_rfl, Nat.zero_le d⟩
  have h01_mem : (0, 1) ∈ (pairIndices d).toFinset := (hId_mem (0, 1)).mpr ⟨by omega, by omega⟩
  have h02_mem : (0, 2) ∈ (pairIndices d).toFinset := (hId_mem (0, 2)).mpr ⟨by omega, by omega⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hyd_pos : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
  have h2yd_pos : (0 : ℝ) < 2 * (yd : ℝ) ^ d := by positivity
  -- Nonnegativity of the weighted MacWilliams sum over `lam`
  have hmac_sum : 0 ≤ (lam.map fun ⟨⟨a, b⟩, w⟩ =>
      ((w : ℝ) / L) * ∑ pq ∈ (pairIndices d).toFinset,
        (krawEntryFun d a b pq.1 pq.2 : ℝ) * (dualWeightCount C_perp pq.1 pq.2 : ℝ)).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨⟨⟨a, b⟩, w⟩, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg w) hL_pos.le)
      (krawEntryFun_macwilliams_nonneg C_perp a b)
  -- Swap `lam.sum` and `∑_{pq ∈ I_d}`
  rw [sum_lam_swap] at hmac_sum
  -- Lower bound `ZPairReal C_perp tangY0` by `cLoScaledInt / (2 * yd^d)`
  have hZ_ge : ∑ pq ∈ (pairIndices d).toFinset,
      ((cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d)) *
        (dualWeightCount C_perp pq.1 pq.2 : ℝ) ≤ ZPairReal C_perp tangY0 := by
    rw [ZPairReal_eq_sum_cPair]
    refine Finset.sum_le_sum fun pq hpq => ?_
    have hpq' := (hId_mem pq).mp hpq
    exact mul_le_mul_of_nonneg_right
      (cLoScaledInt_le_cPair hpq'.1 hpq'.2 hyd hl2 hly hyh) (Nat.cast_nonneg _)
  -- Subtract the nonnegative MacWilliams combination
  have hdiff : ∑ pq ∈ (pairIndices d).toFinset,
      ((cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) -
        (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) / (L : ℝ)) *
        (dualWeightCount C_perp pq.1 pq.2 : ℝ) ≤ ZPairReal C_perp tangY0 := by
    have : ∑ pq ∈ (pairIndices d).toFinset,
        ((cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) -
          (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) / (L : ℝ)) *
          (dualWeightCount C_perp pq.1 pq.2 : ℝ) =
      (∑ pq ∈ (pairIndices d).toFinset,
        ((cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d)) *
          (dualWeightCount C_perp pq.1 pq.2 : ℝ)) -
      (∑ pq ∈ (pairIndices d).toFinset,
        (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) / (L : ℝ) *
          (dualWeightCount C_perp pq.1 pq.2 : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun pq _ => by ring
    linarith
  -- Isolate `(0, 0)` and drop all remaining nonnegative terms (`(0, 1)` and `(0, 2)` vanish)
  have h00_le : (cLoScaledInt d 0 0 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) -
      (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b 0 0).sum : ℤ) : ℝ) / (L : ℝ) ≤
      ZPairReal C_perp tangY0 := by
    have hsplit := (Finset.add_sum_erase (pairIndices d).toFinset
      (fun pq => ((cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) -
        (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) / (L : ℝ)) *
        (dualWeightCount C_perp pq.1 pq.2 : ℝ)) h00_mem).symm
    rw [hsplit, dualWeightCount_zero_zero, Nat.cast_one, mul_one] at hdiff
    have hrest_nn : 0 ≤ ∑ pq ∈ (pairIndices d).toFinset.erase (0, 0),
        ((cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) -
          (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) / (L : ℝ)) *
          (dualWeightCount C_perp pq.1 pq.2 : ℝ) := by
      refine Finset.sum_nonneg fun pq hpq => ?_
      have hne00 : pq ≠ (0, 0) := (Finset.mem_erase.mp hpq).1
      have hmem : pq ∈ pairIndices d := List.mem_toFinset.mp (Finset.mem_erase.mp hpq).2
      by_cases h01 : pq = (0, 1)
      · rw [h01, hY01, Nat.cast_zero, mul_zero]
      · by_cases h02 : pq = (0, 2)
        · rw [h02, hY02, Nat.cast_zero, mul_zero]
        · apply mul_nonneg _ (Nat.cast_nonneg _)
          have hge_int := (hspec pq hmem).2 hne00 h01 h02
          have hge_r : (2 * (yd : ℝ) ^ d) *
              (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b pq.1 pq.2).sum : ℤ) : ℝ) ≤
              (L : ℝ) * (cLoScaledInt d pq.1 pq.2 yl_n yh_n yd : ℝ) := by exact_mod_cast hge_int
          rw [sub_nonneg, div_le_div_iff₀ hL_pos h2yd_pos]
          linarith
    linarith
  -- Compare `(0, 0)` objective against `(yh_n / yd)^(2 * d) ≥ tangY0^(2 * d)`
  have hgt_int := (hspec (0, 0) (List.mem_toFinset.mp h00_mem)).1 rfl
  have hgt_r : 2 * (L : ℝ) * (yh_n : ℝ) ^ (2 * d) <
      ((L : ℝ) * (cLoScaledInt d 0 0 yl_n yh_n yd : ℝ) -
        2 * (yd : ℝ) ^ d *
          (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b 0 0).sum : ℤ) : ℝ)) *
        (yd : ℝ) ^ d := by exact_mod_cast hgt_int
  have hyh_pow : tangY0 ^ (2 * d) ≤ ((yh_n : ℝ) / yd) ^ (2 * d) :=
    pow_le_pow_left₀ tangY0_pos.le hyh (2 * d)
  have hobj_gt : ((yh_n : ℝ) / yd) ^ (2 * d) <
      (cLoScaledInt d 0 0 yl_n yh_n yd : ℝ) / (2 * (yd : ℝ) ^ d) -
      (((lam.map fun ⟨⟨a, b⟩, w⟩ => (w : ℤ) * krawEntryFun d a b 0 0).sum : ℤ) : ℝ) / (L : ℝ) := by
    rw [div_pow]
    have hden1 : (0 : ℝ) < (yd : ℝ) ^ (2 * d) := by positivity
    have hden2 : (0 : ℝ) < 2 * (yd : ℝ) ^ d * (L : ℝ) := by positivity
    rw [div_sub_div _ _ h2yd_pos.ne' hL_pos.ne', div_lt_div_iff₀ hden1 hden2]
    have hpow2 : (yd : ℝ) ^ (2 * d) = (yd : ℝ) ^ d * (yd : ℝ) ^ d := by
      rw [← pow_add, show d + d = 2 * d by omega]
    rw [hpow2]
    nlinarith [pow_pos hyd_pos d]
  linarith

theorem pair_code_obstruction_of_checkFarkasInt
    {d yl_n yh_n yd L : ℕ} {lam : List ((ℕ × ℕ) × ℕ)}
    (hd : 2 ≤ d) (hyd : 0 < yd) (hL : 0 < L)
    (hl2 : (2 : ℝ) < (yl_n : ℝ) / yd)
    (hly : (yl_n : ℝ) / yd ≤ tangY0)
    (hyh : tangY0 ≤ (yh_n : ℝ) / yd)
    (hcert : checkFarkasInt d yl_n yh_n yd L lam = true)
    (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (hY01 : dualWeightCount C_perp 0 1 = 0)
    (hY02 : dualWeightCount C_perp 0 2 = 0) :
    tangY0 ^ (2 * d) < ZPairReal C_perp tangY0 :=
  pair_code_obstruction_of_spec hd hyd hL hl2 hly hyh
    (checkColsAux_spec d yl_n yh_n yd L lam (pairIndices d) hcert) C_perp hY01 hY02

theorem pair_code_obstruction_of_checkFarkasFast
    {d yl_n yh_n yd L : ℕ} {lam : List ((ℕ × ℕ) × ℕ)}
    (hd : 2 ≤ d) (hyd : 0 < yd) (hL : 0 < L)
    (hl2 : (2 : ℝ) < (yl_n : ℝ) / yd)
    (hly : (yl_n : ℝ) / yd ≤ tangY0)
    (hyh : tangY0 ≤ (yh_n : ℝ) / yd)
    (hcert : checkFarkasFast d yl_n yh_n yd L lam = true)
    (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (hY01 : dualWeightCount C_perp 0 1 = 0)
    (hY02 : dualWeightCount C_perp 0 2 = 0) :
    tangY0 ^ (2 * d) < ZPairReal C_perp tangY0 :=
  pair_code_obstruction_of_spec hd hyd hL hl2 hly hyh
    (checkFarkasFast_spec d yl_n yh_n yd L lam hcert) C_perp hY01 hY02

/-! ### 4. Direct base cases `d = 1` and `d = 2` (for unconditional `d ≤ 22` closure) -/

theorem pair_code_base_d1 (C_perp : Submodule (ZMod 3) (Fin 1 → ZMod 3)) :
    tangY0 ^ (2 * 1) ≤ ZPairReal C_perp tangY0 := by
  rw [ZPairReal_eq_sum_cPair]
  have h1 : pairIndices 1 = [(0, 0), (0, 1)] := by decide
  rw [h1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.sum_insert (by decide : (0, 0) ∉ ({(0, 1)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton, dualWeightCount_zero_zero, Nat.cast_one, mul_one]
  -- Check `dualWeightCount C_perp 0 1 ∈ {0, 1}`!
  have h01_le : dualWeightCount C_perp 0 1 ≤ 1 := by
    unfold dualWeightCount
    have hsub : (Finset.univ.filter fun u : C_perp => count1 u.1 = 0 ∧ count2 u.1 = 1).card ≤
        (Finset.univ.filter fun u : Fin 1 → ZMod 3 => count1 u = 0 ∧ count2 u = 1).card := by
      refine Finset.card_le_card_of_injOn Subtype.val
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have hcard1 : (Finset.univ.filter fun u : Fin 1 → ZMod 3 => count1 u = 0 ∧ count2 u = 1).card = 1 := by
      decide
    omega
  have hc00 : cPair 1 0 0 tangY0 = 2 * tangY0 + 1 := by
    simp [cPair]
  have hc01 : cPair 1 0 1 tangY0 = tangY0 - 1 := by
    simp [cPair, show ¬ (3 : ℕ) ∣ 1 by decide]
    ring
  rw [hc00, hc01]
  have hy2 := tangY0_gt_two
  have hy3 := tangY0_lt_three
  have h01_nn : (0 : ℝ) ≤ (dualWeightCount C_perp 0 1 : ℝ) := Nat.cast_nonneg _
  -- Even at `Y_(0,1) = 0`, `2 * y0 + 1 ≥ y0^2`? Check: `2*2.355 + 1 = 5.710 > 5.547 = y0^2`!
  have h2y1 : tangY0 ^ 2 ≤ 2 * tangY0 + 1 := by
    have hhi := tangY0_lt_hi
    nlinarith
  nlinarith

theorem pair_code_base_d2 (C_perp : Submodule (ZMod 3) (Fin 2 → ZMod 3)) :
    tangY0 ^ (2 * 2) ≤ ZPairReal C_perp tangY0 := by
  -- Either `C_perp` has a weight-1 vector (use `convex_reduction_weight1` + `d = 1`),
  -- or a `(1, 1)` vector (`Y_(0,2) > 0`, use `convex_reduction_weight2` + `d = 0`),
  -- or `Y_(0,1) = Y_(0,2) = 0`, in which case ONLY `(0,0)` and `(1,1)` (`(1,2)`/`(2,1)`) can appear!
  by_cases h1 : ∃ i₀ : Fin 2, Pi.single i₀ (1 : ZMod 3) ∈ C_perp
  · obtain ⟨i₀, hi₀⟩ := h1
    obtain ⟨C', _, hred⟩ := convex_reduction_weight1 C_perp i₀ hi₀
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (pair_code_base_d1 C') (hred hlt)
  · push Not at h1
    by_cases h2 : (Pi.single (0 : Fin 2) (1 : ZMod 3) + Pi.single (1 : Fin 2) (1 : ZMod 3)) ∈ C_perp
    · obtain ⟨C0, Cproj, _, _, hred⟩ :=
        convex_reduction_weight2 C_perp (by decide : (0 : Fin 2) ≠ 1) h2 (h1 0)
      by_contra hlt; push Not at hlt
      have h0 : ∀ C : Submodule (ZMod 3) (Fin 0 → ZMod 3), tangY0 ^ (2 * 0) ≤ ZPairReal C tangY0 := by
        intro C
        unfold ZPairReal
        have hc1 : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨0, C.zero_mem⟩⟩
        have hc2 : 1 ≤ Fintype.card (orthoCode C) := Fintype.card_pos_iff.mpr ⟨⟨0, (orthoCode C).zero_mem⟩⟩
        simp only [Nat.zero_sub, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have h1' : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast hc1
        have h2' : (1 : ℝ) ≤ Fintype.card (orthoCode C) := by exact_mod_cast hc2
        nlinarith
      rcases hred hlt with hlt0 | hlt1
      · exact not_lt_of_ge (h0 C0) hlt0
      · exact not_lt_of_ge (h0 Cproj) hlt1
    · -- No `(1,0)`, `(0,1)`, `(1,1)` in `C_perp`! So `Y_(0,1) = Y_(0,2) = 0`!
      rw [ZPairReal_eq_sum_cPair]
      have hp2 : pairIndices 2 = [(0, 0), (0, 1), (0, 2), (1, 1)] := by decide
      rw [hp2]
      have hY01 : dualWeightCount C_perp 0 1 = 0 := by
        unfold dualWeightCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hc1, hc2⟩
        have hex2 : ∃ i : Fin 2, u.1 i = 2 := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < count2 u.1)
          exact ⟨i, (Finset.mem_filter.mp hi).2⟩
        obtain ⟨i₀, hi₀⟩ := hex2
        have hother : ∀ j : Fin 2, j ≠ i₀ → u.1 j = 0 := by
          intro j hj
          rcases zmod3_cases (u.1 j) with h | h | h
          · exact h
          · exfalso
            have : 0 < count1 u.1 := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
            omega
          · exfalso
            have hle : 2 ≤ count2 u.1 := by
              have hsub : ({i₀, j} : Finset (Fin 2)) ⊆ Finset.univ.filter fun k => u.1 k = 2 := by
                intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
                · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair hj.symm] at hc; exact hc
            omega
        have hu_eq : Pi.single i₀ (1 : ZMod 3) = (2 : ZMod 3) • u.1 := by
          funext j
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]; decide
          · simp [hj, hother j hj]
        exact h1 i₀ (hu_eq ▸ C_perp.smul_mem 2 u.2)
      have hY02 : dualWeightCount C_perp 0 2 = 0 := by
        unfold dualWeightCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨_, hc2⟩
        have hall2 : ∀ i : Fin 2, u.1 i = 2 := by
          have hcard : (Finset.univ.filter fun i : Fin 2 => u.1 i = 2) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [count2] using hc2)
          intro i
          have : i ∈ Finset.univ.filter fun k : Fin 2 => u.1 k = 2 :=
            Finset.eq_univ_iff_forall.mp hcard i
          exact (Finset.mem_filter.mp this).2
        have hu_eq : (Pi.single (0 : Fin 2) (1 : ZMod 3) + Pi.single (1 : Fin 2) (1 : ZMod 3)) =
            (2 : ZMod 3) • u.1 := by
          funext j; fin_cases j <;> simp [hall2] <;> decide
        exact h2 (hu_eq ▸ C_perp.smul_mem 2 u.2)
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.sum_insert (by decide : (0, 0) ∉ ({(0, 1), (0, 2), (1, 1)} : Finset (ℕ × ℕ))),
        Finset.sum_insert (by decide : (0, 1) ∉ ({(0, 2), (1, 1)} : Finset (ℕ × ℕ))),
        Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1)} : Finset (ℕ × ℕ))),
        Finset.sum_singleton, dualWeightCount_zero_zero, hY01, hY02,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
      have hc00 : cPair 2 0 0 tangY0 = (2 * tangY0 + 1) ^ 2 := by simp [cPair]
      have hc11 : cPair 2 1 1 tangY0 = (tangY0 - 1) ^ 2 := by simp [cPair]; ring
      rw [hc00, hc11]
      have hc_cub := tangY0_cubed
      have hy2 := tangY0_gt_two
      have h11_nn : 0 ≤ (tangY0 - 1) ^ 2 * (dualWeightCount C_perp 1 1 : ℝ) :=
        mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hge : tangY0 ^ 4 ≤ (2 * tangY0 + 1) ^ 2 := by
        have h4 : tangY0 ^ 4 = 3 * tangY0 ^ 2 + 6 * tangY0 := by linear_combination tangY0 * hc_cub
        nlinarith
      change tangY0 ^ 4 ≤ _
      linarith

end Soundness

end VPlusTetra
