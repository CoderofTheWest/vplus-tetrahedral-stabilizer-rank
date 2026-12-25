import VPlusTetra.PairCodeDuals1
import VPlusTetra.PairCodeDuals2
import VPlusTetra.PairCodeDuals3
import VPlusTetra.PairCodeDuals21
import VPlusTetra.PairCodeDuals22

/-!
# Track B Unconditional Pair-Code Obstruction Closure (`0 ≤ d ≤ 22`)

Combines:
- **Theorem 4A** (`convex_reduction_weight1`, `convex_reduction_weight2` in
  `PairCodeObstruction.lean`): exact reduction peeling off any weight-1 or weight-2
  `(1, 1)` dual codeword via strictly positive convex weights summing to `1`.
- **Base cases** (`d = 0`, `pair_code_base_d1`, `pair_code_base_d2`).
- **Theorem 4C** (`pair_code_reduced_d3` .. `pair_code_reduced_d22`): pure-kernel `rfl`
  Farkas dual certificates eliminating all reduced codes (`Y_(0,1) = Y_(0,2) = 0`) for
  every length `d ∈ {3, ..., 22}`.

Result: unconditionally, for EVERY `d ≤ 22` and EVERY linear code `C_perp ≤ 𝔽₃^d`,
  `tangY0 ^ (2 * d) ≤ ZPairReal C_perp tangY0`.
-/

namespace VPlusTetra

/-- If `C_perp` contains no standard basis vector `e_i`, then `Y_(0,1)(C_perp) = 0`. -/
theorem dualWeightCount_zero_one_eq_zero_of_no_single {d : ℕ}
    (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (hno1 : ∀ i : Fin d, Pi.single i (1 : ZMod 3) ∉ C_perp) :
    dualWeightCount C_perp 0 1 = 0 := by
  classical
  unfold dualWeightCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ ⟨hc1, hc2⟩
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by simpa [count2] using hc2)
  have hu_i₀ : u.1 i₀ = 2 := by
    have : i₀ ∈ Finset.univ.filter (fun i : Fin d => u.1 i = 2) := by
      rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp this).2
  have hu_eq : Pi.single i₀ (1 : ZMod 3) = (2 : ZMod 3) • u.1 := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [hu_i₀]; decide
    · have hnot2 : u.1 j ≠ 2 := by
        intro h2
        have : j ∈ Finset.univ.filter (fun i : Fin d => u.1 i = 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩
        rw [hi₀_eq, Finset.mem_singleton] at this
        exact hj this
      have hnot1 : u.1 j ≠ 1 := by
        intro h1
        have hpos : 0 < count1 u.1 :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
        omega
      have hu0 : u.1 j = 0 := by
        rcases zmod3_cases (u.1 j) with h | h | h
        · exact h
        · exact absurd h hnot1
        · exact absurd h hnot2
      simp [hj, hu0]
  exact hno1 i₀ (hu_eq ▸ C_perp.smul_mem 2 u.2)

/-- If `C_perp` contains no weight-2 `(1, 1)` vector `e_{i₁} + e_{i₂}` (`i₁ ≠ i₂`),
    then `Y_(0,2)(C_perp) = 0`. -/
theorem dualWeightCount_zero_two_eq_zero_of_no_pair {d : ℕ}
    (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3))
    (hno2 : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ →
      Pi.single i₁ (1 : ZMod 3) + Pi.single i₂ (1 : ZMod 3) ∉ C_perp) :
    dualWeightCount C_perp 0 2 = 0 := by
  classical
  unfold dualWeightCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ ⟨hc1, hc2⟩
  obtain ⟨i₁, i₂, hne, hpair_eq⟩ := Finset.card_eq_two.mp (by simpa [count2] using hc2)
  have hu_i₁ : u.1 i₁ = 2 := by
    have : i₁ ∈ Finset.univ.filter (fun i : Fin d => u.1 i = 2) := by
      rw [hpair_eq]; exact Finset.mem_insert_self i₁ {i₂}
    exact (Finset.mem_filter.mp this).2
  have hu_i₂ : u.1 i₂ = 2 := by
    have : i₂ ∈ Finset.univ.filter (fun i : Fin d => u.1 i = 2) := by
      rw [hpair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    exact (Finset.mem_filter.mp this).2
  have hu_eq : Pi.single i₁ (1 : ZMod 3) + Pi.single i₂ (1 : ZMod 3) = (2 : ZMod 3) • u.1 := by
    funext j
    by_cases hj1 : j = i₁
    · subst hj1; simp [hne, hu_i₁]; decide
    · by_cases hj2 : j = i₂
      · subst hj2; simp [hne.symm, hu_i₂]; decide
      · have hnot2 : u.1 j ≠ 2 := by
          intro h2
          have : j ∈ Finset.univ.filter (fun i : Fin d => u.1 i = 2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩
          rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact hj1 rfl
          · exact hj2 rfl
        have hnot1 : u.1 j ≠ 1 := by
          intro h1
          have hpos : 0 < count1 u.1 :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩
          omega
        have hu0 : u.1 j = 0 := by
          rcases zmod3_cases (u.1 j) with h | h | h
          · exact h
          · exact absurd h hnot1
          · exact absurd h hnot2
        simp [hj1, hj2, hu0]
  exact hno2 i₁ i₂ hne (hu_eq ▸ C_perp.smul_mem 2 u.2)

/-- Base case `d = 0`. -/
theorem pair_code_base_d0 (C_perp : Submodule (ZMod 3) (Fin 0 → ZMod 3)) :
    tangY0 ^ (2 * 0) ≤ ZPairReal C_perp tangY0 := by
  classical
  unfold ZPairReal
  have hc1 : 1 ≤ Fintype.card C_perp := Fintype.card_pos_iff.mpr ⟨⟨0, C_perp.zero_mem⟩⟩
  have hc2 : 1 ≤ Fintype.card (orthoCode C_perp) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, (orthoCode C_perp).zero_mem⟩⟩
  simp only [Nat.zero_sub, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h1 : (1 : ℝ) ≤ Fintype.card C_perp := by exact_mod_cast hc1
  have h2 : (1 : ℝ) ≤ Fintype.card (orthoCode C_perp) := by exact_mod_cast hc2
  nlinarith

/-- Dispatch reduced-code strict obstruction across all pure-kernel certified lengths `3 ≤ d ≤ 22`. -/
theorem pair_code_reduced_3_to_22 :
    ∀ (d : ℕ), 3 ≤ d → d ≤ 22 →
      ∀ (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)),
        dualWeightCount C_perp 0 1 = 0 →
        dualWeightCount C_perp 0 2 = 0 →
        tangY0 ^ (2 * d) < ZPairReal C_perp tangY0 := by
  intro d hlo hhi C_perp h01 h02
  match d with
  | 3 => exact pair_code_reduced_d3 C_perp h01 h02
  | 4 => exact pair_code_reduced_d4 C_perp h01 h02
  | 5 => exact pair_code_reduced_d5 C_perp h01 h02
  | 6 => exact pair_code_reduced_d6 C_perp h01 h02
  | 7 => exact pair_code_reduced_d7 C_perp h01 h02
  | 8 => exact pair_code_reduced_d8 C_perp h01 h02
  | 9 => exact pair_code_reduced_d9 C_perp h01 h02
  | 10 => exact pair_code_reduced_d10 C_perp h01 h02
  | 11 => exact pair_code_reduced_d11 C_perp h01 h02
  | 12 => exact pair_code_reduced_d12 C_perp h01 h02
  | 13 => exact pair_code_reduced_d13 C_perp h01 h02
  | 14 => exact pair_code_reduced_d14 C_perp h01 h02
  | 15 => exact pair_code_reduced_d15 C_perp h01 h02
  | 16 => exact pair_code_reduced_d16 C_perp h01 h02
  | 17 => exact pair_code_reduced_d17 C_perp h01 h02
  | 18 => exact pair_code_reduced_d18 C_perp h01 h02
  | 19 => exact pair_code_reduced_d19 C_perp h01 h02
  | 20 => exact pair_code_reduced_d20 C_perp h01 h02
  | 21 => exact pair_code_reduced_d21 C_perp h01 h02
  | 22 => exact pair_code_reduced_d22 C_perp h01 h02
  | 0 | 1 | 2 | _ + 23 => omega

/-- **Track B Headline Theorem (Unconditional Pair-Code Obstruction, `0 ≤ d ≤ 22`):**
    For EVERY length `d ≤ 22` and EVERY linear code `C_perp ≤ 𝔽₃^d` (with NO hypotheses on
    `Y_(0,1)` or `Y_(0,2)`), the pair-code partition function satisfies
      `ZPairReal C_perp tangY0 ≥ tangY0 ^ (2 * d)`.
    In particular, no pair-code ensemble at length `d ≤ 22` can beat the Tang Prop. 6
    cubic exponent `γ_0 = (1/2) log_3(y_0)`. -/
theorem pair_code_obstruction_unconditional_le_22 :
    ∀ (d : ℕ), d ≤ 22 →
      ∀ (C_perp : Submodule (ZMod 3) (Fin d → ZMod 3)),
        tangY0 ^ (2 * d) ≤ ZPairReal C_perp tangY0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hle C_perp
    match d with
    | 0 => exact pair_code_base_d0 C_perp
    | 1 => exact pair_code_base_d1 C_perp
    | 2 => exact pair_code_base_d2 C_perp
    | k + 3 =>
      by_cases h1 : ∃ i₀ : Fin (k + 3), Pi.single i₀ (1 : ZMod 3) ∈ C_perp
      · obtain ⟨i₀, hi₀⟩ := h1
        obtain ⟨C', _, hred⟩ := convex_reduction_weight1 C_perp i₀ hi₀
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge (ih (k + 2) (by omega) (by omega) C') (hred hlt)
      · push Not at h1
        by_cases h2 : ∃ (i₁ i₂ : Fin (k + 3)), i₁ ≠ i₂ ∧
            Pi.single i₁ (1 : ZMod 3) + Pi.single i₂ (1 : ZMod 3) ∈ C_perp
        · obtain ⟨i₁, i₂, hne, hv⟩ := h2
          obtain ⟨C0, Cproj, _, _, hred⟩ := convex_reduction_weight2 C_perp hne hv (h1 i₁)
          by_contra hlt
          push Not at hlt
          rcases hred hlt with hlt0 | hlt1
          · exact not_lt_of_ge (ih (k + 1) (by omega) (by omega) C0) hlt0
          · exact not_lt_of_ge (ih (k + 1) (by omega) (by omega) Cproj) hlt1
        · push Not at h2
          have h01 := dualWeightCount_zero_one_eq_zero_of_no_single C_perp h1
          have h02 := dualWeightCount_zero_two_eq_zero_of_no_pair C_perp h2
          exact (pair_code_reduced_3_to_22 (k + 3) (by omega) hle C_perp h01 h02).le

end VPlusTetra
