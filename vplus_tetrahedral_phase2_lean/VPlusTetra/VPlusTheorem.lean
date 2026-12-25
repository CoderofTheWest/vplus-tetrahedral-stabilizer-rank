/-
VPlusTetra.VPlusTheorem
=======================
Track C — Final Kernel-Verified Headline Theorems for the Qutrit `V_+` Tetrahedral Bound
(and `|H_3⟩` Strange-State Pure-Product & Full Qutrit Stabilizer Rank).

Wires together:
- Track A (`TangProp6.d4Rank_norStdVec_three_rpow`): unconditional pure-product `D_n` bound
  `d4Rank (norStdVec n) ≤ 8 · 3^{(389886729 / 10^9) · n}`
- Section 1 (`VPlusGeometry`), Sections 2–4 (`VPlusTrace`), Section 5 (`VPlusAnalytic`)
- Tier 1A pure-kernel dyadic interval verifier (`VPlusInterval`)
- All 4 split pure-kernel `rfl` Region 2 certificates (`VPlusCert1A`, `VPlusCert1B`,
  `VPlusCert2A`, `VPlusCert2B`, totaling 1,104 verified boxes + analytic Region 1 & Region 3):
  1. **Theorem 1A (Unconditional Combined RS-Pairs, `< 0.3993`):**
     `limsup_n log₃(symVPlusRank n)/n < 3993/10000` (316 boxes, `RS-pairs(1/2,7,6)` + Lemma 12).
  2. **Theorem 1B (Standalone RS-Pairs, `< 0.4061`, conditional on `HuntR2Rung1Hyp`):**
     `limsup_n log₃(symVPlusRank n)/n < 4061/10000` (276 boxes, `RS-pairs(1/2,7,6)` + Lemma 12).
  3. **Theorem 2A (Unconditional Combined Pure-1-Pool, `< 0.3998`, zero Lemma 12):**
     `limsup_n log₃(symVPlusRank n)/n < 1999/5000` (267 boxes, zero `(A,B)` split).
  4. **Theorem 2B (Standalone Pure-1-Pool, `< 0.4062`, zero Lemma 12, conditional on `HuntR2Rung1Hyp`):**
     `limsup_n log₃(symVPlusRank n)/n < 2031/5000` (245 boxes, zero `(A,B)` split).

Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide` (`Lean.ofReduceBool`).
-/
import VPlusTetra.TangProp6
import VPlusTetra.VPlusCert1A
import VPlusTetra.VPlusCert1B
import VPlusTetra.VPlusCert2A
import VPlusTetra.VPlusCert2B

namespace VPlusTetra

/-- Explicit Hunt R2 Rung 1 Norrell pure-product rank hypothesis (`p_N = 401531 / 10^6`).
    Used ONLY as an explicit hypothesis for standalone Theorems 1B and 2B.
    Theorems 1A (`< 0.3993`) and 2A (`< 0.3998`) are 100% unconditional via Track A
    (`TangProp6.d4Rank_norStdVec_three_rpow`). -/
def HuntR2Rung1Hyp : Prop :=
  ∃ C_N : ℝ, 0 < C_N ∧
    ∀ n : ℕ, (d4Rank (norStdVec n) : ℝ) ≤ C_N * (3 : ℝ) ^ ((401531 / 1000000 : ℝ) * (n : ℝ))

private theorem rat_cast_eq_div_real {q : ℚ} {n : ℤ} {d : ℕ}
    (hn : q.num = n) (hd : q.den = d) :
    (q : ℝ) = (n : ℝ) / (d : ℝ) := by
  rw [Rat.cast_def, hn, hd]

private theorem inv_dyadicScale_pos : (0 : ℝ) < 1 / (dyadicScale : ℝ) := by
  unfold dyadicScale; norm_num

/-! ### Theorem 1A: Unconditional Combined RS-Pairs Bound (`< 0.3993`, 316 boxes) -/

theorem vplus_combined_rs_exp_bound :
    ∃ b' : ℝ, b' < (3993 / 10000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨hv, _, hneg⟩ := cert1A_covers
  have hpN : (spec1A.p_N : ℝ) = (389886729 / 1000000000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec1A.p_N) (n := 389886729) (d := 1000000000) rfl rfl
  have hb : (spec1A.b : ℝ) = (3993 / 10000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec1A.b) (n := 3993) (d := 10000) rfl rfl
  have hNor : ∀ n : ℕ, (d4Rank (norStdVec n) : ℝ) ≤ 8 * (3 : ℝ) ^ ((spec1A.p_N : ℝ) * (n : ℝ)) := by
    intro n; rw [hpN]; exact d4Rank_norStdVec_three_rpow n
  obtain ⟨b', hb', C, hC, hbd⟩ :=
    vplus_strict_exp_bound_of_cert hv (by norm_num : (0 : ℝ) < 8) hNor inv_dyadicScale_pos hneg
  exact ⟨b', hb ▸ hb', C, hC, hbd⟩

theorem vplus_combined_rs_limsup_lt :
    Filter.limsup (fun n : ℕ => Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ))) Filter.atTop <
      (3993 / 10000 : ℝ) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_combined_rs_exp_bound
  exact vplus_limsup_lt_of_strict_exp hb' hC hbd

theorem h3_combined_rs_bound :
    ∃ b' : ℝ, b' < (3993 / 10000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (d4Rank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (prodStabRank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (stabRankP 3 (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_combined_rs_exp_bound
  exact ⟨b', hb', C, hC, fun n => h3_ranks_le_of_symVPlus_bound hbd n⟩

/-! ### Theorem 1B: Standalone RS-Pairs Bound (`< 0.4061`, 276 boxes, conditional on `HuntR2Rung1Hyp`) -/

theorem vplus_standalone_rs_exp_bound (hR2 : HuntR2Rung1Hyp) :
    ∃ b' : ℝ, b' < (4061 / 10000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨C_N, hCN, hNor0⟩ := hR2
  obtain ⟨hv, _, hneg⟩ := cert1B_covers
  have hpN : (spec1B.p_N : ℝ) = (401531 / 1000000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec1B.p_N) (n := 401531) (d := 1000000) rfl rfl
  have hb : (spec1B.b : ℝ) = (4061 / 10000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec1B.b) (n := 4061) (d := 10000) rfl rfl
  have hNor : ∀ n : ℕ, (d4Rank (norStdVec n) : ℝ) ≤ C_N * (3 : ℝ) ^ ((spec1B.p_N : ℝ) * (n : ℝ)) := by
    intro n; rw [hpN]; exact hNor0 n
  obtain ⟨b', hb', C, hC, hbd⟩ :=
    vplus_strict_exp_bound_of_cert hv hCN hNor inv_dyadicScale_pos hneg
  exact ⟨b', hb ▸ hb', C, hC, hbd⟩

theorem vplus_standalone_rs_limsup_lt (hR2 : HuntR2Rung1Hyp) :
    Filter.limsup (fun n : ℕ => Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ))) Filter.atTop <
      (4061 / 10000 : ℝ) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_standalone_rs_exp_bound hR2
  exact vplus_limsup_lt_of_strict_exp hb' hC hbd

theorem h3_standalone_rs_bound (hR2 : HuntR2Rung1Hyp) :
    ∃ b' : ℝ, b' < (4061 / 10000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (d4Rank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (prodStabRank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (stabRankP 3 (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_standalone_rs_exp_bound hR2
  exact ⟨b', hb', C, hC, fun n => h3_ranks_le_of_symVPlus_bound hbd n⟩

/-! ### Theorem 2A: Unconditional Combined Pure-1-Pool Bound (`< 0.3998`, 267 boxes, zero Lemma 12) -/

theorem vplus_combined_pure1pool_exp_bound :
    ∃ b' : ℝ, b' < (1999 / 5000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨hv, _, hneg⟩ := cert2A_covers
  have hpN : (spec2A.p_N : ℝ) = (389886729 / 1000000000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec2A.p_N) (n := 389886729) (d := 1000000000) rfl rfl
  have hb : (spec2A.b : ℝ) = (1999 / 5000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec2A.b) (n := 1999) (d := 5000) rfl rfl
  have hNor : ∀ n : ℕ, (d4Rank (norStdVec n) : ℝ) ≤ 8 * (3 : ℝ) ^ ((spec2A.p_N : ℝ) * (n : ℝ)) := by
    intro n; rw [hpN]; exact d4Rank_norStdVec_three_rpow n
  obtain ⟨b', hb', C, hC, hbd⟩ :=
    vplus_strict_exp_bound_of_cert hv (by norm_num : (0 : ℝ) < 8) hNor inv_dyadicScale_pos hneg
  exact ⟨b', hb ▸ hb', C, hC, hbd⟩

theorem vplus_combined_pure1pool_limsup_lt :
    Filter.limsup (fun n : ℕ => Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ))) Filter.atTop <
      (1999 / 5000 : ℝ) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_combined_pure1pool_exp_bound
  exact vplus_limsup_lt_of_strict_exp hb' hC hbd

theorem h3_combined_pure1pool_bound :
    ∃ b' : ℝ, b' < (1999 / 5000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (d4Rank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (prodStabRank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (stabRankP 3 (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_combined_pure1pool_exp_bound
  exact ⟨b', hb', C, hC, fun n => h3_ranks_le_of_symVPlus_bound hbd n⟩

/-! ### Theorem 2B: Standalone Pure-1-Pool Bound (`< 0.4062`, 245 boxes, zero Lemma 12, conditional) -/

theorem vplus_standalone_pure1pool_exp_bound (hR2 : HuntR2Rung1Hyp) :
    ∃ b' : ℝ, b' < (2031 / 5000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (symVPlusRank n : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨C_N, hCN, hNor0⟩ := hR2
  obtain ⟨hv, _, hneg⟩ := cert2B_covers
  have hpN : (spec2B.p_N : ℝ) = (401531 / 1000000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec2B.p_N) (n := 401531) (d := 1000000) rfl rfl
  have hb : (spec2B.b : ℝ) = (2031 / 5000 : ℝ) := by
    simpa using rat_cast_eq_div_real (q := spec2B.b) (n := 2031) (d := 5000) rfl rfl
  have hNor : ∀ n : ℕ, (d4Rank (norStdVec n) : ℝ) ≤ C_N * (3 : ℝ) ^ ((spec2B.p_N : ℝ) * (n : ℝ)) := by
    intro n; rw [hpN]; exact hNor0 n
  obtain ⟨b', hb', C, hC, hbd⟩ :=
    vplus_strict_exp_bound_of_cert hv hCN hNor inv_dyadicScale_pos hneg
  exact ⟨b', hb ▸ hb', C, hC, hbd⟩

theorem vplus_standalone_pure1pool_limsup_lt (hR2 : HuntR2Rung1Hyp) :
    Filter.limsup (fun n : ℕ => Real.log (symVPlusRank n : ℝ) / (Real.log 3 * (n : ℝ))) Filter.atTop <
      (2031 / 5000 : ℝ) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_standalone_pure1pool_exp_bound hR2
  exact vplus_limsup_lt_of_strict_exp hb' hC hbd

theorem h3_standalone_pure1pool_bound (hR2 : HuntR2Rung1Hyp) :
    ∃ b' : ℝ, b' < (2031 / 5000 : ℝ) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (d4Rank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (prodStabRank (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) ∧
        (stabRankP 3 (h3Vec n) : ℝ) ≤ C * (3 : ℝ) ^ (b' * (n : ℝ)) := by
  obtain ⟨b', hb', C, hC, hbd⟩ := vplus_standalone_pure1pool_exp_bound hR2
  exact ⟨b', hb', C, hC, fun n => h3_ranks_le_of_symVPlus_bound hbd n⟩

end VPlusTetra
