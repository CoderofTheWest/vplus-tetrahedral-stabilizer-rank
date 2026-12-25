/-
VPlusTetra.VPlusCert1B
======================
Complete kernel-verified certificate `standalone_rs_primary` (276 Region 2 boxes across
6 split chunks, plus Region 1 analytic `(0, x_ana]` and Region 3 antitone `[x_hi, 1]`).
Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1B1
import VPlusTetra.VPlusCert1B2
import VPlusTetra.VPlusCert1B3
import VPlusTetra.VPlusCert1B4
import VPlusTetra.VPlusCert1B5
import VPlusTetra.VPlusCert1B6

namespace VPlusTetra

theorem cert1B_r2_covers :
    ∀ x ∈ Set.Icc (xAna1B : ℝ) (xHi1B : ℝ),
      ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cert1B_chunk1_covers) cert1B_chunk2_covers) cert1B_chunk3_covers) cert1B_chunk4_covers) cert1B_chunk5_covers) cert1B_chunk6_covers

theorem cert1B_covers :
    LayoutValid spec1B ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) (xAna1B : ℝ),
      binEntropy x + (spec1B.rho1 : ℝ) * Real.log (1 - (1 - qS spec1B) * x) +
        (if spec1B.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec1B) * x * (1 - x)) else 0) +
        (spec1B.unis.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec1B) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec1B) spec1B.M_N (spec1B.rho_tN : ℝ) x < 0) ∧
    (∀ x ∈ Set.Icc (spec1B.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ))) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec1B x ≤ -(1 / (dyadicScale : ℝ)))) :=
  cert_covers_Icc_of_valid spec1B_valid spec1B_Kmax_lt rN1B_eq
    qS1B_ok qN1B_ok r1_1B_ok r3_1B_ok xAna1B_le_x0 cert1B_r2_covers

end VPlusTetra
