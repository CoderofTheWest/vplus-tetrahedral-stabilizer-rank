/-
VPlusTetra.VPlusCert1A
======================
Complete kernel-verified certificate `combined_rs_primary` (316 Region 2 boxes across
8 split chunks, plus Region 1 analytic `(0, x_ana]` and Region 3 antitone `[x_hi, 1]`).
Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1A1
import VPlusTetra.VPlusCert1A2
import VPlusTetra.VPlusCert1A3
import VPlusTetra.VPlusCert1A4
import VPlusTetra.VPlusCert1A5
import VPlusTetra.VPlusCert1A6
import VPlusTetra.VPlusCert1A7
import VPlusTetra.VPlusCert1A8

namespace VPlusTetra

theorem cert1A_r2_covers :
    ∀ x ∈ Set.Icc (xAna1A : ℝ) (xHi1A : ℝ),
      ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cert1A_chunk1_covers) cert1A_chunk2_covers) cert1A_chunk3_covers) cert1A_chunk4_covers) cert1A_chunk5_covers) cert1A_chunk6_covers) cert1A_chunk7_covers) cert1A_chunk8_covers

theorem cert1A_covers :
    LayoutValid spec1A ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) (xAna1A : ℝ),
      binEntropy x + (spec1A.rho1 : ℝ) * Real.log (1 - (1 - qS spec1A) * x) +
        (if spec1A.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec1A) * x * (1 - x)) else 0) +
        (spec1A.unis.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec1A) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec1A) spec1A.M_N (spec1A.rho_tN : ℝ) x < 0) ∧
    (∀ x ∈ Set.Icc (spec1A.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ))) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec1A x ≤ -(1 / (dyadicScale : ℝ)))) :=
  cert_covers_Icc_of_valid spec1A_valid spec1A_Kmax_lt rN1A_eq
    qS1A_ok qN1A_ok r1_1A_ok r3_1A_ok xAna1A_le_x0 cert1A_r2_covers

end VPlusTetra
