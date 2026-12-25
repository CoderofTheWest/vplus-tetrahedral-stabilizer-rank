/-
VPlusTetra.VPlusCert2A
======================
Complete kernel-verified certificate `combined_pure1pool` (267 Region 2 boxes across
6 split chunks, plus Region 1 analytic `(0, x_ana]` and Region 3 antitone `[x_hi, 1]`).
Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2A1
import VPlusTetra.VPlusCert2A2
import VPlusTetra.VPlusCert2A3
import VPlusTetra.VPlusCert2A4
import VPlusTetra.VPlusCert2A5
import VPlusTetra.VPlusCert2A6

namespace VPlusTetra

theorem cert2A_r2_covers :
    ∀ x ∈ Set.Icc (xAna2A : ℝ) (xHi2A : ℝ),
      ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cert2A_chunk1_covers) cert2A_chunk2_covers) cert2A_chunk3_covers) cert2A_chunk4_covers) cert2A_chunk5_covers) cert2A_chunk6_covers

theorem cert2A_covers :
    LayoutValid spec2A ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) (xAna2A : ℝ),
      binEntropy x + (spec2A.rho1 : ℝ) * Real.log (1 - (1 - qS spec2A) * x) +
        (if spec2A.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec2A) * x * (1 - x)) else 0) +
        (spec2A.unis.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec2A) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec2A) spec2A.M_N (spec2A.rho_tN : ℝ) x < 0) ∧
    (∀ x ∈ Set.Icc (spec2A.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ))) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec2A x ≤ -(1 / (dyadicScale : ℝ)))) :=
  cert_covers_Icc_of_valid spec2A_valid spec2A_Kmax_lt rN2A_eq
    qS2A_ok qN2A_ok r1_2A_ok r3_2A_ok xAna2A_le_x0 cert2A_r2_covers

end VPlusTetra
