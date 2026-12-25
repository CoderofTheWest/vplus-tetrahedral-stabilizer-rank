/-
VPlusTetra.VPlusCert2B
======================
Complete kernel-verified certificate `standalone_pure1pool` (245 Region 2 boxes across
5 split chunks, plus Region 1 analytic `(0, x_ana]` and Region 3 antitone `[x_hi, 1]`).
Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2B1
import VPlusTetra.VPlusCert2B2
import VPlusTetra.VPlusCert2B3
import VPlusTetra.VPlusCert2B4
import VPlusTetra.VPlusCert2B5

namespace VPlusTetra

theorem cert2B_r2_covers :
    ∀ x ∈ Set.Icc (xAna2B : ℝ) (xHi2B : ℝ),
      ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cert2B_chunk1_covers) cert2B_chunk2_covers) cert2B_chunk3_covers) cert2B_chunk4_covers) cert2B_chunk5_covers

theorem cert2B_covers :
    LayoutValid spec2B ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) (xAna2B : ℝ),
      binEntropy x + (spec2B.rho1 : ℝ) * Real.log (1 - (1 - qS spec2B) * x) +
        (if spec2B.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec2B) * x * (1 - x)) else 0) +
        (spec2B.unis.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec2B) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec2B) spec2B.M_N (spec2B.rho_tN : ℝ) x < 0) ∧
    (∀ x ∈ Set.Icc (spec2B.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ))) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec2B x ≤ -(1 / (dyadicScale : ℝ)))) :=
  cert_covers_Icc_of_valid spec2B_valid spec2B_Kmax_lt rN2B_eq
    qS2B_ok qN2B_ok r1_2B_ok r3_2B_ok xAna2B_le_x0 cert2B_r2_covers

end VPlusTetra
