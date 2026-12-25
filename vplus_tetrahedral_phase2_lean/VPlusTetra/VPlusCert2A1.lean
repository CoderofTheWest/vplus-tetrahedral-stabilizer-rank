/-
VPlusTetra.VPlusCert2A1
=======================
Certificate `combined_pure1pool` — Region 2 chunk 1/6 (45 boxes: [1/10000000, 7/640]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2A_1_1 : List BoxCert := [
  { xL := mkQ (1) 10000000, xR := mkQ (1) 5000000, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1429) 921, mkQ (1429) 921] },
  { xL := mkQ (1) 5000000, xR := mkQ (1) 2500000, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1429) 921, mkQ (1429) 921] },
  { xL := mkQ (1) 2500000, xR := mkQ (1) 1250000, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1429) 921, mkQ (1429) 921] },
  { xL := mkQ (1) 1250000, xR := mkQ (1) 625000, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1429) 921, mkQ (1429) 921] },
  { xL := mkQ (1) 625000, xR := mkQ (1) 312500, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1429) 921, mkQ (1429) 921] },
  { xL := mkQ (1) 312500, xR := mkQ (1) 156250, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1429) 921, mkQ (1725) 1112] },
  { xL := mkQ (1) 156250, xR := mkQ (1) 78125, V1 := mkQ (979) 892, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (1725) 1112, mkQ (2493) 1607] },
  { xL := mkQ (1) 78125, xR := mkQ (2) 78125, V1 := mkQ (2003) 1825, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (2493) 1607, mkQ (1413) 911] },
  { xL := mkQ (2) 78125, xR := mkQ (4) 78125, V1 := mkQ (1024) 933, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1429) 921, mkQ (76) 49, mkQ (1735) 1119] },
  { xL := mkQ (4) 78125, xR := mkQ (8) 78125, V1 := mkQ (1069) 974, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1725) 1112, mkQ (1923) 1240, mkQ (708) 457] }
]

private theorem ok2A_1_1 : checkBoxes siv2A (mkQ (1) 10000000) (mkQ (8) 78125) boxes2A_1_1 = true := rfl

private theorem cov2A_1_1 : ∀ x ∈ Set.Icc ((mkQ (1) 10000000 : ℚ) : ℝ) ((mkQ (8) 78125 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_1_1]) (siv2A_eq ▸ ok2A_1_1)

private def boxes2A_1_2 : List BoxCert := [
  { xL := mkQ (8) 78125, xR := mkQ (16) 78125, V1 := mkQ (1204) 1097, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (76) 49, mkQ (2974) 1919, mkQ (2293) 1482] },
  { xL := mkQ (16) 78125, xR := mkQ (32) 78125, V1 := mkQ (1519) 1384, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (107) 69, mkQ (2884) 1863, mkQ (54) 35] },
  { xL := mkQ (32) 78125, xR := mkQ (64) 78125, V1 := mkQ (2194) 1999, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2947) 1901, mkQ (2798) 1811, mkQ (2773) 1807] },
  { xL := mkQ (64) 78125, xR := mkQ (96) 78125, V1 := mkQ (45) 41, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (708) 457, mkQ (1921) 1247, mkQ (579) 380] },
  { xL := mkQ (96) 78125, xR := mkQ (128) 78125, V1 := mkQ (1541) 1404, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2883) 1862, mkQ (2730) 1777, mkQ (2557) 1690] },
  { xL := mkQ (128) 78125, xR := mkQ (32) 15625, V1 := mkQ (1777) 1619, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1761) 1138, mkQ (2416) 1577, mkQ (1291) 859] },
  { xL := mkQ (32) 15625, xR := mkQ (192) 78125, V1 := mkQ (1237) 1127, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2549) 1648, mkQ (2171) 1421, mkQ (775) 519] },
  { xL := mkQ (192) 78125, xR := mkQ (224) 78125, V1 := mkQ (1428) 1301, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2218) 1435, mkQ (579) 380, mkQ (2445) 1648] },
  { xL := mkQ (224) 78125, xR := mkQ (256) 78125, V1 := mkQ (1945) 1772, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2798) 1811, mkQ (1445) 951, mkQ (1461) 991] },
  { xL := mkQ (256) 78125, xR := mkQ (288) 78125, V1 := mkQ (326) 297, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3085) 1998, mkQ (1229) 811, mkQ (2920) 1993] }
]

private theorem ok2A_1_2 : checkBoxes siv2A (mkQ (8) 78125) (mkQ (288) 78125) boxes2A_1_2 = true := rfl

private theorem cov2A_1_2 : ∀ x ∈ Set.Icc ((mkQ (8) 78125 : ℚ) : ℝ) ((mkQ (288) 78125 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_1_2]) (siv2A_eq ▸ ok2A_1_2)

private def boxes2A_1_3 : List BoxCert := [
  { xL := mkQ (288) 78125, xR := mkQ (64) 15625, V1 := mkQ (281) 256, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2424) 1571, mkQ (659) 436, mkQ (2533) 1739] },
  { xL := mkQ (64) 15625, xR := mkQ (352) 78125, V1 := mkQ (1742) 1587, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1658) 1075, mkQ (2937) 1948, mkQ (2027) 1400] },
  { xL := mkQ (352) 78125, xR := mkQ (384) 78125, V1 := mkQ (1562) 1423, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (800) 519, mkQ (1418) 943, mkQ (2786) 1935] },
  { xL := mkQ (384) 78125, xR := mkQ (416) 78125, V1 := mkQ (1809) 1648, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1921) 1247, mkQ (2998) 1999, mkQ (2431) 1698] },
  { xL := mkQ (416) 78125, xR := mkQ (448) 78125, V1 := mkQ (1101) 1003, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2939) 1909, mkQ (914) 611, mkQ (541) 380] },
  { xL := mkQ (448) 78125, xR := mkQ (96) 15625, V1 := mkQ (337) 307, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1871) 1216, mkQ (852) 571, mkQ (2689) 1899] },
  { xL := mkQ (96) 15625, xR := mkQ (512) 78125, V1 := mkQ (1404) 1279, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (263) 171, mkQ (710) 477, mkQ (2279) 1618] },
  { xL := mkQ (512) 78125, xR := mkQ (17461) 2500000, V1 := mkQ (146) 133, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1165) 758, mkQ (1265) 852, mkQ (1631) 1164] },
  { xL := mkQ (17461) 2500000, xR := mkQ (35999) 5000000, V1 := mkQ (685) 624, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1739) 1132, mkQ (1027) 693, mkQ (2318) 1661] },
  { xL := mkQ (35999) 5000000, xR := mkQ (9269) 1250000, V1 := mkQ (1325) 1207, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2645) 1722, mkQ (2217) 1498, mkQ (2447) 1758] }
]

private theorem ok2A_1_3 : checkBoxes siv2A (mkQ (288) 78125) (mkQ (9269) 1250000) boxes2A_1_3 = true := rfl

private theorem cov2A_1_3 : ∀ x ∈ Set.Icc ((mkQ (288) 78125 : ℚ) : ℝ) ((mkQ (9269) 1250000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_1_3]) (siv2A_eq ▸ ok2A_1_3)

private def boxes2A_1_4 : List BoxCert := [
  { xL := mkQ (9269) 1250000, xR := mkQ (38153) 5000000, V1 := mkQ (640) 583, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2793) 1819, mkQ (2087) 1412, mkQ (2528) 1821] },
  { xL := mkQ (38153) 5000000, xR := mkQ (3923) 500000, V1 := mkQ (2122) 1933, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1552) 1011, mkQ (2843) 1926, mkQ (1976) 1427] },
  { xL := mkQ (3923) 500000, xR := mkQ (40307) 5000000, V1 := mkQ (1931) 1759, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2773) 1807, mkQ (317) 215, mkQ (2483) 1798] },
  { xL := mkQ (40307) 5000000, xR := mkQ (5173) 625000, V1 := mkQ (1987) 1810, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1169) 762, mkQ (2671) 1814, mkQ (1762) 1279] },
  { xL := mkQ (5173) 625000, xR := mkQ (42461) 5000000, V1 := mkQ (2043) 1861, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1851) 1207, mkQ (2053) 1396, mkQ (2123) 1545] },
  { xL := mkQ (42461) 5000000, xR := mkQ (21769) 2500000, V1 := mkQ (2099) 1912, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2378) 1551, mkQ (2347) 1598, mkQ (1638) 1195] },
  { xL := mkQ (21769) 2500000, xR := mkQ (8923) 1000000, V1 := mkQ (752) 685, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1971) 1286, mkQ (1847) 1259, mkQ (309) 226] },
  { xL := mkQ (8923) 1000000, xR := mkQ (11423) 1250000, V1 := mkQ (1358) 1237, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2813) 1836, mkQ (2920) 1993, mkQ (1817) 1332] },
  { xL := mkQ (11423) 1250000, xR := mkQ (46769) 5000000, V1 := mkQ (101) 92, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1763) 1151, mkQ (742) 507, mkQ (2275) 1672] },
  { xL := mkQ (46769) 5000000, xR := mkQ (23923) 2500000, V1 := mkQ (2177) 1983, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2893) 1889, mkQ (19) 13, mkQ (2442) 1799] }
]

private theorem ok2A_1_4 : checkBoxes siv2A (mkQ (9269) 1250000) (mkQ (23923) 2500000) boxes2A_1_4 = true := rfl

private theorem cov2A_1_4 : ∀ x ∈ Set.Icc ((mkQ (9269) 1250000 : ℚ) : ℝ) ((mkQ (23923) 2500000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_1_4]) (siv2A_eq ▸ ok2A_1_4)

private def boxes2A_1_5 : List BoxCert := [
  { xL := mkQ (23923) 2500000, xR := mkQ (48923) 5000000, V1 := mkQ (1066) 971, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2102) 1373, mkQ (2581) 1768, mkQ (2458) 1815] },
  { xL := mkQ (48923) 5000000, xR := mkQ (1) 100, V1 := mkQ (662) 603, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (476) 311, mkQ (2875) 1972, mkQ (2617) 1937] },
  { xL := mkQ (1) 100, xR := mkQ (33) 3200, V1 := mkQ (460) 419, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1325) 866, mkQ (2245) 1542, mkQ (295) 219] },
  { xL := mkQ (33) 3200, xR := mkQ (17) 1600, V1 := mkQ (1335) 1216, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2057) 1345, mkQ (2831) 1948, mkQ (1889) 1407] },
  { xL := mkQ (17) 1600, xR := mkQ (7) 640, V1 := mkQ (258) 235, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2357) 1542, mkQ (2571) 1772, mkQ (1856) 1387] }
]

private theorem ok2A_1_5 : checkBoxes siv2A (mkQ (23923) 2500000) (mkQ (7) 640) boxes2A_1_5 = true := rfl

private theorem cov2A_1_5 : ∀ x ∈ Set.Icc ((mkQ (23923) 2500000 : ℚ) : ℝ) ((mkQ (7) 640 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_1_5]) (siv2A_eq ▸ ok2A_1_5)

theorem cert2A_chunk1_covers : ∀ x ∈ Set.Icc ((mkQ (1) 10000000 : ℚ) : ℝ) ((mkQ (7) 640 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2A_1_1) cov2A_1_2) cov2A_1_3) cov2A_1_4) cov2A_1_5

end VPlusTetra
