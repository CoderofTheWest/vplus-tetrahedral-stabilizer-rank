/-
VPlusTetra.VPlusCert2B5
=======================
Certificate `standalone_pure1pool` — Region 2 chunk 5/5 (49 boxes: [23/50, 99/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2B_5_1 : List BoxCert := [
  { xL := mkQ (23) 50, xR := mkQ (47) 100, V1 := mkQ (2110) 1891, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (764) 745, mkQ (431) 457, mkQ (933) 934] },
  { xL := mkQ (47) 100, xR := mkQ (12) 25, V1 := mkQ (1335) 1196, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1463) 1437, mkQ (1629) 1723, mkQ (1151) 1152] },
  { xL := mkQ (12) 25, xR := mkQ (49) 100, V1 := mkQ (2135) 1912, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (652) 645, mkQ (91) 96, mkQ (1396) 1397] },
  { xL := mkQ (49) 100, xR := mkQ (1) 2, V1 := mkQ (1527) 1367, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1715) 1709, mkQ (1858) 1955, mkQ (1902) 1903] },
  { xL := mkQ (1) 2, xR := mkQ (51) 100, V1 := mkQ (352) 315, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1709) 1715, mkQ (1795) 1884, mkQ (1999) 2000] },
  { xL := mkQ (51) 100, xR := mkQ (13) 25, V1 := mkQ (1432) 1281, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (645) 652, mkQ (257) 269, mkQ (1999) 2000] },
  { xL := mkQ (13) 25, xR := mkQ (53) 100, V1 := mkQ (2231) 1995, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1437) 1463, mkQ (1319) 1377, mkQ (1999) 2000] },
  { xL := mkQ (53) 100, xR := mkQ (27) 50, V1 := mkQ (1046) 935, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (745) 764, mkQ (748) 779, mkQ (1999) 2000] },
  { xL := mkQ (27) 50, xR := mkQ (11) 20, V1 := mkQ (2029) 1813, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1852) 1913, mkQ (1107) 1150, mkQ (1) 1] },
  { xL := mkQ (11) 20, xR := mkQ (14) 25, V1 := mkQ (103) 92, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1087) 1131, mkQ (441) 457, mkQ (1) 1] }
]

private theorem ok2B_5_1 : checkBoxes siv2B (mkQ (23) 50) (mkQ (14) 25) boxes2B_5_1 = true := rfl

private theorem cov2B_5_1 : ∀ x ∈ Set.Icc ((mkQ (23) 50 : ℚ) : ℝ) ((mkQ (14) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_5_1]) (siv2B_eq ▸ ok2B_5_1)

private def boxes2B_5_2 : List BoxCert := [
  { xL := mkQ (14) 25, xR := mkQ (57) 100, V1 := mkQ (28) 25, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1247) 1307, mkQ (1749) 1808, mkQ (1) 1] },
  { xL := mkQ (57) 100, xR := mkQ (29) 50, V1 := mkQ (2019) 1802, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1331) 1405, mkQ (1777) 1833, mkQ (1) 1] },
  { xL := mkQ (29) 50, xR := mkQ (59) 100, V1 := mkQ (473) 422, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (520) 553, mkQ (1307) 1345, mkQ (1) 1] },
  { xL := mkQ (59) 100, xR := mkQ (3) 5, V1 := mkQ (453) 404, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (787) 843, mkQ (1374) 1411, mkQ (1) 1] },
  { xL := mkQ (3) 5, xR := mkQ (61) 100, V1 := mkQ (1668) 1487, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1175) 1268, mkQ (565) 579, mkQ (1) 1] },
  { xL := mkQ (61) 100, xR := mkQ (31) 50, V1 := mkQ (395) 352, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1217) 1323, mkQ (1051) 1075, mkQ (1) 1] },
  { xL := mkQ (31) 50, xR := mkQ (63) 100, V1 := mkQ (760) 677, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1807) 1979, mkQ (48) 49, mkQ (1) 1] },
  { xL := mkQ (63) 100, xR := mkQ (16) 25, V1 := mkQ (1935) 1723, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1549) 1709, mkQ (993) 1012, mkQ (1) 1] },
  { xL := mkQ (16) 25, xR := mkQ (13) 20, V1 := mkQ (1483) 1320, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (976) 1085, mkQ (1271) 1293, mkQ (1) 1] },
  { xL := mkQ (13) 20, xR := mkQ (33) 50, V1 := mkQ (263) 234, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1241) 1390, mkQ (1709) 1736, mkQ (1) 1] }
]

private theorem ok2B_5_2 : checkBoxes siv2B (mkQ (14) 25) (mkQ (33) 50) boxes2B_5_2 = true := rfl

private theorem cov2B_5_2 : ∀ x ∈ Set.Icc ((mkQ (14) 25 : ℚ) : ℝ) ((mkQ (33) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_5_2]) (siv2B_eq ▸ ok2B_5_2)

private def boxes2B_5_3 : List BoxCert := [
  { xL := mkQ (33) 50, xR := mkQ (67) 100, V1 := mkQ (226) 201, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (249) 281, mkQ (1626) 1649, mkQ (1) 1] },
  { xL := mkQ (67) 100, xR := mkQ (27) 40, V1 := mkQ (496) 441, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1571) 1783, mkQ (76) 77, mkQ (1) 1] },
  { xL := mkQ (27) 40, xR := mkQ (17) 25, V1 := mkQ (2242) 1993, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1191) 1357, mkQ (1682) 1703, mkQ (1) 1] },
  { xL := mkQ (17) 25, xR := mkQ (137) 200, V1 := mkQ (836) 743, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (160) 183, mkQ (256) 259, mkQ (1) 1] },
  { xL := mkQ (137) 200, xR := mkQ (69) 100, V1 := mkQ (1068) 949, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1721) 1976, mkQ (359) 363, mkQ (1) 1] },
  { xL := mkQ (69) 100, xR := mkQ (139) 200, V1 := mkQ (905) 804, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1363) 1571, mkQ (1521) 1537, mkQ (1) 1] },
  { xL := mkQ (139) 200, xR := mkQ (7) 10, V1 := mkQ (331) 294, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1343) 1554, mkQ (1504) 1519, mkQ (1) 1] },
  { xL := mkQ (7) 10, xR := mkQ (141) 200, V1 := mkQ (1045) 928, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1571) 1825, mkQ (1497) 1511, mkQ (1) 1] },
  { xL := mkQ (141) 200, xR := mkQ (71) 100, V1 := mkQ (1293) 1148, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (584) 681, mkQ (1944) 1961, mkQ (1) 1] },
  { xL := mkQ (71) 100, xR := mkQ (143) 200, V1 := mkQ (917) 814, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (949) 1111, mkQ (1094) 1103, mkQ (1) 1] }
]

private theorem ok2B_5_3 : checkBoxes siv2B (mkQ (33) 50) (mkQ (143) 200) boxes2B_5_3 = true := rfl

private theorem cov2B_5_3 : ∀ x ∈ Set.Icc ((mkQ (33) 50 : ℚ) : ℝ) ((mkQ (143) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_5_3]) (siv2B_eq ▸ ok2B_5_3)

private def boxes2B_5_4 : List BoxCert := [
  { xL := mkQ (143) 200, xR := mkQ (18) 25, V1 := mkQ (2231) 1980, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1431) 1682, mkQ (1951) 1966, mkQ (1) 1] },
  { xL := mkQ (18) 25, xR := mkQ (29) 40, V1 := mkQ (1482) 1315, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1177) 1389, mkQ (1905) 1919, mkQ (1) 1] },
  { xL := mkQ (29) 40, xR := mkQ (73) 100, V1 := mkQ (443) 393, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (655) 776, mkQ (1171) 1179, mkQ (1) 1] },
  { xL := mkQ (73) 100, xR := mkQ (37) 50, V1 := mkQ (1971) 1748, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (974) 1161, mkQ (1765) 1776, mkQ (1) 1] },
  { xL := mkQ (37) 50, xR := mkQ (3) 4, V1 := mkQ (696) 617, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1523) 1830, mkQ (733) 737, mkQ (1) 1] },
  { xL := mkQ (3) 4, xR := mkQ (19) 25, V1 := mkQ (1730) 1533, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (402) 487, mkQ (216) 217, mkQ (1) 1] },
  { xL := mkQ (19) 25, xR := mkQ (77) 100, V1 := mkQ (639) 566, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (898) 1097, mkQ (1232) 1237, mkQ (1) 1] },
  { xL := mkQ (77) 100, xR := mkQ (39) 50, V1 := mkQ (1143) 1012, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1548) 1907, mkQ (880) 883, mkQ (1) 1] },
  { xL := mkQ (39) 50, xR := mkQ (79) 100, V1 := mkQ (287) 254, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (949) 1179, mkQ (687) 689, mkQ (1) 1] },
  { xL := mkQ (79) 100, xR := mkQ (4) 5, V1 := mkQ (1257) 1112, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1427) 1788, mkQ (811) 813, mkQ (1) 1] }
]

private theorem ok2B_5_4 : checkBoxes siv2B (mkQ (143) 200) (mkQ (4) 5) boxes2B_5_4 = true := rfl

private theorem cov2B_5_4 : ∀ x ∈ Set.Icc ((mkQ (143) 200 : ℚ) : ℝ) ((mkQ (4) 5 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_5_4]) (siv2B_eq ▸ ok2B_5_4)

private def boxes2B_5_5 : List BoxCert := [
  { xL := mkQ (4) 5, xR := mkQ (81) 100, V1 := mkQ (2238) 1979, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1095) 1384, mkQ (491) 492, mkQ (1) 1] },
  { xL := mkQ (81) 100, xR := mkQ (83) 100, V1 := mkQ (1952) 1725, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1061) 1359, mkQ (649) 650, mkQ (1) 1] },
  { xL := mkQ (83) 100, xR := mkQ (17) 20, V1 := mkQ (1273) 1124, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1373) 1791, mkQ (1097) 1098, mkQ (1) 1] },
  { xL := mkQ (17) 20, xR := mkQ (87) 100, V1 := mkQ (2207) 1947, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1093) 1453, mkQ (1598) 1599, mkQ (1) 1] },
  { xL := mkQ (87) 100, xR := mkQ (89) 100, V1 := mkQ (953) 840, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1032) 1399, mkQ (1999) 2000, mkQ (1) 1] },
  { xL := mkQ (89) 100, xR := mkQ (91) 100, V1 := mkQ (1525) 1343, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (709) 981, mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (91) 100, xR := mkQ (93) 100, V1 := mkQ (1973) 1736, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (389) 550, mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (93) 100, xR := mkQ (97) 100, V1 := mkQ (1451) 1275, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (507) 742, mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (97) 100, xR := mkQ (99) 100, V1 := mkQ (1886) 1655, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (835) 1269, mkQ (1) 1, mkQ (1) 1] }
]

private theorem ok2B_5_5 : checkBoxes siv2B (mkQ (4) 5) (mkQ (99) 100) boxes2B_5_5 = true := rfl

private theorem cov2B_5_5 : ∀ x ∈ Set.Icc ((mkQ (4) 5 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_5_5]) (siv2B_eq ▸ ok2B_5_5)

theorem cert2B_chunk5_covers : ∀ x ∈ Set.Icc ((mkQ (23) 50 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2B_5_1) cov2B_5_2) cov2B_5_3) cov2B_5_4) cov2B_5_5

end VPlusTetra
