/-
VPlusTetra.VPlusCert2A5
=======================
Certificate `combined_pure1pool` — Region 2 chunk 5/6 (44 boxes: [31/100, 14/25]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2A_5_1 : List BoxCert := [
  { xL := mkQ (31) 100, xR := mkQ (63) 200, V1 := mkQ (1281) 1156, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2245) 1959, mkQ (1629) 1756, mkQ (1626) 1649] },
  { xL := mkQ (63) 200, xR := mkQ (8) 25, V1 := mkQ (1013) 914, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (588) 515, mkQ (931) 1004, mkQ (76) 77] },
  { xL := mkQ (8) 25, xR := mkQ (13) 40, V1 := mkQ (613) 553, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (703) 618, mkQ (1787) 1928, mkQ (1873) 1896] },
  { xL := mkQ (13) 40, xR := mkQ (33) 100, V1 := mkQ (1979) 1785, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2265) 1999, mkQ (1175) 1268, mkQ (1319) 1334] },
  { xL := mkQ (33) 100, xR := mkQ (67) 200, V1 := mkQ (1538) 1387, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1199) 1062, mkQ (516) 557, mkQ (659) 666] },
  { xL := mkQ (67) 200, xR := mkQ (17) 50, V1 := mkQ (539) 486, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (352) 313, mkQ (691) 746, mkQ (1317) 1330] },
  { xL := mkQ (17) 50, xR := mkQ (69) 200, V1 := mkQ (1909) 1721, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1489) 1329, mkQ (1079) 1165, mkQ (761) 768] },
  { xL := mkQ (69) 200, xR := mkQ (7) 20, V1 := mkQ (1389) 1252, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (595) 533, mkQ (691) 746, mkQ (1057) 1066] },
  { xL := mkQ (7) 20, xR := mkQ (71) 200, V1 := mkQ (2055) 1852, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2152) 1935, mkQ (516) 557, mkQ (380) 383] },
  { xL := mkQ (71) 200, xR := mkQ (9) 25, V1 := mkQ (1597) 1439, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1261) 1138, mkQ (1175) 1268, mkQ (138) 139] }
]

private theorem ok2A_5_1 : checkBoxes siv2A (mkQ (31) 100) (mkQ (9) 25) boxes2A_5_1 = true := rfl

private theorem cov2A_5_1 : ∀ x ∈ Set.Icc ((mkQ (31) 100 : ℚ) : ℝ) ((mkQ (9) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_5_1]) (siv2A_eq ▸ ok2A_5_1)

private def boxes2A_5_2 : List BoxCert := [
  { xL := mkQ (9) 25, xR := mkQ (73) 200, V1 := mkQ (1645) 1482, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (138) 125, mkQ (1787) 1928, mkQ (743) 748] },
  { xL := mkQ (73) 200, xR := mkQ (37) 100, V1 := mkQ (2106) 1897, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1442) 1311, mkQ (931) 1004, mkQ (809) 814] },
  { xL := mkQ (37) 100, xR := mkQ (3) 8, V1 := mkQ (1318) 1187, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (183) 167, mkQ (1307) 1409, mkQ (1379) 1387] },
  { xL := mkQ (3) 8, xR := mkQ (19) 50, V1 := mkQ (2200) 1981, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1367) 1252, mkQ (853) 919, mkQ (1523) 1531] },
  { xL := mkQ (19) 50, xR := mkQ (77) 200, V1 := mkQ (1665) 1499, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1917) 1762, mkQ (13) 14, mkQ (1464) 1471] },
  { xL := mkQ (77) 200, xR := mkQ (39) 100, V1 := mkQ (2053) 1848, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2077) 1916, mkQ (1641) 1766, mkQ (1803) 1811] },
  { xL := mkQ (39) 100, xR := mkQ (79) 200, V1 := mkQ (10) 9, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2105) 1949, mkQ (146) 157, mkQ (1662) 1669] },
  { xL := mkQ (79) 200, xR := mkQ (2) 5, V1 := mkQ (1847) 1662, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1598) 1485, mkQ (429) 461, mkQ (1810) 1817] },
  { xL := mkQ (2) 5, xR := mkQ (81) 200, V1 := mkQ (947) 852, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1709) 1594, mkQ (1315) 1412, mkQ (1709) 1715] },
  { xL := mkQ (81) 200, xR := mkQ (41) 100, V1 := mkQ (1483) 1334, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (172) 161, mkQ (810) 869, mkQ (629) 631] }
]

private theorem ok2A_5_2 : checkBoxes siv2A (mkQ (9) 25) (mkQ (41) 100) boxes2A_5_2 = true := rfl

private theorem cov2A_5_2 : ∀ x ∈ Set.Icc ((mkQ (9) 25 : ℚ) : ℝ) ((mkQ (41) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_5_2]) (siv2A_eq ▸ ok2A_5_2)

private def boxes2A_5_3 : List BoxCert := [
  { xL := mkQ (41) 100, xR := mkQ (83) 200, V1 := mkQ (159) 143, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (578) 543, mkQ (751) 805, mkQ (687) 689] },
  { xL := mkQ (83) 200, xR := mkQ (21) 50, V1 := mkQ (1915) 1722, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (823) 776, mkQ (1370) 1467, mkQ (1535) 1539] },
  { xL := mkQ (21) 50, xR := mkQ (17) 40, V1 := mkQ (426) 383, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2024) 1915, mkQ (459) 491, mkQ (811) 813] },
  { xL := mkQ (17) 40, xR := mkQ (43) 100, V1 := mkQ (2008) 1805, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1589) 1509, mkQ (991) 1059, mkQ (1729) 1733] },
  { xL := mkQ (43) 100, xR := mkQ (87) 200, V1 := mkQ (958) 861, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1769) 1686, mkQ (237) 253, mkQ (491) 492] },
  { xL := mkQ (87) 200, xR := mkQ (11) 25, V1 := mkQ (2199) 1976, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1947) 1862, mkQ (1493) 1592, mkQ (1592) 1595] },
  { xL := mkQ (11) 25, xR := mkQ (89) 200, V1 := mkQ (1723) 1548, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1795) 1723, mkQ (1227) 1307, mkQ (1181) 1183] },
  { xL := mkQ (89) 200, xR := mkQ (9) 20, V1 := mkQ (1681) 1510, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (683) 658, mkQ (578) 615, mkQ (671) 672] },
  { xL := mkQ (9) 20, xR := mkQ (91) 200, V1 := mkQ (2071) 1860, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (992) 959, mkQ (559) 594, mkQ (1495) 1497] },
  { xL := mkQ (91) 200, xR := mkQ (23) 50, V1 := mkQ (49) 44, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1780) 1727, mkQ (1774) 1883, mkQ (809) 810] }
]

private theorem ok2A_5_3 : checkBoxes siv2A (mkQ (41) 100) (mkQ (23) 50) boxes2A_5_3 = true := rfl

private theorem cov2A_5_3 : ∀ x ∈ Set.Icc ((mkQ (41) 100 : ℚ) : ℝ) ((mkQ (23) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_5_3]) (siv2A_eq ▸ ok2A_5_3)

private def boxes2A_5_4 : List BoxCert := [
  { xL := mkQ (23) 50, xR := mkQ (93) 200, V1 := mkQ (1409) 1265, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (757) 737, mkQ (1478) 1567, mkQ (852) 853] },
  { xL := mkQ (93) 200, xR := mkQ (47) 100, V1 := mkQ (2120) 1903, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1577) 1541, mkQ (1888) 1999, mkQ (933) 934] },
  { xL := mkQ (47) 100, xR := mkQ (19) 40, V1 := mkQ (556) 499, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1914) 1877, mkQ (469) 496, mkQ (1151) 1152] },
  { xL := mkQ (19) 40, xR := mkQ (12) 25, V1 := mkQ (224) 201, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2015) 1983, mkQ (1871) 1976, mkQ (1088) 1089] },
  { xL := mkQ (12) 25, xR := mkQ (97) 200, V1 := mkQ (2149) 1928, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (570) 563, mkQ (1423) 1501, mkQ (1396) 1397] },
  { xL := mkQ (97) 200, xR := mkQ (49) 100, V1 := mkQ (767) 688, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (907) 899, mkQ (430) 453, mkQ (1372) 1373] },
  { xL := mkQ (49) 100, xR := mkQ (99) 200, V1 := mkQ (1551) 1391, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1531) 1523, mkQ (1858) 1955, mkQ (1902) 1903] },
  { xL := mkQ (99) 200, xR := mkQ (1) 2, V1 := mkQ (2139) 1918, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (596) 595, mkQ (1573) 1653, mkQ (1902) 1903] },
  { xL := mkQ (1) 2, xR := mkQ (51) 100, V1 := mkQ (1207) 1082, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1709) 1715, mkQ (349) 366, mkQ (1999) 2000] },
  { xL := mkQ (51) 100, xR := mkQ (13) 25, V1 := mkQ (1338) 1199, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (93) 94, mkQ (65) 68, mkQ (1999) 2000] }
]

private theorem ok2A_5_4 : checkBoxes siv2A (mkQ (23) 50) (mkQ (13) 25) boxes2A_5_4 = true := rfl

private theorem cov2A_5_4 : ∀ x ∈ Set.Icc ((mkQ (23) 50 : ℚ) : ℝ) ((mkQ (13) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_5_4]) (siv2A_eq ▸ ok2A_5_4)

private def boxes2A_5_5 : List BoxCert := [
  { xL := mkQ (13) 25, xR := mkQ (53) 100, V1 := mkQ (1852) 1659, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (111) 113, mkQ (1036) 1081, mkQ (1999) 2000] },
  { xL := mkQ (53) 100, xR := mkQ (27) 50, V1 := mkQ (1234) 1105, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1154) 1183, mkQ (220) 229, mkQ (1999) 2000] },
  { xL := mkQ (27) 50, xR := mkQ (11) 20, V1 := mkQ (1459) 1306, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1289) 1331, mkQ (1775) 1843, mkQ (1) 1] },
  { xL := mkQ (11) 20, xR := mkQ (14) 25, V1 := mkQ (1559) 1395, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1427) 1484, mkQ (781) 809, mkQ (1) 1] }
]

private theorem ok2A_5_5 : checkBoxes siv2A (mkQ (13) 25) (mkQ (14) 25) boxes2A_5_5 = true := rfl

private theorem cov2A_5_5 : ∀ x ∈ Set.Icc ((mkQ (13) 25 : ℚ) : ℝ) ((mkQ (14) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_5_5]) (siv2A_eq ▸ ok2A_5_5)

theorem cert2A_chunk5_covers : ∀ x ∈ Set.Icc ((mkQ (31) 100 : ℚ) : ℝ) ((mkQ (14) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2A_5_1) cov2A_5_2) cov2A_5_3) cov2A_5_4) cov2A_5_5

end VPlusTetra
