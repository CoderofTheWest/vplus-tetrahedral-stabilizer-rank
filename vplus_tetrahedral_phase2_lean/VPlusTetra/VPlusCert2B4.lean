/-
VPlusTetra.VPlusCert2B4
=======================
Certificate `standalone_pure1pool` — Region 2 chunk 4/5 (49 boxes: [43/200, 23/50]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2B_4_1 : List BoxCert := [
  { xL := mkQ (43) 200, xR := mkQ (11) 50, V1 := mkQ (2050) 1853, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (119) 96, mkQ (789) 823, mkQ (1189) 1241] },
  { xL := mkQ (11) 50, xR := mkQ (9) 40, V1 := mkQ (426) 385, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (927) 751, mkQ (1834) 1919, mkQ (1723) 1795] },
  { xL := mkQ (9) 40, xR := mkQ (23) 100, V1 := mkQ (1857) 1678, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1754) 1427, mkQ (1558) 1635, mkQ (1909) 1985] },
  { xL := mkQ (23) 100, xR := mkQ (47) 200, V1 := mkQ (1792) 1619, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (787) 643, mkQ (497) 523, mkQ (132) 137] },
  { xL := mkQ (47) 200, xR := mkQ (6) 25, V1 := mkQ (1872) 1691, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2198) 1803, mkQ (999) 1054, mkQ (749) 776] },
  { xL := mkQ (6) 25, xR := mkQ (49) 200, V1 := mkQ (2055) 1856, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (278) 229, mkQ (1629) 1723, mkQ (1051) 1087] },
  { xL := mkQ (49) 200, xR := mkQ (1) 4, V1 := mkQ (1825) 1648, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1881) 1556, mkQ (1816) 1925, mkQ (1450) 1497] },
  { xL := mkQ (1) 4, xR := mkQ (51) 200, V1 := mkQ (803) 725, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2143) 1780, mkQ (690) 733, mkQ (1727) 1780] },
  { xL := mkQ (51) 200, xR := mkQ (13) 50, V1 := mkQ (442) 399, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1915) 1597, mkQ (543) 578, mkQ (932) 959] },
  { xL := mkQ (13) 50, xR := mkQ (53) 200, V1 := mkQ (195) 176, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (295) 247, mkQ (1369) 1460, mkQ (1572) 1615] }
]

private theorem ok2B_4_1 : checkBoxes siv2B (mkQ (43) 200) (mkQ (53) 200) boxes2B_4_1 = true := rfl

private theorem cov2B_4_1 : ∀ x ∈ Set.Icc ((mkQ (43) 200 : ℚ) : ℝ) ((mkQ (53) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_4_1]) (siv2B_eq ▸ ok2B_4_1)

private def boxes2B_4_2 : List BoxCert := [
  { xL := mkQ (53) 200, xR := mkQ (27) 100, V1 := mkQ (994) 897, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1701) 1430, mkQ (161) 172, mkQ (895) 918] },
  { xL := mkQ (27) 100, xR := mkQ (11) 40, V1 := mkQ (1811) 1634, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2033) 1716, mkQ (457) 489, mkQ (1773) 1816] },
  { xL := mkQ (11) 40, xR := mkQ (7) 25, V1 := mkQ (1420) 1281, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1389) 1177, mkQ (1603) 1718, mkQ (44) 45] },
  { xL := mkQ (7) 25, xR := mkQ (57) 200, V1 := mkQ (51) 46, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1682) 1431, mkQ (315) 338, mkQ (1826) 1865] },
  { xL := mkQ (57) 200, xR := mkQ (29) 100, V1 := mkQ (2210) 1993, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2174) 1857, mkQ (1357) 1458, mkQ (797) 813] },
  { xL := mkQ (29) 100, xR := mkQ (59) 200, V1 := mkQ (1749) 1577, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (681) 584, mkQ (1576) 1695, mkQ (1815) 1849] },
  { xL := mkQ (59) 200, xR := mkQ (3) 10, V1 := mkQ (1594) 1437, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2019) 1738, mkQ (1411) 1519, mkQ (1245) 1267] },
  { xL := mkQ (3) 10, xR := mkQ (61) 200, V1 := mkQ (1774) 1599, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1554) 1343, mkQ (1263) 1361, mkQ (851) 865] },
  { xL := mkQ (61) 200, xR := mkQ (31) 100, V1 := mkQ (1083) 976, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1571) 1363, mkQ (1849) 1994, mkQ (1951) 1981] },
  { xL := mkQ (31) 100, xR := mkQ (63) 200, V1 := mkQ (1051) 947, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2286) 1991, mkQ (1708) 1843, mkQ (628) 637] }
]

private theorem ok2B_4_2 : checkBoxes siv2B (mkQ (53) 200) (mkQ (63) 200) boxes2B_4_2 = true := rfl

private theorem cov2B_4_2 : ∀ x ∈ Set.Icc ((mkQ (53) 200 : ℚ) : ℝ) ((mkQ (63) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_4_2]) (siv2B_eq ▸ ok2B_4_2)

private def boxes2B_4_3 : List BoxCert := [
  { xL := mkQ (63) 200, xR := mkQ (8) 25, V1 := mkQ (1120) 1009, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (183) 160, mkQ (691) 746, mkQ (1867) 1892] },
  { xL := mkQ (8) 25, xR := mkQ (13) 40, V1 := mkQ (947) 853, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1357) 1191, mkQ (962) 1039, mkQ (563) 570] },
  { xL := mkQ (13) 40, xR := mkQ (33) 100, V1 := mkQ (171) 154, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2111) 1860, mkQ (1107) 1196, mkQ (1822) 1843] },
  { xL := mkQ (33) 100, xR := mkQ (67) 200, V1 := mkQ (1627) 1465, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1532) 1355, mkQ (335) 362, mkQ (93) 94] },
  { xL := mkQ (67) 200, xR := mkQ (17) 50, V1 := mkQ (1454) 1309, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2211) 1963, mkQ (793) 857, mkQ (1504) 1519] },
  { xL := mkQ (17) 50, xR := mkQ (69) 200, V1 := mkQ (1672) 1505, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1442) 1285, mkQ (569) 615, mkQ (1497) 1511] },
  { xL := mkQ (69) 200, xR := mkQ (7) 20, V1 := mkQ (2219) 1997, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (417) 373, mkQ (793) 857, mkQ (1967) 1984] },
  { xL := mkQ (7) 20, xR := mkQ (71) 200, V1 := mkQ (2086) 1877, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1469) 1319, mkQ (335) 362, mkQ (1876) 1891] },
  { xL := mkQ (71) 200, xR := mkQ (9) 25, V1 := mkQ (1724) 1551, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1510) 1361, mkQ (1107) 1196, mkQ (1905) 1919] },
  { xL := mkQ (9) 25, xR := mkQ (73) 200, V1 := mkQ (2179) 1960, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (923) 835, mkQ (962) 1039, mkQ (1171) 1179] }
]

private theorem ok2B_4_3 : checkBoxes siv2B (mkQ (63) 200) (mkQ (73) 200) boxes2B_4_3 = true := rfl

private theorem cov2B_4_3 : ∀ x ∈ Set.Icc ((mkQ (63) 200 : ℚ) : ℝ) ((mkQ (73) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_4_3]) (siv2B_eq ▸ ok2B_4_3)

private def boxes2B_4_4 : List BoxCert := [
  { xL := mkQ (73) 200, xR := mkQ (37) 100, V1 := mkQ (2116) 1903, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (620) 563, mkQ (1079) 1165, mkQ (1253) 1261] },
  { xL := mkQ (37) 100, xR := mkQ (3) 8, V1 := mkQ (1587) 1427, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2134) 1945, mkQ (1175) 1268, mkQ (1913) 1924] },
  { xL := mkQ (3) 8, xR := mkQ (19) 50, V1 := mkQ (307) 276, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (599) 548, mkQ (1769) 1908, mkQ (733) 737] },
  { xL := mkQ (19) 50, xR := mkQ (77) 200, V1 := mkQ (2027) 1822, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1748) 1605, mkQ (1629) 1756, mkQ (1404) 1411] },
  { xL := mkQ (77) 200, xR := mkQ (39) 100, V1 := mkQ (464) 417, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (268) 247, mkQ (803) 865, mkQ (1939) 1948] },
  { xL := mkQ (39) 100, xR := mkQ (79) 200, V1 := mkQ (69) 62, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1307) 1209, mkQ (209) 225, mkQ (1662) 1669] },
  { xL := mkQ (79) 200, xR := mkQ (2) 5, V1 := mkQ (807) 725, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1397) 1297, mkQ (964) 1037, mkQ (1810) 1817] },
  { xL := mkQ (2) 5, xR := mkQ (81) 200, V1 := mkQ (226) 203, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2081) 1939, mkQ (922) 991, mkQ (1709) 1715] },
  { xL := mkQ (81) 200, xR := mkQ (41) 100, V1 := mkQ (1658) 1489, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2041) 1909, mkQ (799) 858, mkQ (629) 631] },
  { xL := mkQ (41) 100, xR := mkQ (83) 200, V1 := mkQ (1244) 1117, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2039) 1914, mkQ (1015) 1089, mkQ (687) 689] }
]

private theorem ok2B_4_4 : checkBoxes siv2B (mkQ (73) 200) (mkQ (83) 200) boxes2B_4_4 = true := rfl

private theorem cov2B_4_4 : ∀ x ∈ Set.Icc ((mkQ (73) 200 : ℚ) : ℝ) ((mkQ (83) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_4_4]) (siv2B_eq ▸ ok2B_4_4)

private def boxes2B_4_5 : List BoxCert := [
  { xL := mkQ (83) 200, xR := mkQ (21) 50, V1 := mkQ (2044) 1835, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1883) 1774, mkQ (751) 805, mkQ (1535) 1539] },
  { xL := mkQ (21) 50, xR := mkQ (17) 40, V1 := mkQ (2197) 1972, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (496) 469, mkQ (1370) 1467, mkQ (1223) 1226] },
  { xL := mkQ (17) 40, xR := mkQ (43) 100, V1 := mkQ (2213) 1986, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1314) 1247, mkQ (459) 491, mkQ (1729) 1733] },
  { xL := mkQ (43) 100, xR := mkQ (87) 200, V1 := mkQ (1207) 1083, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (904) 861, mkQ (1459) 1559, mkQ (491) 492] },
  { xL := mkQ (87) 200, xR := mkQ (11) 25, V1 := mkQ (1934) 1735, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (68) 65, mkQ (743) 793, mkQ (1091) 1093] },
  { xL := mkQ (11) 25, xR := mkQ (89) 200, V1 := mkQ (883) 792, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (887) 851, mkQ (953) 1016, mkQ (595) 596] },
  { xL := mkQ (89) 200, xR := mkQ (9) 20, V1 := mkQ (1211) 1086, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1401) 1349, mkQ (1481) 1577, mkQ (671) 672] },
  { xL := mkQ (9) 20, xR := mkQ (91) 200, V1 := mkQ (2099) 1882, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2019) 1951, mkQ (110) 117, mkQ (1495) 1497] },
  { xL := mkQ (91) 200, xR := mkQ (23) 50, V1 := mkQ (705) 632, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1787) 1733, mkQ (1475) 1567, mkQ (809) 810] }
]

private theorem ok2B_4_5 : checkBoxes siv2B (mkQ (83) 200) (mkQ (23) 50) boxes2B_4_5 = true := rfl

private theorem cov2B_4_5 : ∀ x ∈ Set.Icc ((mkQ (83) 200 : ℚ) : ℝ) ((mkQ (23) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_4_5]) (siv2B_eq ▸ ok2B_4_5)

theorem cert2B_chunk4_covers : ∀ x ∈ Set.Icc ((mkQ (43) 200 : ℚ) : ℝ) ((mkQ (23) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2B_4_1) cov2B_4_2) cov2B_4_3) cov2B_4_4) cov2B_4_5

end VPlusTetra
