/-
VPlusTetra.VPlusCert1B5
=======================
Certificate `standalone_rs_primary` — Region 2 chunk 5/6 (46 boxes: [81/400, 19/50]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1B_5_1 : List BoxCert := [
  { xL := mkQ (81) 400, xR := mkQ (41) 200, V1 := mkQ (818) 749, V2 := mkQ (2137) 1717, W2 := mkQ (1759) 1388, lam0 := mkQ (-79) 715, V_unis := [mkQ (1858) 1955, mkQ (1553) 1611] },
  { xL := mkQ (41) 200, xR := mkQ (83) 400, V1 := mkQ (1765) 1616, V2 := mkQ (1668) 1343, W2 := mkQ (1769) 1399, lam0 := mkQ (-110) 1009, V_unis := [mkQ (1474) 1553, mkQ (441) 457] },
  { xL := mkQ (83) 400, xR := mkQ (21) 100, V1 := mkQ (2024) 1853, V2 := mkQ (2470) 1993, W2 := mkQ (1543) 1223, lam0 := mkQ (-37) 344, V_unis := [mkQ (91) 96, mkQ (1809) 1873] },
  { xL := mkQ (21) 100, xR := mkQ (17) 80, V1 := mkQ (615) 563, V2 := mkQ (2079) 1681, W2 := mkQ (355) 282, lam0 := mkQ (-187) 1762, V_unis := [mkQ (727) 768, mkQ (959) 992] },
  { xL := mkQ (17) 80, xR := mkQ (43) 200, V1 := mkQ (1749) 1601, V2 := mkQ (1149) 931, W2 := mkQ (1795) 1429, lam0 := mkQ (-96) 917, V_unis := [mkQ (469) 496, mkQ (1141) 1179] },
  { xL := mkQ (43) 200, xR := mkQ (87) 400, V1 := mkQ (862) 789, V2 := mkQ (117) 95, W2 := mkQ (1603) 1279, lam0 := mkQ (-197) 1907, V_unis := [mkQ (1888) 1999, mkQ (1888) 1949] },
  { xL := mkQ (87) 400, xR := mkQ (11) 50, V1 := mkQ (2053) 1879, V2 := mkQ (1776) 1445, W2 := mkQ (2071) 1656, lam0 := mkQ (-196) 1923, V_unis := [mkQ (701) 743, mkQ (575) 593] },
  { xL := mkQ (11) 50, xR := mkQ (89) 400, V1 := mkQ (224) 205, V2 := mkQ (1213) 989, W2 := mkQ (2069) 1658, lam0 := mkQ (-56) 557, V_unis := [mkQ (1701) 1805, mkQ (1806) 1861] }
]

private theorem ok1B_5_1 : checkBoxes siv1B (mkQ (81) 400) (mkQ (89) 400) boxes1B_5_1 = true := rfl

private theorem cov1B_5_1 : ∀ x ∈ Set.Icc ((mkQ (81) 400 : ℚ) : ℝ) ((mkQ (89) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_5_1]) (siv1B_eq ▸ ok1B_5_1)

private def boxes1B_5_2 : List BoxCert := [
  { xL := mkQ (89) 400, xR := mkQ (9) 40, V1 := mkQ (1661) 1520, V2 := mkQ (2011) 1643, W2 := mkQ (2367) 1901, lam0 := mkQ (-88) 887, V_unis := [mkQ (547) 581, mkQ (339) 349] },
  { xL := mkQ (9) 40, xR := mkQ (91) 400, V1 := mkQ (565) 517, V2 := mkQ (182) 149, W2 := mkQ (41) 33, lam0 := mkQ (-171) 1747, V_unis := [mkQ (1568) 1667, mkQ (631) 649] },
  { xL := mkQ (91) 400, xR := mkQ (23) 100, V1 := mkQ (1282) 1173, V2 := mkQ (2377) 1950, W2 := mkQ (605) 488, lam0 := mkQ (-185) 1916, V_unis := [mkQ (1822) 1939, mkQ (1921) 1974] },
  { xL := mkQ (23) 100, xR := mkQ (93) 400, V1 := mkQ (1375) 1258, V2 := mkQ (2332) 1917, W2 := mkQ (2463) 1991, lam0 := mkQ (-189) 1984, V_unis := [mkQ (1227) 1307, mkQ (1603) 1646] },
  { xL := mkQ (93) 400, xR := mkQ (47) 200, V1 := mkQ (411) 376, V2 := mkQ (346) 285, W2 := mkQ (1206) 977, lam0 := mkQ (-64) 681, V_unis := [mkQ (1016) 1083, mkQ (1083) 1111] },
  { xL := mkQ (47) 200, xR := mkQ (19) 80, V1 := mkQ (176) 161, V2 := mkQ (63) 52, W2 := mkQ (1993) 1618, lam0 := mkQ (-176) 1899, V_unis := [mkQ (1333) 1422, mkQ (875) 897] },
  { xL := mkQ (19) 80, xR := mkQ (6) 25, V1 := mkQ (340) 311, V2 := mkQ (584) 483, W2 := mkQ (1663) 1353, lam0 := mkQ (-175) 1914, V_unis := [mkQ (458) 489, mkQ (1773) 1816] },
  { xL := mkQ (6) 25, xR := mkQ (97) 400, V1 := mkQ (2179) 1993, V2 := mkQ (397) 329, W2 := mkQ (2253) 1837, lam0 := mkQ (-152) 1685, V_unis := [mkQ (1459) 1559, mkQ (1873) 1917] }
]

private theorem ok1B_5_2 : checkBoxes siv1B (mkQ (89) 400) (mkQ (97) 400) boxes1B_5_2 = true := rfl

private theorem cov1B_5_2 : ∀ x ∈ Set.Icc ((mkQ (89) 400 : ℚ) : ℝ) ((mkQ (97) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_5_2]) (siv1B_eq ▸ ok1B_5_2)

private def boxes1B_5_3 : List BoxCert := [
  { xL := mkQ (97) 400, xR := mkQ (49) 200, V1 := mkQ (1908) 1745, V2 := mkQ (1639) 1361, W2 := mkQ (1252) 1023, lam0 := mkQ (-171) 1922, V_unis := [mkQ (1026) 1097, mkQ (44) 45] },
  { xL := mkQ (49) 200, xR := mkQ (99) 400, V1 := mkQ (924) 845, V2 := mkQ (780) 649, W2 := mkQ (2263) 1853, lam0 := mkQ (-63) 718, V_unis := [mkQ (1273) 1362, mkQ (1508) 1541] },
  { xL := mkQ (99) 400, xR := mkQ (1) 4, V1 := mkQ (1157) 1058, V2 := mkQ (2213) 1845, W2 := mkQ (1934) 1587, lam0 := mkQ (-139) 1606, V_unis := [mkQ (1688) 1807, mkQ (1948) 1989] },
  { xL := mkQ (1) 4, xR := mkQ (101) 400, V1 := mkQ (2137) 1954, V2 := mkQ (2278) 1903, W2 := mkQ (2251) 1851, lam0 := mkQ (-163) 1910, V_unis := [mkQ (563) 603, mkQ (49) 50] },
  { xL := mkQ (101) 400, xR := mkQ (51) 200, V1 := mkQ (2182) 1995, V2 := mkQ (1583) 1325, W2 := mkQ (1745) 1438, lam0 := mkQ (-90) 1069, V_unis := [mkQ (1603) 1718, mkQ (1166) 1189] },
  { xL := mkQ (51) 200, xR := mkQ (103) 400, V1 := mkQ (2017) 1844, V2 := mkQ (967) 811, W2 := mkQ (2193) 1811, lam0 := mkQ (-112) 1349, V_unis := [mkQ (1482) 1589, mkQ (317) 323] },
  { xL := mkQ (103) 400, xR := mkQ (13) 50, V1 := mkQ (1829) 1672, V2 := mkQ (2305) 1937, W2 := mkQ (1641) 1358, lam0 := mkQ (-134) 1637, V_unis := [mkQ (55) 59, mkQ (274) 279] },
  { xL := mkQ (13) 50, xR := mkQ (21) 80, V1 := mkQ (1036) 947, V2 := mkQ (462) 389, W2 := mkQ (41) 34, lam0 := mkQ (-41) 508, V_unis := [mkQ (315) 338, mkQ (1699) 1729] }
]

private theorem ok1B_5_3 : checkBoxes siv1B (mkQ (97) 400) (mkQ (21) 80) boxes1B_5_3 = true := rfl

private theorem cov1B_5_3 : ∀ x ∈ Set.Icc ((mkQ (97) 400 : ℚ) : ℝ) ((mkQ (21) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_5_3]) (siv1B_eq ▸ ok1B_5_3)

private def boxes1B_5_4 : List BoxCert := [
  { xL := mkQ (21) 80, xR := mkQ (53) 200, V1 := mkQ (1419) 1297, V2 := mkQ (2040) 1721, W2 := mkQ (2083) 1731, lam0 := mkQ (-62) 779, V_unis := [mkQ (1644) 1765, mkQ (1464) 1489] },
  { xL := mkQ (53) 200, xR := mkQ (107) 400, V1 := mkQ (1383) 1264, V2 := mkQ (2049) 1732, W2 := mkQ (2087) 1738, lam0 := mkQ (-101) 1287, V_unis := [mkQ (799) 858, mkQ (851) 865] },
  { xL := mkQ (107) 400, xR := mkQ (27) 100, V1 := mkQ (929) 849, V2 := mkQ (1091) 924, W2 := mkQ (864) 721, lam0 := mkQ (-137) 1771, V_unis := [mkQ (741) 796, mkQ (1709) 1736] },
  { xL := mkQ (27) 100, xR := mkQ (11) 40, V1 := mkQ (1705) 1558, V2 := mkQ (571) 485, W2 := mkQ (1897) 1588, lam0 := mkQ (-39) 515, V_unis := [mkQ (429) 461, mkQ (732) 743] },
  { xL := mkQ (11) 40, xR := mkQ (7) 25, V1 := mkQ (2096) 1915, V2 := mkQ (2288) 1951, W2 := mkQ (2365) 1988, lam0 := mkQ (-79) 1074, V_unis := [mkQ (253) 272, mkQ (1955) 1982] },
  { xL := mkQ (7) 25, xR := mkQ (57) 200, V1 := mkQ (1503) 1373, V2 := mkQ (2326) 1991, W2 := mkQ (667) 563, lam0 := mkQ (-142) 1987, V_unis := [mkQ (146) 157, mkQ (1787) 1810] },
  { xL := mkQ (57) 200, xR := mkQ (29) 100, V1 := mkQ (1743) 1592, V2 := mkQ (746) 641, W2 := mkQ (997) 845, lam0 := mkQ (-118) 1701, V_unis := [mkQ (964) 1037, mkQ (1845) 1867] },
  { xL := mkQ (29) 100, xR := mkQ (59) 200, V1 := mkQ (703) 642, V2 := mkQ (2248) 1939, W2 := mkQ (1564) 1331, lam0 := mkQ (-117) 1738, V_unis := [mkQ (964) 1037, mkQ (645) 652] }
]

private theorem ok1B_5_4 : checkBoxes siv1B (mkQ (21) 80) (mkQ (59) 200) boxes1B_5_4 = true := rfl

private theorem cov1B_5_4 : ∀ x ∈ Set.Icc ((mkQ (21) 80 : ℚ) : ℝ) ((mkQ (59) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_5_4]) (siv1B_eq ▸ ok1B_5_4)

private def boxes1B_5_5 : List BoxCert := [
  { xL := mkQ (59) 200, xR := mkQ (3) 10, V1 := mkQ (1887) 1723, V2 := mkQ (1453) 1258, W2 := mkQ (1801) 1539, lam0 := mkQ (-95) 1454, V_unis := [mkQ (964) 1037, mkQ (99) 100] },
  { xL := mkQ (3) 10, xR := mkQ (61) 200, V1 := mkQ (1390) 1269, V2 := mkQ (2116) 1839, W2 := mkQ (2211) 1897, lam0 := mkQ (-62) 979, V_unis := [mkQ (1469) 1580, mkQ (1497) 1511] },
  { xL := mkQ (61) 200, xR := mkQ (31) 100, V1 := mkQ (929) 848, V2 := mkQ (2248) 1961, W2 := mkQ (859) 740, lam0 := mkQ (-7) 114, V_unis := [mkQ (319) 343, mkQ (1057) 1066] },
  { xL := mkQ (31) 100, xR := mkQ (63) 200, V1 := mkQ (813) 742, V2 := mkQ (426) 373, W2 := mkQ (1607) 1390, lam0 := mkQ (-31) 521, V_unis := [mkQ (467) 502, mkQ (380) 383] },
  { xL := mkQ (63) 200, xR := mkQ (8) 25, V1 := mkQ (1772) 1617, V2 := mkQ (2237) 1966, W2 := mkQ (2258) 1961, lam0 := mkQ (-79) 1371, V_unis := [mkQ (1358) 1459, mkQ (138) 139] },
  { xL := mkQ (8) 25, xR := mkQ (13) 40, V1 := mkQ (331) 302, V2 := mkQ (2087) 1841, W2 := mkQ (2171) 1893, lam0 := mkQ (-63) 1130, V_unis := [mkQ (799) 858, mkQ (743) 748] },
  { xL := mkQ (13) 40, xR := mkQ (33) 100, V1 := mkQ (2017) 1840, V2 := mkQ (541) 479, W2 := mkQ (1694) 1483, lam0 := mkQ (-95) 1762, V_unis := [mkQ (1831) 1965, mkQ (1659) 1669] },
  { xL := mkQ (33) 100, xR := mkQ (67) 200, V1 := mkQ (694) 633, V2 := mkQ (1949) 1732, W2 := mkQ (1553) 1365, lam0 := mkQ (-79) 1516, V_unis := [mkQ (593) 636, mkQ (1961) 1972] }
]

private theorem ok1B_5_5 : checkBoxes siv1B (mkQ (59) 200) (mkQ (67) 200) boxes1B_5_5 = true := rfl

private theorem cov1B_5_5 : ∀ x ∈ Set.Icc ((mkQ (59) 200 : ℚ) : ℝ) ((mkQ (67) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_5_5]) (siv1B_eq ▸ ok1B_5_5)

private def boxes1B_5_6 : List BoxCert := [
  { xL := mkQ (67) 200, xR := mkQ (17) 50, V1 := mkQ (1045) 953, V2 := mkQ (1647) 1469, W2 := mkQ (1633) 1441, lam0 := mkQ (-8) 159, V_unis := [mkQ (1660) 1779, mkQ (1769) 1778] },
  { xL := mkQ (17) 50, xR := mkQ (69) 200, V1 := mkQ (2166) 1975, V2 := mkQ (2213) 1981, W2 := mkQ (1692) 1499, lam0 := mkQ (-61) 1256, V_unis := [mkQ (691) 740, mkQ (216) 217] },
  { xL := mkQ (69) 200, xR := mkQ (7) 20, V1 := mkQ (668) 609, V2 := mkQ (128) 115, W2 := mkQ (2135) 1899, lam0 := mkQ (-91) 1943, V_unis := [mkQ (457) 489, mkQ (1167) 1172] },
  { xL := mkQ (7) 20, xR := mkQ (9) 25, V1 := mkQ (1457) 1328, V2 := mkQ (2027) 1831, W2 := mkQ (1947) 1742, lam0 := mkQ (-71) 1604, V_unis := [mkQ (1459) 1559, mkQ (273) 274] },
  { xL := mkQ (9) 25, xR := mkQ (37) 100, V1 := mkQ (2139) 1949, V2 := mkQ (477) 434, W2 := mkQ (906) 817, lam0 := mkQ (-67) 1638, V_unis := [mkQ (1493) 1592, mkQ (1975) 1981] },
  { xL := mkQ (37) 100, xR := mkQ (19) 50, V1 := mkQ (1672) 1523, V2 := mkQ (1208) 1107, W2 := mkQ (1327) 1206, lam0 := mkQ (-27) 718, V_unis := [mkQ (578) 615, mkQ (1223) 1226] }
]

private theorem ok1B_5_6 : checkBoxes siv1B (mkQ (67) 200) (mkQ (19) 50) boxes1B_5_6 = true := rfl

private theorem cov1B_5_6 : ∀ x ∈ Set.Icc ((mkQ (67) 200 : ℚ) : ℝ) ((mkQ (19) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_5_6]) (siv1B_eq ▸ ok1B_5_6)

theorem cert1B_chunk5_covers : ∀ x ∈ Set.Icc ((mkQ (81) 400 : ℚ) : ℝ) ((mkQ (19) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1B_5_1) cov1B_5_2) cov1B_5_3) cov1B_5_4) cov1B_5_5) cov1B_5_6

end VPlusTetra
