/-
VPlusTetra.VPlusCert1A8
=======================
Certificate `combined_rs_primary` — Region 2 chunk 8/8 (39 boxes: [67/100, 99/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_8_1 : List BoxCert := [
  { xL := mkQ (67) 100, xR := mkQ (17) 25, V1 := mkQ (548) 491, V2 := mkQ (293) 331, W2 := mkQ (309) 353, lam0 := mkQ (89) 1626, V_unis := [mkQ (1345) 1362, mkQ (1) 1] },
  { xL := mkQ (17) 25, xR := mkQ (69) 100, V1 := mkQ (2137) 1914, V2 := mkQ (1225) 1394, W2 := mkQ (647) 745, lam0 := mkQ (96) 1643, V_unis := [mkQ (1331) 1346, mkQ (1) 1] },
  { xL := mkQ (69) 100, xR := mkQ (7) 10, V1 := mkQ (2111) 1890, V2 := mkQ (608) 697, W2 := mkQ (1201) 1394, lam0 := mkQ (102) 1639, V_unis := [mkQ (99) 100, mkQ (1) 1] },
  { xL := mkQ (7) 10, xR := mkQ (141) 200, V1 := mkQ (2144) 1919, V2 := mkQ (1309) 1509, W2 := mkQ (495) 578, lam0 := mkQ (120) 1841, V_unis := [mkQ (328) 331, mkQ (1) 1] },
  { xL := mkQ (141) 200, xR := mkQ (71) 100, V1 := mkQ (352) 315, V2 := mkQ (1343) 1554, W2 := mkQ (1398) 1639, lam0 := mkQ (26) 387, V_unis := [mkQ (1944) 1961, mkQ (1) 1] },
  { xL := mkQ (71) 100, xR := mkQ (143) 200, V1 := mkQ (2232) 1997, V2 := mkQ (192) 223, W2 := mkQ (463) 545, lam0 := mkQ (9) 130, V_unis := [mkQ (1094) 1103, mkQ (1) 1] },
  { xL := mkQ (143) 200, xR := mkQ (18) 25, V1 := mkQ (2181) 1951, V2 := mkQ (814) 949, W2 := mkQ (907) 1072, lam0 := mkQ (71) 996, V_unis := [mkQ (1927) 1942, mkQ (1) 1] },
  { xL := mkQ (18) 25, xR := mkQ (29) 40, V1 := mkQ (1013) 906, V2 := mkQ (1433) 1677, W2 := mkQ (707) 839, lam0 := mkQ (114) 1553, V_unis := [mkQ (138) 139, mkQ (1) 1] }
]

private theorem ok1A_8_1 : checkBoxes siv1A (mkQ (67) 100) (mkQ (29) 40) boxes1A_8_1 = true := rfl

private theorem cov1A_8_1 : ∀ x ∈ Set.Icc ((mkQ (67) 100 : ℚ) : ℝ) ((mkQ (29) 40 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_8_1]) (siv1A_eq ▸ ok1A_8_1)

private def boxes1A_8_2 : List BoxCert := [
  { xL := mkQ (29) 40, xR := mkQ (73) 100, V1 := mkQ (1673) 1496, V2 := mkQ (372) 437, W2 := mkQ (929) 1107, lam0 := mkQ (146) 1933, V_unis := [mkQ (743) 748, mkQ (1) 1] },
  { xL := mkQ (73) 100, xR := mkQ (147) 200, V1 := mkQ (670) 599, V2 := mkQ (106) 125, W2 := mkQ (285) 341, lam0 := mkQ (97) 1248, V_unis := [mkQ (1253) 1261, mkQ (1) 1] },
  { xL := mkQ (147) 200, xR := mkQ (37) 50, V1 := mkQ (1856) 1659, V2 := mkQ (321) 380, W2 := mkQ (139) 167, lam0 := mkQ (132) 1651, V_unis := [mkQ (1847) 1858, mkQ (1) 1] },
  { xL := mkQ (37) 50, xR := mkQ (149) 200, V1 := mkQ (1552) 1387, V2 := mkQ (1672) 1987, W2 := mkQ (751) 906, lam0 := mkQ (163) 1982, V_unis := [mkQ (185) 186, mkQ (1) 1] },
  { xL := mkQ (149) 200, xR := mkQ (3) 4, V1 := mkQ (2235) 1997, V2 := mkQ (1663) 1984, W2 := mkQ (1367) 1656, lam0 := mkQ (23) 272, V_unis := [mkQ (1165) 1171, mkQ (1) 1] },
  { xL := mkQ (3) 4, xR := mkQ (151) 200, V1 := mkQ (2222) 1985, V2 := mkQ (1659) 1987, W2 := mkQ (97) 118, lam0 := mkQ (107) 1231, V_unis := [mkQ (1862) 1871, mkQ (1) 1] },
  { xL := mkQ (151) 200, xR := mkQ (19) 25, V1 := mkQ (1273) 1137, V2 := mkQ (163) 196, W2 := mkQ (1241) 1516, lam0 := mkQ (167) 1869, V_unis := [mkQ (1114) 1119, mkQ (1) 1] },
  { xL := mkQ (19) 25, xR := mkQ (153) 200, V1 := mkQ (1327) 1185, V2 := mkQ (584) 705, W2 := mkQ (1517) 1861, lam0 := mkQ (167) 1819, V_unis := [mkQ (1747) 1754, mkQ (1) 1] }
]

private theorem ok1A_8_2 : checkBoxes siv1A (mkQ (29) 40) (mkQ (153) 200) boxes1A_8_2 = true := rfl

private theorem cov1A_8_2 : ∀ x ∈ Set.Icc ((mkQ (29) 40 : ℚ) : ℝ) ((mkQ (153) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_8_2]) (siv1A_eq ▸ ok1A_8_2)

private def boxes1A_8_3 : List BoxCert := [
  { xL := mkQ (153) 200, xR := mkQ (77) 100, V1 := mkQ (905) 808, V2 := mkQ (1014) 1229, W2 := mkQ (1220) 1503, lam0 := mkQ (5) 53, V_unis := [mkQ (1810) 1817, mkQ (1) 1] },
  { xL := mkQ (77) 100, xR := mkQ (31) 40, V1 := mkQ (1835) 1638, V2 := mkQ (272) 331, W2 := mkQ (1311) 1622, lam0 := mkQ (177) 1826, V_unis := [mkQ (1709) 1715, mkQ (1) 1] },
  { xL := mkQ (31) 40, xR := mkQ (39) 50, V1 := mkQ (2204) 1967, V2 := mkQ (1483) 1812, W2 := mkQ (1480) 1839, lam0 := mkQ (185) 1858, V_unis := [mkQ (629) 631, mkQ (1) 1] },
  { xL := mkQ (39) 50, xR := mkQ (157) 200, V1 := mkQ (2089) 1864, V2 := mkQ (313) 384, W2 := mkQ (121) 151, lam0 := mkQ (130) 1271, V_unis := [mkQ (687) 689, mkQ (1) 1] },
  { xL := mkQ (157) 200, xR := mkQ (79) 100, V1 := mkQ (2030) 1811, V2 := mkQ (69) 85, W2 := mkQ (896) 1123, lam0 := mkQ (195) 1856, V_unis := [mkQ (356) 357, mkQ (1) 1] },
  { xL := mkQ (79) 100, xR := mkQ (159) 200, V1 := mkQ (546) 487, V2 := mkQ (1097) 1357, W2 := mkQ (568) 715, lam0 := mkQ (200) 1853, V_unis := [mkQ (1223) 1226, mkQ (1) 1] },
  { xL := mkQ (159) 200, xR := mkQ (4) 5, V1 := mkQ (1931) 1722, V2 := mkQ (1057) 1313, W2 := mkQ (647) 818, lam0 := mkQ (54) 487, V_unis := [mkQ (1729) 1733, mkQ (1) 1] },
  { xL := mkQ (4) 5, xR := mkQ (161) 200, V1 := mkQ (535) 477, V2 := mkQ (97) 121, W2 := mkQ (919) 1167, lam0 := mkQ (186) 1633, V_unis := [mkQ (474) 475, mkQ (1) 1] }
]

private theorem ok1A_8_3 : checkBoxes siv1A (mkQ (153) 200) (mkQ (161) 200) boxes1A_8_3 = true := rfl

private theorem cov1A_8_3 : ∀ x ∈ Set.Icc ((mkQ (153) 200 : ℚ) : ℝ) ((mkQ (161) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_8_3]) (siv1A_eq ▸ ok1A_8_3)

private def boxes1A_8_4 : List BoxCert := [
  { xL := mkQ (161) 200, xR := mkQ (81) 100, V1 := mkQ (1013) 903, V2 := mkQ (641) 803, W2 := mkQ (1528) 1949, lam0 := mkQ (115) 983, V_unis := [mkQ (1091) 1093, mkQ (1) 1] },
  { xL := mkQ (81) 100, xR := mkQ (41) 50, V1 := mkQ (1920) 1711, V2 := mkQ (1208) 1523, W2 := mkQ (1387) 1781, lam0 := mkQ (233) 1913, V_unis := [mkQ (1181) 1183, mkQ (1) 1] },
  { xL := mkQ (41) 50, xR := mkQ (83) 100, V1 := mkQ (1987) 1770, V2 := mkQ (287) 365, W2 := mkQ (1045) 1354, lam0 := mkQ (158) 1229, V_unis := [mkQ (1495) 1497, mkQ (1) 1] },
  { xL := mkQ (83) 100, xR := mkQ (21) 25, V1 := mkQ (1871) 1666, V2 := mkQ (883) 1133, W2 := mkQ (1359) 1777, lam0 := mkQ (235) 1731, V_unis := [mkQ (987) 988, mkQ (1) 1] },
  { xL := mkQ (21) 25, xR := mkQ (17) 20, V1 := mkQ (2156) 1919, V2 := mkQ (95) 123, W2 := mkQ (1348) 1779, lam0 := mkQ (36) 251, V_unis := [mkQ (1097) 1098, mkQ (1) 1] },
  { xL := mkQ (17) 20, xR := mkQ (43) 50, V1 := mkQ (1750) 1557, V2 := mkQ (577) 754, W2 := mkQ (1457) 1941, lam0 := mkQ (249) 1642, V_unis := [mkQ (1598) 1599, mkQ (1) 1] },
  { xL := mkQ (43) 50, xR := mkQ (87) 100, V1 := mkQ (479) 426, V2 := mkQ (1100) 1451, W2 := mkQ (835) 1123, lam0 := mkQ (315) 1963, V_unis := [mkQ (1999) 2000, mkQ (1) 1] },
  { xL := mkQ (87) 100, xR := mkQ (22) 25, V1 := mkQ (2189) 1946, V2 := mkQ (455) 606, W2 := mkQ (257) 349, lam0 := mkQ (273) 1606, V_unis := [mkQ (1999) 2000, mkQ (1) 1] }
]

private theorem ok1A_8_4 : checkBoxes siv1A (mkQ (161) 200) (mkQ (22) 25) boxes1A_8_4 = true := rfl

private theorem cov1A_8_4 : ∀ x ∈ Set.Icc ((mkQ (161) 200 : ℚ) : ℝ) ((mkQ (22) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_8_4]) (siv1A_eq ▸ ok1A_8_4)

private def boxes1A_8_5 : List BoxCert := [
  { xL := mkQ (22) 25, xR := mkQ (89) 100, V1 := mkQ (2119) 1883, V2 := mkQ (255) 343, W2 := mkQ (377) 517, lam0 := mkQ (315) 1747, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (89) 100, xR := mkQ (91) 100, V1 := mkQ (411) 365, V2 := mkQ (41) 56, W2 := mkQ (676) 941, lam0 := mkQ (307) 1554, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (91) 100, xR := mkQ (93) 100, V1 := mkQ (790) 701, V2 := mkQ (407) 568, W2 := mkQ (1100) 1563, lam0 := mkQ (166) 739, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (93) 100, xR := mkQ (19) 20, V1 := mkQ (2187) 1939, V2 := mkQ (1159) 1655, W2 := mkQ (964) 1399, lam0 := mkQ (307) 1190, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (19) 20, xR := mkQ (97) 100, V1 := mkQ (1428) 1265, V2 := mkQ (595) 871, W2 := mkQ (983) 1458, lam0 := mkQ (239) 796, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (97) 100, xR := mkQ (49) 50, V1 := mkQ (1822) 1613, V2 := mkQ (314) 469, W2 := mkQ (309) 466, lam0 := mkQ (114) 335, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (49) 50, xR := mkQ (99) 100, V1 := mkQ (1677) 1484, V2 := mkQ (1153) 1747, W2 := mkQ (979) 1493, lam0 := mkQ (527) 1415, V_unis := [mkQ (1) 1, mkQ (1) 1] }
]

private theorem ok1A_8_5 : checkBoxes siv1A (mkQ (22) 25) (mkQ (99) 100) boxes1A_8_5 = true := rfl

private theorem cov1A_8_5 : ∀ x ∈ Set.Icc ((mkQ (22) 25 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_8_5]) (siv1A_eq ▸ ok1A_8_5)

theorem cert1A_chunk8_covers : ∀ x ∈ Set.Icc ((mkQ (67) 100 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_8_1) cov1A_8_2) cov1A_8_3) cov1A_8_4) cov1A_8_5

end VPlusTetra
