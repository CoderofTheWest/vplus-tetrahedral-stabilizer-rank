/-
VPlusTetra.VPlusCert2A6
=======================
Certificate `combined_pure1pool` — Region 2 chunk 6/6 (44 boxes: [14/25, 99/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2A_6_1 : List BoxCert := [
  { xL := mkQ (14) 25, xR := mkQ (57) 100, V1 := mkQ (2208) 1975, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1309) 1371, mkQ (719) 743, mkQ (1) 1] },
  { xL := mkQ (57) 100, xR := mkQ (29) 50, V1 := mkQ (973) 870, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (91) 96, mkQ (1777) 1832, mkQ (1) 1] },
  { xL := mkQ (29) 50, xR := mkQ (59) 100, V1 := mkQ (2213) 1978, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (559) 594, mkQ (174) 179, mkQ (1) 1] },
  { xL := mkQ (59) 100, xR := mkQ (3) 5, V1 := mkQ (1042) 931, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (911) 975, mkQ (1918) 1969, mkQ (1) 1] },
  { xL := mkQ (3) 5, xR := mkQ (61) 100, V1 := mkQ (889) 794, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1307) 1409, mkQ (1923) 1970, mkQ (1) 1] },
  { xL := mkQ (61) 100, xR := mkQ (31) 50, V1 := mkQ (1278) 1141, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1817) 1973, mkQ (753) 770, mkQ (1) 1] },
  { xL := mkQ (31) 50, xR := mkQ (63) 100, V1 := mkQ (2083) 1859, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1458) 1595, mkQ (534) 545, mkQ (1) 1] },
  { xL := mkQ (63) 100, xR := mkQ (16) 25, V1 := mkQ (1993) 1778, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1589) 1751, mkQ (1815) 1849, mkQ (1) 1] },
  { xL := mkQ (16) 25, xR := mkQ (13) 20, V1 := mkQ (1959) 1747, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (209) 232, mkQ (1464) 1489, mkQ (1) 1] },
  { xL := mkQ (13) 20, xR := mkQ (131) 200, V1 := mkQ (295) 263, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (533) 595, mkQ (1635) 1661, mkQ (1) 1] }
]

private theorem ok2A_6_1 : checkBoxes siv2A (mkQ (14) 25) (mkQ (131) 200) boxes2A_6_1 = true := rfl

private theorem cov2A_6_1 : ∀ x ∈ Set.Icc ((mkQ (14) 25 : ℚ) : ℝ) ((mkQ (131) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_6_1]) (siv2A_eq ▸ ok2A_6_1)

private def boxes2A_6_2 : List BoxCert := [
  { xL := mkQ (131) 200, xR := mkQ (33) 50, V1 := mkQ (2209) 1969, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1329) 1489, mkQ (1128) 1145, mkQ (1) 1] },
  { xL := mkQ (33) 50, xR := mkQ (133) 200, V1 := mkQ (1939) 1728, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (313) 352, mkQ (1247) 1265, mkQ (1) 1] },
  { xL := mkQ (133) 200, xR := mkQ (67) 100, V1 := mkQ (1991) 1774, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1062) 1199, mkQ (147) 149, mkQ (1) 1] },
  { xL := mkQ (67) 100, xR := mkQ (27) 40, V1 := mkQ (1255) 1118, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1751) 1984, mkQ (1927) 1952, mkQ (1) 1] },
  { xL := mkQ (27) 40, xR := mkQ (17) 25, V1 := mkQ (2003) 1784, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (618) 703, mkQ (1627) 1647, mkQ (1) 1] },
  { xL := mkQ (17) 25, xR := mkQ (137) 200, V1 := mkQ (347) 309, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (515) 588, mkQ (1822) 1843, mkQ (1) 1] },
  { xL := mkQ (137) 200, xR := mkQ (69) 100, V1 := mkQ (1167) 1039, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (911) 1044, mkQ (1540) 1557, mkQ (1) 1] },
  { xL := mkQ (69) 100, xR := mkQ (139) 200, V1 := mkQ (1329) 1183, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1694) 1949, mkQ (1939) 1959, mkQ (1) 1] },
  { xL := mkQ (139) 200, xR := mkQ (7) 10, V1 := mkQ (1954) 1739, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (936) 1081, mkQ (1317) 1330, mkQ (1) 1] },
  { xL := mkQ (7) 10, xR := mkQ (141) 200, V1 := mkQ (2087) 1857, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (809) 938, mkQ (328) 331, mkQ (1) 1] }
]

private theorem ok2A_6_2 : checkBoxes siv2A (mkQ (131) 200) (mkQ (141) 200) boxes2A_6_2 = true := rfl

private theorem cov2A_6_2 : ∀ x ∈ Set.Icc ((mkQ (131) 200 : ℚ) : ℝ) ((mkQ (141) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_6_2]) (siv2A_eq ▸ ok2A_6_2)

private def boxes2A_6_3 : List BoxCert := [
  { xL := mkQ (141) 200, xR := mkQ (71) 100, V1 := mkQ (2129) 1894, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1343) 1563, mkQ (1944) 1961, mkQ (1) 1] },
  { xL := mkQ (71) 100, xR := mkQ (143) 200, V1 := mkQ (1800) 1601, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1254) 1465, mkQ (1094) 1103, mkQ (1) 1] },
  { xL := mkQ (143) 200, xR := mkQ (18) 25, V1 := mkQ (1463) 1301, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1163) 1364, mkQ (1927) 1942, mkQ (1) 1] },
  { xL := mkQ (18) 25, xR := mkQ (29) 40, V1 := mkQ (1632) 1451, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1347) 1586, mkQ (138) 139, mkQ (1) 1] },
  { xL := mkQ (29) 40, xR := mkQ (73) 100, V1 := mkQ (2242) 1993, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (598) 707, mkQ (743) 748, mkQ (1) 1] },
  { xL := mkQ (73) 100, xR := mkQ (147) 200, V1 := mkQ (2247) 1997, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1467) 1741, mkQ (1253) 1261, mkQ (1) 1] },
  { xL := mkQ (147) 200, xR := mkQ (37) 50, V1 := mkQ (341) 303, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (903) 1076, mkQ (1847) 1858, mkQ (1) 1] },
  { xL := mkQ (37) 50, xR := mkQ (149) 200, V1 := mkQ (663) 589, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (265) 317, mkQ (1961) 1972, mkQ (1) 1] },
  { xL := mkQ (149) 200, xR := mkQ (3) 4, V1 := mkQ (1798) 1597, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1546) 1857, mkQ (1165) 1171, mkQ (1) 1] },
  { xL := mkQ (3) 4, xR := mkQ (151) 200, V1 := mkQ (259) 230, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (427) 515, mkQ (1862) 1871, mkQ (1) 1] }
]

private theorem ok2A_6_3 : checkBoxes siv2A (mkQ (141) 200) (mkQ (151) 200) boxes2A_6_3 = true := rfl

private theorem cov2A_6_3 : ∀ x ∈ Set.Icc ((mkQ (141) 200 : ℚ) : ℝ) ((mkQ (151) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_6_3]) (siv2A_eq ▸ ok2A_6_3)

private def boxes2A_6_4 : List BoxCert := [
  { xL := mkQ (151) 200, xR := mkQ (19) 25, V1 := mkQ (2149) 1908, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (536) 649, mkQ (1114) 1119, mkQ (1) 1] },
  { xL := mkQ (19) 25, xR := mkQ (77) 100, V1 := mkQ (1619) 1437, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (293) 357, mkQ (1816) 1823, mkQ (1) 1] },
  { xL := mkQ (77) 100, xR := mkQ (39) 50, V1 := mkQ (869) 771, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1129) 1387, mkQ (880) 883, mkQ (1) 1] },
  { xL := mkQ (39) 50, xR := mkQ (79) 100, V1 := mkQ (1264) 1121, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1605) 1988, mkQ (356) 357, mkQ (1) 1] },
  { xL := mkQ (79) 100, xR := mkQ (4) 5, V1 := mkQ (1912) 1695, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (369) 461, mkQ (811) 813, mkQ (1) 1] },
  { xL := mkQ (4) 5, xR := mkQ (81) 100, V1 := mkQ (1660) 1471, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (731) 921, mkQ (491) 492, mkQ (1) 1] },
  { xL := mkQ (81) 100, xR := mkQ (83) 100, V1 := mkQ (743) 658, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (911) 1163, mkQ (649) 650, mkQ (1) 1] },
  { xL := mkQ (83) 100, xR := mkQ (17) 20, V1 := mkQ (1989) 1760, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (964) 1253, mkQ (1097) 1098, mkQ (1) 1] },
  { xL := mkQ (17) 20, xR := mkQ (87) 100, V1 := mkQ (2218) 1961, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (737) 976, mkQ (1598) 1599, mkQ (1) 1] },
  { xL := mkQ (87) 100, xR := mkQ (89) 100, V1 := mkQ (1535) 1356, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1477) 1994, mkQ (1999) 2000, mkQ (1) 1] }
]

private theorem ok2A_6_4 : checkBoxes siv2A (mkQ (151) 200) (mkQ (89) 100) boxes2A_6_4 = true := rfl

private theorem cov2A_6_4 : ∀ x ∈ Set.Icc ((mkQ (151) 200 : ℚ) : ℝ) ((mkQ (89) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_6_4]) (siv2A_eq ▸ ok2A_6_4)

private def boxes2A_6_5 : List BoxCert := [
  { xL := mkQ (89) 100, xR := mkQ (91) 100, V1 := mkQ (409) 361, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1036) 1427, mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (91) 100, xR := mkQ (93) 100, V1 := mkQ (127) 112, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (993) 1397, mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (93) 100, xR := mkQ (97) 100, V1 := mkQ (1652) 1455, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (323) 470, mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (97) 100, xR := mkQ (99) 100, V1 := mkQ (1005) 884, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (449) 678, mkQ (1) 1, mkQ (1) 1] }
]

private theorem ok2A_6_5 : checkBoxes siv2A (mkQ (89) 100) (mkQ (99) 100) boxes2A_6_5 = true := rfl

private theorem cov2A_6_5 : ∀ x ∈ Set.Icc ((mkQ (89) 100 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_6_5]) (siv2A_eq ▸ ok2A_6_5)

theorem cert2A_chunk6_covers : ∀ x ∈ Set.Icc ((mkQ (14) 25 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2A_6_1) cov2A_6_2) cov2A_6_3) cov2A_6_4) cov2A_6_5

end VPlusTetra
