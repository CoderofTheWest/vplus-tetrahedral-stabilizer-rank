/-
VPlusTetra.VPlusCert1B6
=======================
Certificate `standalone_rs_primary` — Region 2 chunk 6/6 (46 boxes: [19/50, 99/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1B_6_1 : List BoxCert := [
  { xL := mkQ (19) 50, xR := mkQ (39) 100, V1 := mkQ (1935) 1762, V2 := mkQ (1181) 1090, W2 := mkQ (440) 403, lam0 := mkQ (-56) 1629, V_unis := [mkQ (1774) 1883, mkQ (474) 475] },
  { xL := mkQ (39) 100, xR := mkQ (2) 5, V1 := mkQ (1951) 1776, V2 := mkQ (922) 857, W2 := mkQ (2157) 1991, lam0 := mkQ (-36) 1153, V_unis := [mkQ (1888) 1999, mkQ (595) 596] },
  { xL := mkQ (2) 5, xR := mkQ (41) 100, V1 := mkQ (2078) 1891, V2 := mkQ (2049) 1918, W2 := mkQ (1375) 1279, lam0 := mkQ (-33) 1174, V_unis := [mkQ (1709) 1805, mkQ (1495) 1497] },
  { xL := mkQ (41) 100, xR := mkQ (21) 50, V1 := mkQ (1894) 1723, V2 := mkQ (157) 148, W2 := mkQ (495) 464, lam0 := mkQ (-31) 1238, V_unis := [mkQ (901) 949, mkQ (852) 853] },
  { xL := mkQ (21) 50, xR := mkQ (43) 100, V1 := mkQ (1943) 1767, V2 := mkQ (2091) 1985, W2 := mkQ (776) 733, lam0 := mkQ (-38) 1727, V_unis := [mkQ (1207) 1268, mkQ (1151) 1152] },
  { xL := mkQ (43) 100, xR := mkQ (11) 25, V1 := mkQ (2190) 1991, V2 := mkQ (227) 217, W2 := mkQ (1391) 1324, lam0 := mkQ (-18) 947, V_unis := [mkQ (1611) 1688, mkQ (1396) 1397] },
  { xL := mkQ (11) 25, xR := mkQ (9) 20, V1 := mkQ (2029) 1844, V2 := mkQ (562) 541, W2 := mkQ (318) 305, lam0 := mkQ (-8) 499, V_unis := [mkQ (1553) 1623, mkQ (1902) 1903] },
  { xL := mkQ (9) 20, xR := mkQ (23) 50, V1 := mkQ (2077) 1887, V2 := mkQ (1991) 1930, W2 := mkQ (1697) 1640, lam0 := mkQ (-23) 1762, V_unis := [mkQ (1511) 1575, mkQ (1999) 2000] }
]

private theorem ok1B_6_1 : checkBoxes siv1B (mkQ (19) 50) (mkQ (23) 50) boxes1B_6_1 = true := rfl

private theorem cov1B_6_1 : ∀ x ∈ Set.Icc ((mkQ (19) 50 : ℚ) : ℝ) ((mkQ (23) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_6_1]) (siv1B_eq ▸ ok1B_6_1)

private def boxes1B_6_2 : List BoxCert := [
  { xL := mkQ (23) 50, xR := mkQ (47) 100, V1 := mkQ (1253) 1138, V2 := mkQ (961) 938, W2 := mkQ (1527) 1487, lam0 := mkQ (-19) 1870, V_unis := [mkQ (1823) 1895, mkQ (1999) 2000] },
  { xL := mkQ (47) 100, xR := mkQ (12) 25, V1 := mkQ (1781) 1617, V2 := mkQ (175) 172, W2 := mkQ (1969) 1932, lam0 := mkQ (-13) 1797, V_unis := [mkQ (1162) 1205, mkQ (1999) 2000] },
  { xL := mkQ (12) 25, xR := mkQ (49) 100, V1 := mkQ (1353) 1228, V2 := mkQ (1847) 1828, W2 := mkQ (1771) 1751, lam0 := mkQ (-4) 923, V_unis := [mkQ (959) 992, mkQ (1999) 2000] },
  { xL := mkQ (49) 100, xR := mkQ (51) 100, V1 := mkQ (2111) 1915, V2 := mkQ (1) 1, W2 := mkQ (1) 1, lam0 := mkQ (0) 1, V_unis := [mkQ (617) 636, mkQ (1) 1] },
  { xL := mkQ (51) 100, xR := mkQ (53) 100, V1 := mkQ (1316) 1193, V2 := mkQ (1291) 1309, W2 := mkQ (1701) 1727, lam0 := mkQ (7) 1208, V_unis := [mkQ (1407) 1444, mkQ (1) 1] },
  { xL := mkQ (53) 100, xR := mkQ (11) 20, V1 := mkQ (2030) 1839, V2 := mkQ (1855) 1907, W2 := mkQ (292) 301, lam0 := mkQ (15) 1294, V_unis := [mkQ (633) 647, mkQ (1) 1] },
  { xL := mkQ (11) 20, xR := mkQ (57) 100, V1 := mkQ (1742) 1577, V2 := mkQ (1603) 1671, W2 := mkQ (922) 965, lam0 := mkQ (27) 1544, V_unis := [mkQ (1463) 1490, mkQ (1) 1] },
  { xL := mkQ (57) 100, xR := mkQ (59) 100, V1 := mkQ (2066) 1869, V2 := mkQ (753) 796, W2 := mkQ (1737) 1846, lam0 := mkQ (37) 1574, V_unis := [mkQ (1128) 1145, mkQ (1) 1] }
]

private theorem ok1B_6_2 : checkBoxes siv1B (mkQ (23) 50) (mkQ (59) 100) boxes1B_6_2 = true := rfl

private theorem cov1B_6_2 : ∀ x ∈ Set.Icc ((mkQ (23) 50 : ℚ) : ℝ) ((mkQ (59) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_6_2]) (siv1B_eq ▸ ok1B_6_2)

private def boxes1B_6_3 : List BoxCert := [
  { xL := mkQ (59) 100, xR := mkQ (61) 100, V1 := mkQ (1573) 1422, V2 := mkQ (1069) 1146, W2 := mkQ (568) 613, lam0 := mkQ (51) 1721, V_unis := [mkQ (1873) 1896, mkQ (1) 1] },
  { xL := mkQ (61) 100, xR := mkQ (63) 100, V1 := mkQ (2204) 1991, V2 := mkQ (1774) 1929, W2 := mkQ (1583) 1735, lam0 := mkQ (30) 833, V_unis := [mkQ (1317) 1330, mkQ (1) 1] },
  { xL := mkQ (63) 100, xR := mkQ (13) 20, V1 := mkQ (2107) 1902, V2 := mkQ (1116) 1231, W2 := mkQ (1580) 1759, lam0 := mkQ (41) 963, V_unis := [mkQ (380) 383, mkQ (1) 1] },
  { xL := mkQ (13) 20, xR := mkQ (67) 100, V1 := mkQ (929) 838, V2 := mkQ (1754) 1963, W2 := mkQ (1397) 1580, lam0 := mkQ (40) 809, V_unis := [mkQ (1659) 1669, mkQ (1) 1] },
  { xL := mkQ (67) 100, xR := mkQ (69) 100, V1 := mkQ (1957) 1764, V2 := mkQ (759) 862, W2 := mkQ (1703) 1957, lam0 := mkQ (45) 794, V_unis := [mkQ (1939) 1948, mkQ (1) 1] },
  { xL := mkQ (69) 100, xR := mkQ (71) 100, V1 := mkQ (141) 127, V2 := mkQ (301) 347, W2 := mkQ (1388) 1621, lam0 := mkQ (94) 1461, V_unis := [mkQ (1709) 1715, mkQ (1) 1] },
  { xL := mkQ (71) 100, xR := mkQ (18) 25, V1 := mkQ (992) 893, V2 := mkQ (1271) 1482, W2 := mkQ (1377) 1628, lam0 := mkQ (84) 1193, V_unis := [mkQ (356) 357, mkQ (1) 1] },
  { xL := mkQ (18) 25, xR := mkQ (73) 100, V1 := mkQ (2167) 1950, V2 := mkQ (40) 47, W2 := mkQ (557) 664, lam0 := mkQ (148) 1983, V_unis := [mkQ (442) 443, mkQ (1) 1] }
]

private theorem ok1B_6_3 : checkBoxes siv1B (mkQ (59) 100) (mkQ (73) 100) boxes1B_6_3 = true := rfl

private theorem cov1B_6_3 : ∀ x ∈ Set.Icc ((mkQ (59) 100 : ℚ) : ℝ) ((mkQ (73) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_6_3]) (siv1B_eq ▸ ok1B_6_3)

private def boxes1B_6_4 : List BoxCert := [
  { xL := mkQ (73) 100, xR := mkQ (37) 50, V1 := mkQ (2080) 1871, V2 := mkQ (38) 45, W2 := mkQ (1064) 1279, lam0 := mkQ (43) 544, V_unis := [mkQ (491) 492, mkQ (1) 1] },
  { xL := mkQ (37) 50, xR := mkQ (3) 4, V1 := mkQ (486) 437, V2 := mkQ (1669) 1992, W2 := mkQ (1291) 1565, lam0 := mkQ (27) 323, V_unis := [mkQ (1181) 1183, mkQ (1) 1] },
  { xL := mkQ (3) 4, xR := mkQ (19) 25, V1 := mkQ (257) 231, V2 := mkQ (1039) 1250, W2 := mkQ (1267) 1549, lam0 := mkQ (107) 1211, V_unis := [mkQ (1495) 1497, mkQ (1) 1] },
  { xL := mkQ (19) 25, xR := mkQ (77) 100, V1 := mkQ (1123) 1009, V2 := mkQ (47) 57, W2 := mkQ (133) 164, lam0 := mkQ (88) 943, V_unis := [mkQ (852) 853, mkQ (1) 1] },
  { xL := mkQ (77) 100, xR := mkQ (39) 50, V1 := mkQ (1934) 1737, V2 := mkQ (220) 269, W2 := mkQ (1493) 1857, lam0 := mkQ (47) 477, V_unis := [mkQ (1151) 1152, mkQ (1) 1] },
  { xL := mkQ (39) 50, xR := mkQ (79) 100, V1 := mkQ (2035) 1827, V2 := mkQ (1576) 1943, W2 := mkQ (581) 729, lam0 := mkQ (159) 1529, V_unis := [mkQ (1375) 1376, mkQ (1) 1] },
  { xL := mkQ (79) 100, xR := mkQ (4) 5, V1 := mkQ (39) 35, V2 := mkQ (1040) 1293, W2 := mkQ (1369) 1733, lam0 := mkQ (71) 647, V_unis := [mkQ (1598) 1599, mkQ (1) 1] },
  { xL := mkQ (4) 5, xR := mkQ (81) 100, V1 := mkQ (1613) 1447, V2 := mkQ (1461) 1832, W2 := mkQ (1497) 1912, lam0 := mkQ (131) 1131, V_unis := [mkQ (1999) 2000, mkQ (1) 1] }
]

private theorem ok1B_6_4 : checkBoxes siv1B (mkQ (73) 100) (mkQ (81) 100) boxes1B_6_4 = true := rfl

private theorem cov1B_6_4 : ∀ x ∈ Set.Icc ((mkQ (73) 100 : ℚ) : ℝ) ((mkQ (81) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_6_4]) (siv1B_eq ▸ ok1B_6_4)

private def boxes1B_6_5 : List BoxCert := [
  { xL := mkQ (81) 100, xR := mkQ (41) 50, V1 := mkQ (1714) 1537, V2 := mkQ (1495) 1891, W2 := mkQ (1229) 1584, lam0 := mkQ (172) 1407, V_unis := [mkQ (1999) 2000, mkQ (1) 1] },
  { xL := mkQ (41) 50, xR := mkQ (83) 100, V1 := mkQ (1187) 1064, V2 := mkQ (1532) 1955, W2 := mkQ (1217) 1583, lam0 := mkQ (199) 1542, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (83) 100, xR := mkQ (21) 25, V1 := mkQ (779) 698, V2 := mkQ (73) 94, W2 := mkQ (1451) 1905, lam0 := mkQ (217) 1592, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (21) 25, xR := mkQ (17) 20, V1 := mkQ (853) 764, V2 := mkQ (1499) 1948, W2 := mkQ (372) 493, lam0 := mkQ (137) 951, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (17) 20, xR := mkQ (43) 50, V1 := mkQ (1767) 1582, V2 := mkQ (664) 871, W2 := mkQ (1293) 1730, lam0 := mkQ (94) 617, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (43) 50, xR := mkQ (87) 100, V1 := mkQ (257) 230, V2 := mkQ (1193) 1580, W2 := mkQ (698) 943, lam0 := mkQ (299) 1854, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (87) 100, xR := mkQ (22) 25, V1 := mkQ (332) 297, V2 := mkQ (732) 979, W2 := mkQ (1084) 1479, lam0 := mkQ (27) 158, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (22) 25, xR := mkQ (89) 100, V1 := mkQ (1711) 1530, V2 := mkQ (909) 1228, W2 := mkQ (1357) 1870, lam0 := mkQ (173) 954, V_unis := [mkQ (1) 1, mkQ (1) 1] }
]

private theorem ok1B_6_5 : checkBoxes siv1B (mkQ (81) 100) (mkQ (89) 100) boxes1B_6_5 = true := rfl

private theorem cov1B_6_5 : ∀ x ∈ Set.Icc ((mkQ (81) 100 : ℚ) : ℝ) ((mkQ (89) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_6_5]) (siv1B_eq ▸ ok1B_6_5)

private def boxes1B_6_6 : List BoxCert := [
  { xL := mkQ (89) 100, xR := mkQ (91) 100, V1 := mkQ (442) 395, V2 := mkQ (849) 1165, W2 := mkQ (1295) 1812, lam0 := mkQ (235) 1182, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (91) 100, xR := mkQ (93) 100, V1 := mkQ (1541) 1376, V2 := mkQ (765) 1073, W2 := mkQ (520) 743, lam0 := mkQ (401) 1772, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (93) 100, xR := mkQ (19) 20, V1 := mkQ (371) 331, V2 := mkQ (1099) 1578, W2 := mkQ (1302) 1901, lam0 := mkQ (235) 903, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (19) 20, xR := mkQ (97) 100, V1 := mkQ (1179) 1051, V2 := mkQ (751) 1106, W2 := mkQ (769) 1148, lam0 := mkQ (565) 1862, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (97) 100, xR := mkQ (49) 50, V1 := mkQ (1741) 1551, V2 := mkQ (1037) 1559, W2 := mkQ (1001) 1520, lam0 := mkQ (627) 1820, V_unis := [mkQ (1) 1, mkQ (1) 1] },
  { xL := mkQ (49) 50, xR := mkQ (99) 100, V1 := mkQ (1251) 1114, V2 := mkQ (938) 1431, W2 := mkQ (1295) 1989, lam0 := mkQ (677) 1793, V_unis := [mkQ (1) 1, mkQ (1) 1] }
]

private theorem ok1B_6_6 : checkBoxes siv1B (mkQ (89) 100) (mkQ (99) 100) boxes1B_6_6 = true := rfl

private theorem cov1B_6_6 : ∀ x ∈ Set.Icc ((mkQ (89) 100 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_6_6]) (siv1B_eq ▸ ok1B_6_6)

theorem cert1B_chunk6_covers : ∀ x ∈ Set.Icc ((mkQ (19) 50 : ℚ) : ℝ) ((mkQ (99) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1B_6_1) cov1B_6_2) cov1B_6_3) cov1B_6_4) cov1B_6_5) cov1B_6_6

end VPlusTetra
