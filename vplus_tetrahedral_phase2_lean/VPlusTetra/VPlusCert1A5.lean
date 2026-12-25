/-
VPlusTetra.VPlusCert1A5
=======================
Certificate `combined_rs_primary` — Region 2 chunk 5/8 (39 boxes: [67/800, 71/400]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_5_1 : List BoxCert := [
  { xL := mkQ (67) 800, xR := mkQ (17) 200, V1 := mkQ (2116) 1933, V2 := mkQ (2768) 1993, W2 := mkQ (1628) 1151, lam0 := mkQ (-232) 1063, V_unis := [mkQ (1673) 1478, mkQ (1524) 1559] },
  { xL := mkQ (17) 200, xR := mkQ (69) 800, V1 := mkQ (890) 813, V2 := mkQ (1889) 1362, W2 := mkQ (1229) 870, lam0 := mkQ (-171) 790, V_unis := [mkQ (1340) 1187, mkQ (565) 579] },
  { xL := mkQ (69) 800, xR := mkQ (7) 80, V1 := mkQ (1814) 1657, V2 := mkQ (2669) 1927, W2 := mkQ (704) 499, lam0 := mkQ (-73) 340, V_unis := [mkQ (134) 119, mkQ (1918) 1969] },
  { xL := mkQ (7) 80, xR := mkQ (9) 100, V1 := mkQ (485) 443, V2 := mkQ (405) 293, W2 := mkQ (2343) 1664, lam0 := mkQ (-423) 1994, V_unis := [mkQ (673) 600, mkQ (1196) 1231] },
  { xL := mkQ (9) 100, xR := mkQ (37) 400, V1 := mkQ (1777) 1623, V2 := mkQ (193) 140, W2 := mkQ (2007) 1429, lam0 := mkQ (-62) 297, V_unis := [mkQ (1539) 1379, mkQ (585) 604] },
  { xL := mkQ (37) 400, xR := mkQ (19) 200, V1 := mkQ (761) 695, V2 := mkQ (1742) 1267, W2 := mkQ (2184) 1559, lam0 := mkQ (-128) 623, V_unis := [mkQ (181) 163, mkQ (310) 321] },
  { xL := mkQ (19) 200, xR := mkQ (39) 400, V1 := mkQ (265) 242, V2 := mkQ (2663) 1942, W2 := mkQ (735) 526, lam0 := mkQ (-307) 1518, V_unis := [mkQ (1377) 1246, mkQ (1775) 1843] },
  { xL := mkQ (39) 400, xR := mkQ (1) 10, V1 := mkQ (1773) 1619, V2 := mkQ (2548) 1863, W2 := mkQ (2474) 1775, lam0 := mkQ (-177) 889, V_unis := [mkQ (1442) 1311, mkQ (1853) 1929] }
]

private theorem ok1A_5_1 : checkBoxes siv1A (mkQ (67) 800) (mkQ (1) 10) boxes1A_5_1 = true := rfl

private theorem cov1A_5_1 : ∀ x ∈ Set.Icc ((mkQ (67) 800 : ℚ) : ℝ) ((mkQ (1) 10 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_5_1]) (siv1A_eq ▸ ok1A_5_1)

private def boxes1A_5_2 : List BoxCert := [
  { xL := mkQ (1) 10, xR := mkQ (41) 400, V1 := mkQ (1323) 1208, V2 := mkQ (2525) 1851, W2 := mkQ (887) 638, lam0 := mkQ (-247) 1260, V_unis := [mkQ (1187) 1084, mkQ (1036) 1081] },
  { xL := mkQ (41) 400, xR := mkQ (21) 200, V1 := mkQ (1345) 1228, V2 := mkQ (483) 355, W2 := mkQ (147) 106, lam0 := mkQ (-343) 1777, V_unis := [mkQ (509) 467, mkQ (1026) 1073] },
  { xL := mkQ (21) 200, xR := mkQ (43) 400, V1 := mkQ (1769) 1615, V2 := mkQ (2417) 1781, W2 := mkQ (1808) 1307, lam0 := mkQ (-119) 626, V_unis := [mkQ (1375) 1267, mkQ (167) 175] },
  { xL := mkQ (43) 400, xR := mkQ (11) 100, V1 := mkQ (2135) 1949, V2 := mkQ (2645) 1954, W2 := mkQ (178) 129, lam0 := mkQ (-349) 1864, V_unis := [mkQ (362) 335, mkQ (861) 904] },
  { xL := mkQ (11) 100, xR := mkQ (9) 80, V1 := mkQ (1709) 1560, V2 := mkQ (2294) 1699, W2 := mkQ (713) 518, lam0 := mkQ (-71) 385, V_unis := [mkQ (1598) 1485, mkQ (1007) 1059] },
  { xL := mkQ (9) 80, xR := mkQ (23) 200, V1 := mkQ (2063) 1883, V2 := mkQ (167) 124, W2 := mkQ (173) 126, lam0 := mkQ (-331) 1822, V_unis := [mkQ (809) 755, mkQ (1894) 1995] },
  { xL := mkQ (23) 200, xR := mkQ (47) 400, V1 := mkQ (2050) 1871, V2 := mkQ (1553) 1156, W2 := mkQ (1345) 982, lam0 := mkQ (-332) 1855, V_unis := [mkQ (1252) 1173, mkQ (786) 829] },
  { xL := mkQ (47) 400, xR := mkQ (3) 25, V1 := mkQ (2140) 1953, V2 := mkQ (725) 541, W2 := mkQ (2197) 1608, lam0 := mkQ (-252) 1429, V_unis := [mkQ (2093) 1969, mkQ (965) 1019] }
]

private theorem ok1A_5_2 : checkBoxes siv1A (mkQ (1) 10) (mkQ (3) 25) boxes1A_5_2 = true := rfl

private theorem cov1A_5_2 : ∀ x ∈ Set.Icc ((mkQ (1) 10 : ℚ) : ℝ) ((mkQ (3) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_5_2]) (siv1A_eq ▸ ok1A_5_2)

private def boxes1A_5_3 : List BoxCert := [
  { xL := mkQ (3) 25, xR := mkQ (49) 400, V1 := mkQ (972) 887, V2 := mkQ (1036) 775, W2 := mkQ (2565) 1882, lam0 := mkQ (-216) 1243, V_unis := [mkQ (1797) 1697, mkQ (1592) 1683] },
  { xL := mkQ (49) 400, xR := mkQ (1) 8, V1 := mkQ (857) 782, V2 := mkQ (2219) 1664, W2 := mkQ (2503) 1841, lam0 := mkQ (-199) 1162, V_unis := [mkQ (96) 91, mkQ (1837) 1944] },
  { xL := mkQ (1) 8, xR := mkQ (51) 400, V1 := mkQ (1393) 1271, V2 := mkQ (2614) 1965, W2 := mkQ (1949) 1437, lam0 := mkQ (-307) 1819, V_unis := [mkQ (2057) 1957, mkQ (827) 876] },
  { xL := mkQ (51) 400, xR := mkQ (13) 100, V1 := mkQ (1449) 1322, V2 := mkQ (211) 159, W2 := mkQ (2219) 1640, lam0 := mkQ (-331) 1990, V_unis := [mkQ (1795) 1714, mkQ (701) 743] },
  { xL := mkQ (13) 100, xR := mkQ (53) 400, V1 := mkQ (2189) 1997, V2 := mkQ (1819) 1374, W2 := mkQ (2273) 1684, lam0 := mkQ (-172) 1049, V_unis := [mkQ (909) 871, mkQ (776) 823] },
  { xL := mkQ (53) 400, xR := mkQ (27) 200, V1 := mkQ (581) 530, V2 := mkQ (1322) 1001, W2 := mkQ (917) 681, lam0 := mkQ (-16) 99, V_unis := [mkQ (1484) 1427, mkQ (1701) 1805] },
  { xL := mkQ (27) 200, xR := mkQ (11) 80, V1 := mkQ (1810) 1651, V2 := mkQ (2361) 1792, W2 := mkQ (1213) 903, lam0 := mkQ (-76) 477, V_unis := [mkQ (1735) 1674, mkQ (1251) 1328] },
  { xL := mkQ (11) 80, xR := mkQ (7) 50, V1 := mkQ (91) 83, V2 := mkQ (2065) 1571, W2 := mkQ (2183) 1629, lam0 := mkQ (-197) 1254, V_unis := [mkQ (2026) 1961, mkQ (1145) 1216] }
]

private theorem ok1A_5_3 : checkBoxes siv1A (mkQ (3) 25) (mkQ (7) 50) boxes1A_5_3 = true := rfl

private theorem cov1A_5_3 : ∀ x ∈ Set.Icc ((mkQ (3) 25 : ℚ) : ℝ) ((mkQ (7) 50 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_5_3]) (siv1A_eq ▸ ok1A_5_3)

private def boxes1A_5_4 : List BoxCert := [
  { xL := mkQ (7) 50, xR := mkQ (57) 400, V1 := mkQ (1489) 1358, V2 := mkQ (1849) 1410, W2 := mkQ (2472) 1849, lam0 := mkQ (-278) 1795, V_unis := [mkQ (1739) 1689, mkQ (547) 581] },
  { xL := mkQ (57) 400, xR := mkQ (29) 200, V1 := mkQ (1238) 1129, V2 := mkQ (505) 386, W2 := mkQ (2010) 1507, lam0 := mkQ (-31) 203, V_unis := [mkQ (1905) 1856, mkQ (1475) 1567] },
  { xL := mkQ (29) 200, xR := mkQ (59) 400, V1 := mkQ (715) 652, V2 := mkQ (1672) 1281, W2 := mkQ (2431) 1827, lam0 := mkQ (-153) 1016, V_unis := [mkQ (44) 43, mkQ (690) 733] },
  { xL := mkQ (59) 400, xR := mkQ (3) 20, V1 := mkQ (1032) 941, V2 := mkQ (2439) 1873, W2 := mkQ (2643) 1991, lam0 := mkQ (-271) 1825, V_unis := [mkQ (1719) 1685, mkQ (690) 733] },
  { xL := mkQ (3) 20, xR := mkQ (61) 400, V1 := mkQ (2187) 1994, V2 := mkQ (482) 371, W2 := mkQ (2213) 1671, lam0 := mkQ (-286) 1953, V_unis := [mkQ (2025) 1991, mkQ (1475) 1567] },
  { xL := mkQ (61) 400, xR := mkQ (31) 200, V1 := mkQ (385) 351, V2 := mkQ (1886) 1455, W2 := mkQ (366) 277, lam0 := mkQ (-252) 1745, V_unis := [mkQ (1649) 1626, mkQ (949) 1008] },
  { xL := mkQ (31) 200, xR := mkQ (63) 400, V1 := mkQ (2048) 1867, V2 := mkQ (1755) 1357, W2 := mkQ (1570) 1191, lam0 := mkQ (-146) 1025, V_unis := [mkQ (1346) 1331, mkQ (1327) 1409] },
  { xL := mkQ (63) 400, xR := mkQ (4) 25, V1 := mkQ (1255) 1144, V2 := mkQ (40) 31, W2 := mkQ (1932) 1469, lam0 := mkQ (-185) 1317, V_unis := [mkQ (959) 951, mkQ (1251) 1328] }
]

private theorem ok1A_5_4 : checkBoxes siv1A (mkQ (7) 50) (mkQ (4) 25) boxes1A_5_4 = true := rfl

private theorem cov1A_5_4 : ∀ x ∈ Set.Icc ((mkQ (7) 50 : ℚ) : ℝ) ((mkQ (4) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_5_4]) (siv1A_eq ▸ ok1A_5_4)

private def boxes1A_5_5 : List BoxCert := [
  { xL := mkQ (4) 25, xR := mkQ (13) 80, V1 := mkQ (2011) 1833, V2 := mkQ (1411) 1096, W2 := mkQ (1215) 926, lam0 := mkQ (-217) 1566, V_unis := [mkQ (1387) 1379, mkQ (1701) 1805] },
  { xL := mkQ (13) 80, xR := mkQ (33) 200, V1 := mkQ (937) 854, V2 := mkQ (1720) 1339, W2 := mkQ (2575) 1967, lam0 := mkQ (-177) 1295, V_unis := [mkQ (1981) 1975, mkQ (776) 823] },
  { xL := mkQ (33) 200, xR := mkQ (67) 400, V1 := mkQ (1568) 1429, V2 := mkQ (860) 671, W2 := mkQ (879) 673, lam0 := mkQ (-211) 1565, V_unis := [mkQ (2001) 2000, mkQ (1478) 1567] },
  { xL := mkQ (67) 400, xR := mkQ (17) 100, V1 := mkQ (1533) 1397, V2 := mkQ (2472) 1933, W2 := mkQ (2171) 1666, lam0 := mkQ (-264) 1985, V_unis := [mkQ (474) 475, mkQ (1525) 1616] },
  { xL := mkQ (17) 100, xR := mkQ (69) 400, V1 := mkQ (1881) 1714, V2 := mkQ (809) 634, W2 := mkQ (1867) 1436, lam0 := mkQ (-177) 1349, V_unis := [mkQ (1939) 1948, mkQ (1389) 1471] },
  { xL := mkQ (69) 400, xR := mkQ (7) 40, V1 := mkQ (574) 523, V2 := mkQ (1799) 1413, W2 := mkQ (2523) 1945, lam0 := mkQ (-73) 564, V_unis := [mkQ (708) 713, mkQ (668) 707] },
  { xL := mkQ (7) 40, xR := mkQ (71) 400, V1 := mkQ (776) 707, V2 := mkQ (1198) 943, W2 := mkQ (541) 418, lam0 := mkQ (-95) 744, V_unis := [mkQ (1375) 1388, mkQ (1629) 1723] }
]

private theorem ok1A_5_5 : checkBoxes siv1A (mkQ (4) 25) (mkQ (71) 400) boxes1A_5_5 = true := rfl

private theorem cov1A_5_5 : ∀ x ∈ Set.Icc ((mkQ (4) 25 : ℚ) : ℝ) ((mkQ (71) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_5_5]) (siv1A_eq ▸ ok1A_5_5)

theorem cert1A_chunk5_covers : ∀ x ∈ Set.Icc ((mkQ (67) 800 : ℚ) : ℝ) ((mkQ (71) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_5_1) cov1A_5_2) cov1A_5_3) cov1A_5_4) cov1A_5_5

end VPlusTetra
