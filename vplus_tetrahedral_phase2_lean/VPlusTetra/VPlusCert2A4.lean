/-
VPlusTetra.VPlusCert2A4
=======================
Certificate `combined_pure1pool` — Region 2 chunk 4/6 (44 boxes: [59/400, 31/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2A_4_1 : List BoxCert := [
  { xL := mkQ (59) 400, xR := mkQ (3) 20, V1 := mkQ (1906) 1729, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2519) 1918, mkQ (1719) 1685, mkQ (1807) 1920] },
  { xL := mkQ (3) 20, xR := mkQ (61) 400, V1 := mkQ (1571) 1425, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1229) 938, mkQ (2025) 1991, mkQ (1475) 1567] },
  { xL := mkQ (61) 400, xR := mkQ (31) 200, V1 := mkQ (1215) 1102, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1621) 1240, mkQ (1649) 1626, mkQ (949) 1008] },
  { xL := mkQ (31) 200, xR := mkQ (63) 400, V1 := mkQ (462) 419, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1543) 1183, mkQ (1346) 1331, mkQ (1327) 1409] },
  { xL := mkQ (63) 400, xR := mkQ (4) 25, V1 := mkQ (773) 701, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2021) 1553, mkQ (1066) 1057, mkQ (1251) 1328] },
  { xL := mkQ (4) 25, xR := mkQ (13) 80, V1 := mkQ (1223) 1109, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1323) 1019, mkQ (1387) 1379, mkQ (1701) 1805] },
  { xL := mkQ (13) 80, xR := mkQ (33) 200, V1 := mkQ (268) 243, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2347) 1812, mkQ (1981) 1975, mkQ (791) 839] },
  { xL := mkQ (33) 200, xR := mkQ (67) 400, V1 := mkQ (2046) 1855, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2263) 1751, mkQ (2001) 2000, mkQ (1478) 1567] },
  { xL := mkQ (67) 400, xR := mkQ (17) 100, V1 := mkQ (1338) 1213, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2561) 1986, mkQ (474) 475, mkQ (1525) 1616] },
  { xL := mkQ (17) 100, xR := mkQ (69) 400, V1 := mkQ (1337) 1212, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (992) 771, mkQ (1939) 1948, mkQ (1389) 1471] }
]

private theorem ok2A_4_1 : checkBoxes siv2A (mkQ (59) 400) (mkQ (69) 400) boxes2A_4_1 = true := rfl

private theorem cov2A_4_1 : ∀ x ∈ Set.Icc ((mkQ (59) 400 : ℚ) : ℝ) ((mkQ (69) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_4_1]) (siv2A_eq ▸ ok2A_4_1)

private def boxes2A_4_2 : List BoxCert := [
  { xL := mkQ (69) 400, xR := mkQ (7) 40, V1 := mkQ (1507) 1366, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1326) 1033, mkQ (708) 713, mkQ (668) 707] },
  { xL := mkQ (7) 40, xR := mkQ (71) 400, V1 := mkQ (267) 242, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1359) 1061, mkQ (1375) 1388, mkQ (1629) 1723] },
  { xL := mkQ (71) 400, xR := mkQ (9) 50, V1 := mkQ (2017) 1828, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2353) 1841, mkQ (1845) 1867, mkQ (491) 519] },
  { xL := mkQ (9) 50, xR := mkQ (73) 400, V1 := mkQ (1301) 1179, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1121) 879, mkQ (1626) 1649, mkQ (89) 94] },
  { xL := mkQ (73) 400, xR := mkQ (37) 200, V1 := mkQ (991) 898, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (285) 224, mkQ (851) 865, mkQ (847) 894] },
  { xL := mkQ (37) 200, xR := mkQ (3) 16, V1 := mkQ (756) 685, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (805) 634, mkQ (1882) 1917, mkQ (786) 829] },
  { xL := mkQ (3) 16, xR := mkQ (19) 100, V1 := mkQ (266) 241, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1927) 1521, mkQ (48) 49, mkQ (743) 783] },
  { xL := mkQ (19) 100, xR := mkQ (77) 400, V1 := mkQ (1733) 1570, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2001) 1583, mkQ (1524) 1559, mkQ (1646) 1733] },
  { xL := mkQ (77) 400, xR := mkQ (39) 200, V1 := mkQ (1243) 1126, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2177) 1726, mkQ (1925) 1973, mkQ (1133) 1192] },
  { xL := mkQ (39) 200, xR := mkQ (79) 400, V1 := mkQ (1603) 1452, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2516) 1999, mkQ (1374) 1411, mkQ (1820) 1913] }
]

private theorem ok2A_4_2 : checkBoxes siv2A (mkQ (69) 400) (mkQ (79) 400) boxes2A_4_2 = true := rfl

private theorem cov2A_4_2 : ∀ x ∈ Set.Icc ((mkQ (69) 400 : ℚ) : ℝ) ((mkQ (79) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_4_2]) (siv2A_eq ▸ ok2A_4_2)

private def boxes2A_4_3 : List BoxCert := [
  { xL := mkQ (79) 400, xR := mkQ (1) 5, V1 := mkQ (1867) 1691, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1609) 1281, mkQ (932) 959, mkQ (279) 293] },
  { xL := mkQ (1) 5, xR := mkQ (81) 400, V1 := mkQ (53) 48, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (480) 383, mkQ (1903) 1962, mkQ (569) 597] },
  { xL := mkQ (81) 400, xR := mkQ (41) 200, V1 := mkQ (1843) 1669, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2440) 1951, mkQ (1069) 1104, mkQ (1409) 1477] },
  { xL := mkQ (41) 200, xR := mkQ (21) 100, V1 := mkQ (529) 479, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1097) 880, mkQ (1737) 1799, mkQ (1191) 1247] },
  { xL := mkQ (21) 100, xR := mkQ (43) 200, V1 := mkQ (412) 373, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1250) 1007, mkQ (435) 452, mkQ (89) 93] },
  { xL := mkQ (43) 200, xR := mkQ (11) 50, V1 := mkQ (1097) 993, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (602) 487, mkQ (916) 955, mkQ (789) 823] },
  { xL := mkQ (11) 50, xR := mkQ (9) 40, V1 := mkQ (1801) 1630, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2249) 1827, mkQ (1601) 1674, mkQ (1361) 1417] },
  { xL := mkQ (9) 40, xR := mkQ (23) 100, V1 := mkQ (1935) 1751, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2078) 1695, mkQ (349) 366, mkQ (1807) 1878] },
  { xL := mkQ (23) 100, xR := mkQ (47) 200, V1 := mkQ (21) 19, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2179) 1785, mkQ (1007) 1059, mkQ (1553) 1611] },
  { xL := mkQ (47) 200, xR := mkQ (6) 25, V1 := mkQ (1688) 1527, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1499) 1233, mkQ (1124) 1185, mkQ (310) 321] }
]

private theorem ok2A_4_3 : checkBoxes siv2A (mkQ (79) 400) (mkQ (6) 25) boxes2A_4_3 = true := rfl

private theorem cov2A_4_3 : ∀ x ∈ Set.Icc ((mkQ (79) 400 : ℚ) : ℝ) ((mkQ (6) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_4_3]) (siv2A_eq ▸ ok2A_4_3)

private def boxes2A_4_4 : List BoxCert := [
  { xL := mkQ (6) 25, xR := mkQ (49) 200, V1 := mkQ (2167) 1960, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (649) 536, mkQ (896) 947, mkQ (1452) 1501] },
  { xL := mkQ (49) 200, xR := mkQ (1) 4, V1 := mkQ (554) 501, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2218) 1839, mkQ (473) 501, mkQ (1815) 1873] },
  { xL := mkQ (1) 4, xR := mkQ (51) 200, V1 := mkQ (1242) 1123, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1857) 1546, mkQ (1251) 1328, mkQ (1061) 1093] },
  { xL := mkQ (51) 200, xR := mkQ (13) 50, V1 := mkQ (198) 179, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (317) 265, mkQ (110) 117, mkQ (35) 36] },
  { xL := mkQ (13) 50, xR := mkQ (53) 200, V1 := mkQ (1977) 1787, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1076) 903, mkQ (869) 926, mkQ (1374) 1411] },
  { xL := mkQ (53) 200, xR := mkQ (27) 100, V1 := mkQ (1787) 1615, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1741) 1467, mkQ (237) 253, mkQ (1661) 1703] },
  { xL := mkQ (27) 100, xR := mkQ (11) 40, V1 := mkQ (1027) 928, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (707) 598, mkQ (1026) 1097, mkQ (1129) 1156] },
  { xL := mkQ (11) 40, xR := mkQ (7) 25, V1 := mkQ (1823) 1647, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1586) 1347, mkQ (1303) 1395, mkQ (760) 777] },
  { xL := mkQ (7) 25, xR := mkQ (57) 200, V1 := mkQ (1934) 1747, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1364) 1163, mkQ (903) 968, mkQ (1948) 1989] },
  { xL := mkQ (57) 200, xR := mkQ (29) 100, V1 := mkQ (1993) 1800, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2319) 1985, mkQ (109) 117, mkQ (1877) 1914] }
]

private theorem ok2A_4_4 : checkBoxes siv2A (mkQ (6) 25) (mkQ (29) 100) boxes2A_4_4 = true := rfl

private theorem cov2A_4_4 : ∀ x ∈ Set.Icc ((mkQ (6) 25 : ℚ) : ℝ) ((mkQ (29) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_4_4]) (siv2A_eq ▸ ok2A_4_4)

private def boxes2A_4_5 : List BoxCert := [
  { xL := mkQ (29) 100, xR := mkQ (59) 200, V1 := mkQ (1825) 1648, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1563) 1343, mkQ (429) 461, mkQ (1555) 1584] },
  { xL := mkQ (59) 200, xR := mkQ (3) 10, V1 := mkQ (2059) 1859, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (938) 809, mkQ (1469) 1580, mkQ (1271) 1293] },
  { xL := mkQ (3) 10, xR := mkQ (61) 200, V1 := mkQ (1840) 1661, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1081) 936, mkQ (131) 141, mkQ (306) 311] },
  { xL := mkQ (61) 200, xR := mkQ (31) 100, V1 := mkQ (1129) 1019, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2270) 1973, mkQ (803) 865, mkQ (1128) 1145] }
]

private theorem ok2A_4_5 : checkBoxes siv2A (mkQ (29) 100) (mkQ (31) 100) boxes2A_4_5 = true := rfl

private theorem cov2A_4_5 : ∀ x ∈ Set.Icc ((mkQ (29) 100 : ℚ) : ℝ) ((mkQ (31) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_4_5]) (siv2A_eq ▸ ok2A_4_5)

theorem cert2A_chunk4_covers : ∀ x ∈ Set.Icc ((mkQ (59) 400 : ℚ) : ℝ) ((mkQ (31) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2A_4_1) cov2A_4_2) cov2A_4_3) cov2A_4_4) cov2A_4_5

end VPlusTetra
