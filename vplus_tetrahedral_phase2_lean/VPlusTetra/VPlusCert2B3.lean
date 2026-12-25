/-
VPlusTetra.VPlusCert2B3
=======================
Certificate `standalone_pure1pool` — Region 2 chunk 3/5 (49 boxes: [1/16, 43/200]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2B_3_1 : List BoxCert := [
  { xL := mkQ (1) 16, xR := mkQ (13) 200, V1 := mkQ (2126) 1931, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2857) 1984, mkQ (1076) 903, mkQ (1267) 1245] },
  { xL := mkQ (13) 200, xR := mkQ (27) 400, V1 := mkQ (1547) 1405, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (481) 335, mkQ (1933) 1633, mkQ (699) 691] },
  { xL := mkQ (27) 400, xR := mkQ (7) 100, V1 := mkQ (1339) 1216, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (471) 329, mkQ (1095) 931, mkQ (1387) 1379] },
  { xL := mkQ (7) 100, xR := mkQ (29) 400, V1 := mkQ (446) 405, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (671) 470, mkQ (1281) 1096, mkQ (2001) 2000] },
  { xL := mkQ (29) 400, xR := mkQ (3) 40, V1 := mkQ (1587) 1441, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (541) 380, mkQ (2019) 1738, mkQ (216) 217] },
  { xL := mkQ (3) 40, xR := mkQ (31) 400, V1 := mkQ (1021) 927, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1756) 1237, mkQ (2230) 1931, mkQ (1375) 1388] },
  { xL := mkQ (31) 400, xR := mkQ (2) 25, V1 := mkQ (2149) 1951, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2694) 1903, mkQ (2286) 1991, mkQ (997) 1011] },
  { xL := mkQ (2) 25, xR := mkQ (33) 400, V1 := mkQ (1193) 1083, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2026) 1435, mkQ (298) 261, mkQ (1694) 1725] },
  { xL := mkQ (33) 400, xR := mkQ (17) 200, V1 := mkQ (466) 423, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1515) 1076, mkQ (2247) 1979, mkQ (1523) 1557] },
  { xL := mkQ (17) 200, xR := mkQ (7) 80, V1 := mkQ (1711) 1553, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1838) 1309, mkQ (934) 827, mkQ (1765) 1811] }
]

private theorem ok2B_3_1 : checkBoxes siv2B (mkQ (1) 16) (mkQ (7) 80) boxes2B_3_1 = true := rfl

private theorem cov2B_3_1 : ∀ x ∈ Set.Icc ((mkQ (1) 16 : ℚ) : ℝ) ((mkQ (7) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_3_1]) (siv2B_eq ▸ ok2B_3_1)

private def boxes2B_3_2 : List BoxCert := [
  { xL := mkQ (7) 80, xR := mkQ (9) 100, V1 := mkQ (1753) 1591, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1161) 829, mkQ (1520) 1353, mkQ (1689) 1739] },
  { xL := mkQ (9) 100, xR := mkQ (37) 400, V1 := mkQ (1849) 1678, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1123) 804, mkQ (1803) 1613, mkQ (1305) 1348] },
  { xL := mkQ (37) 400, xR := mkQ (19) 200, V1 := mkQ (1826) 1657, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (397) 285, mkQ (1814) 1631, mkQ (749) 776] },
  { xL := mkQ (19) 200, xR := mkQ (39) 400, V1 := mkQ (637) 578, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2399) 1727, mkQ (2097) 1895, mkQ (898) 933] },
  { xL := mkQ (39) 400, xR := mkQ (1) 10, V1 := mkQ (561) 509, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1333) 962, mkQ (901) 818, mkQ (1919) 1999] },
  { xL := mkQ (1) 10, xR := mkQ (41) 400, V1 := mkQ (1865) 1692, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1643) 1189, mkQ (501) 457, mkQ (1429) 1492] },
  { xL := mkQ (41) 400, xR := mkQ (21) 200, V1 := mkQ (1939) 1759, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (583) 423, mkQ (1423) 1304, mkQ (1184) 1239] },
  { xL := mkQ (21) 200, xR := mkQ (43) 400, V1 := mkQ (2099) 1904, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2183) 1588, mkQ (1772) 1631, mkQ (1501) 1574] },
  { xL := mkQ (43) 400, xR := mkQ (11) 100, V1 := mkQ (1807) 1639, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2633) 1920, mkQ (1681) 1554, mkQ (1207) 1268] },
  { xL := mkQ (11) 100, xR := mkQ (9) 80, V1 := mkQ (1279) 1160, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (212) 155, mkQ (1397) 1297, mkQ (497) 523] }
]

private theorem ok2B_3_2 : checkBoxes siv2B (mkQ (7) 80) (mkQ (9) 80) boxes2B_3_2 = true := rfl

private theorem cov2B_3_2 : ∀ x ∈ Set.Icc ((mkQ (7) 80 : ℚ) : ℝ) ((mkQ (9) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_3_2]) (siv2B_eq ▸ ok2B_3_2)

private def boxes2B_3_3 : List BoxCert := [
  { xL := mkQ (9) 80, xR := mkQ (23) 200, V1 := mkQ (2105) 1909, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (543) 398, mkQ (636) 593, mkQ (1129) 1190] },
  { xL := mkQ (23) 200, xR := mkQ (47) 400, V1 := mkQ (440) 399, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (347) 255, mkQ (1144) 1071, mkQ (847) 894] },
  { xL := mkQ (47) 400, xR := mkQ (3) 25, V1 := mkQ (1319) 1196, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2442) 1799, mkQ (615) 578, mkQ (896) 947] },
  { xL := mkQ (3) 25, xR := mkQ (49) 400, V1 := mkQ (1318) 1195, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1281) 946, mkQ (2021) 1907, mkQ (86) 91] },
  { xL := mkQ (49) 400, xR := mkQ (1) 8, V1 := mkQ (439) 398, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1706) 1263, mkQ (2062) 1953, mkQ (1389) 1471] },
  { xL := mkQ (1) 8, xR := mkQ (51) 400, V1 := mkQ (1530) 1387, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2487) 1846, mkQ (142) 135, mkQ (1816) 1925] },
  { xL := mkQ (51) 400, xR := mkQ (13) 100, V1 := mkQ (727) 659, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2567) 1910, mkQ (175) 167, mkQ (312) 331] },
  { xL := mkQ (13) 100, xR := mkQ (53) 400, V1 := mkQ (1517) 1375, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2326) 1735, mkQ (1438) 1377, mkQ (1251) 1328] },
  { xL := mkQ (53) 400, xR := mkQ (27) 200, V1 := mkQ (427) 387, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1213) 907, mkQ (1641) 1577, mkQ (949) 1008] },
  { xL := mkQ (27) 200, xR := mkQ (11) 80, V1 := mkQ (32) 29, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2547) 1909, mkQ (1205) 1162, mkQ (1807) 1920] }
]

private theorem ok2B_3_3 : checkBoxes siv2B (mkQ (9) 80) (mkQ (11) 80) boxes2B_3_3 = true := rfl

private theorem cov2B_3_3 : ∀ x ∈ Set.Icc ((mkQ (9) 80 : ℚ) : ℝ) ((mkQ (11) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_3_3]) (siv2B_eq ▸ ok2B_3_3)

private def boxes2B_3_4 : List BoxCert := [
  { xL := mkQ (11) 80, xR := mkQ (7) 50, V1 := mkQ (1375) 1246, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2368) 1779, mkQ (1077) 1042, mkQ (1794) 1907] },
  { xL := mkQ (7) 50, xR := mkQ (57) 400, V1 := mkQ (671) 608, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1523) 1147, mkQ (1093) 1061, mkQ (1535) 1632] },
  { xL := mkQ (57) 400, xR := mkQ (29) 200, V1 := mkQ (149) 135, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1363) 1029, mkQ (1646) 1603, mkQ (805) 856] },
  { xL := mkQ (29) 200, xR := mkQ (59) 400, V1 := mkQ (553) 501, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (662) 501, mkQ (1475) 1441, mkQ (805) 856] },
  { xL := mkQ (59) 400, xR := mkQ (3) 20, V1 := mkQ (1679) 1521, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2514) 1907, mkQ (50) 49, mkQ (805) 856] },
  { xL := mkQ (3) 20, xR := mkQ (61) 400, V1 := mkQ (1030) 933, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (555) 422, mkQ (1293) 1271, mkQ (1568) 1667] },
  { xL := mkQ (61) 400, xR := mkQ (31) 200, V1 := mkQ (1825) 1653, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2619) 1996, mkQ (637) 628, mkQ (1445) 1536] },
  { xL := mkQ (31) 200, xR := mkQ (4) 25, V1 := mkQ (1346) 1219, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2139) 1636, mkQ (1519) 1504, mkQ (559) 594] },
  { xL := mkQ (4) 25, xR := mkQ (33) 200, V1 := mkQ (1799) 1629, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2021) 1553, mkQ (1119) 1114, mkQ (1327) 1409] },
  { xL := mkQ (33) 200, xR := mkQ (17) 100, V1 := mkQ (877) 794, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (57) 44, mkQ (1088) 1089, mkQ (312) 331] }
]

private theorem ok2B_3_4 : checkBoxes siv2B (mkQ (11) 80) (mkQ (17) 100) boxes2B_3_4 = true := rfl

private theorem cov2B_3_4 : ∀ x ∈ Set.Icc ((mkQ (11) 80 : ℚ) : ℝ) ((mkQ (17) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_3_4]) (siv2B_eq ▸ ok2B_3_4)

private def boxes2B_3_5 : List BoxCert := [
  { xL := mkQ (17) 100, xR := mkQ (7) 40, V1 := mkQ (2205) 1996, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2561) 1986, mkQ (1847) 1858, mkQ (1525) 1616] },
  { xL := mkQ (7) 40, xR := mkQ (9) 50, V1 := mkQ (927) 839, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2528) 1969, mkQ (645) 652, mkQ (1837) 1944] },
  { xL := mkQ (9) 50, xR := mkQ (37) 200, V1 := mkQ (873) 790, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2353) 1841, mkQ (1612) 1637, mkQ (1709) 1806] },
  { xL := mkQ (37) 200, xR := mkQ (19) 100, V1 := mkQ (2195) 1986, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (285) 224, mkQ (797) 813, mkQ (999) 1054] },
  { xL := mkQ (19) 100, xR := mkQ (39) 200, V1 := mkQ (1877) 1698, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (19) 15, mkQ (1773) 1816, mkQ (1894) 1995] },
  { xL := mkQ (39) 200, xR := mkQ (1) 5, V1 := mkQ (1047) 947, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (816) 647, mkQ (1931) 1986, mkQ (1323) 1391] },
  { xL := mkQ (1) 5, xR := mkQ (41) 200, V1 := mkQ (1934) 1749, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1493) 1189, mkQ (1888) 1949, mkQ (1795) 1884] },
  { xL := mkQ (41) 200, xR := mkQ (21) 100, V1 := mkQ (1096) 991, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1763) 1410, mkQ (889) 921, mkQ (1535) 1608] },
  { xL := mkQ (21) 100, xR := mkQ (43) 200, V1 := mkQ (2074) 1875, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (503) 404, mkQ (680) 707, mkQ (1601) 1674] }
]

private theorem ok2B_3_5 : checkBoxes siv2B (mkQ (17) 100) (mkQ (43) 200) boxes2B_3_5 = true := rfl

private theorem cov2B_3_5 : ∀ x ∈ Set.Icc ((mkQ (17) 100 : ℚ) : ℝ) ((mkQ (43) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_3_5]) (siv2B_eq ▸ ok2B_3_5)

theorem cert2B_chunk3_covers : ∀ x ∈ Set.Icc ((mkQ (1) 16 : ℚ) : ℝ) ((mkQ (43) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2B_3_1) cov2B_3_2) cov2B_3_3) cov2B_3_4) cov2B_3_5

end VPlusTetra
