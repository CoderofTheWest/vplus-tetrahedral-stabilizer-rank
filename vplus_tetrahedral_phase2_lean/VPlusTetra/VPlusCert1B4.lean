/-
VPlusTetra.VPlusCert1B4
=======================
Certificate `standalone_rs_primary` — Region 2 chunk 4/6 (46 boxes: [7/80, 81/400]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1B_4_1 : List BoxCert := [
  { xL := mkQ (7) 80, xR := mkQ (9) 100, V1 := mkQ (467) 429, V2 := mkQ (1182) 851, W2 := mkQ (1495) 1056, lam0 := mkQ (-327) 1531, V_unis := [mkQ (1493) 1371, mkQ (1036) 1081] },
  { xL := mkQ (9) 100, xR := mkQ (37) 400, V1 := mkQ (307) 282, V2 := mkQ (2708) 1955, W2 := mkQ (1837) 1301, lam0 := mkQ (-62) 295, V_unis := [mkQ (13) 12, mkQ (1455) 1522] },
  { xL := mkQ (37) 400, xR := mkQ (19) 200, V1 := mkQ (1497) 1375, V2 := mkQ (134) 97, W2 := mkQ (576) 409, lam0 := mkQ (-339) 1639, V_unis := [mkQ (2003) 1858, mkQ (1836) 1925] },
  { xL := mkQ (19) 200, xR := mkQ (39) 400, V1 := mkQ (1925) 1768, V2 := mkQ (1791) 1300, W2 := mkQ (1628) 1159, lam0 := mkQ (-297) 1459, V_unis := [mkQ (869) 810, mkQ (1522) 1599] },
  { xL := mkQ (39) 400, xR := mkQ (1) 10, V1 := mkQ (2046) 1879, V2 := mkQ (2612) 1901, W2 := mkQ (1296) 925, lam0 := mkQ (-221) 1103, V_unis := [mkQ (63) 59, mkQ (1276) 1343] },
  { xL := mkQ (1) 10, xR := mkQ (41) 400, V1 := mkQ (1922) 1765, V2 := mkQ (37) 27, W2 := mkQ (2732) 1955, lam0 := mkQ (-72) 365, V_unis := [mkQ (2042) 1921, mkQ (979) 1032] },
  { xL := mkQ (41) 400, xR := mkQ (21) 200, V1 := mkQ (526) 483, V2 := mkQ (395) 289, W2 := mkQ (2647) 1899, lam0 := mkQ (-47) 242, V_unis := [mkQ (91) 86, mkQ (1331) 1405] },
  { xL := mkQ (21) 200, xR := mkQ (43) 400, V1 := mkQ (1699) 1560, V2 := mkQ (2417) 1773, W2 := mkQ (1756) 1263, lam0 := mkQ (-380) 1987, V_unis := [mkQ (1553) 1474, mkQ (491) 519] }
]

private theorem ok1B_4_1 : checkBoxes siv1B (mkQ (7) 80) (mkQ (43) 400) boxes1B_4_1 = true := rfl

private theorem cov1B_4_1 : ∀ x ∈ Set.Icc ((mkQ (7) 80 : ℚ) : ℝ) ((mkQ (43) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_4_1]) (siv1B_eq ▸ ok1B_4_1)

private def boxes1B_4_2 : List BoxCert := [
  { xL := mkQ (43) 400, xR := mkQ (11) 100, V1 := mkQ (1087) 998, V2 := mkQ (2098) 1543, W2 := mkQ (2689) 1939, lam0 := mkQ (-42) 223, V_unis := [mkQ (2031) 1936, mkQ (86) 91] },
  { xL := mkQ (11) 100, xR := mkQ (9) 80, V1 := mkQ (1855) 1703, V2 := mkQ (1466) 1081, W2 := mkQ (2732) 1975, lam0 := mkQ (-363) 1957, V_unis := [mkQ (1841) 1762, mkQ (1389) 1471] },
  { xL := mkQ (9) 80, xR := mkQ (23) 200, V1 := mkQ (439) 403, V2 := mkQ (1281) 947, W2 := mkQ (683) 495, lam0 := mkQ (-93) 509, V_unis := [mkQ (1641) 1577, mkQ (701) 743] },
  { xL := mkQ (23) 200, xR := mkQ (47) 400, V1 := mkQ (2108) 1935, V2 := mkQ (1047) 776, W2 := mkQ (2381) 1730, lam0 := mkQ (-358) 1989, V_unis := [mkQ (1735) 1674, mkQ (776) 823] },
  { xL := mkQ (47) 400, xR := mkQ (3) 25, V1 := mkQ (1595) 1464, V2 := mkQ (755) 561, W2 := mkQ (1388) 1011, lam0 := mkQ (-347) 1957, V_unis := [mkQ (1331) 1289, mkQ (1701) 1805] },
  { xL := mkQ (3) 25, xR := mkQ (49) 400, V1 := mkQ (2129) 1954, V2 := mkQ (1325) 987, W2 := mkQ (1175) 858, lam0 := mkQ (-257) 1471, V_unis := [mkQ (179) 174, mkQ (1251) 1328] },
  { xL := mkQ (49) 400, xR := mkQ (1) 8, V1 := mkQ (1009) 926, V2 := mkQ (2539) 1896, W2 := mkQ (2045) 1497, lam0 := mkQ (-47) 273, V_unis := [mkQ (1973) 1925, mkQ (1327) 1409] },
  { xL := mkQ (1) 8, xR := mkQ (51) 400, V1 := mkQ (413) 379, V2 := mkQ (1973) 1477, W2 := mkQ (1394) 1023, lam0 := mkQ (-311) 1833, V_unis := [mkQ (1865) 1826, mkQ (1033) 1097] }
]

private theorem ok1B_4_2 : checkBoxes siv1B (mkQ (43) 400) (mkQ (51) 400) boxes1B_4_2 = true := rfl

private theorem cov1B_4_2 : ∀ x ∈ Set.Icc ((mkQ (43) 400 : ℚ) : ℝ) ((mkQ (51) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_4_2]) (siv1B_eq ▸ ok1B_4_2)

private def boxes1B_4_3 : List BoxCert := [
  { xL := mkQ (51) 400, xR := mkQ (13) 100, V1 := mkQ (1323) 1214, V2 := mkQ (2072) 1555, W2 := mkQ (2546) 1873, lam0 := mkQ (-317) 1896, V_unis := [mkQ (1657) 1628, mkQ (1033) 1097] },
  { xL := mkQ (13) 100, xR := mkQ (53) 400, V1 := mkQ (473) 434, V2 := mkQ (1724) 1297, W2 := mkQ (2053) 1514, lam0 := mkQ (-160) 971, V_unis := [mkQ (209) 206, mkQ (1145) 1216] },
  { xL := mkQ (53) 400, xR := mkQ (27) 200, V1 := mkQ (1939) 1779, V2 := mkQ (301) 227, W2 := mkQ (326) 241, lam0 := mkQ (-274) 1687, V_unis := [mkQ (1346) 1331, mkQ (1327) 1409] },
  { xL := mkQ (27) 200, xR := mkQ (11) 80, V1 := mkQ (1441) 1322, V2 := mkQ (2463) 1862, W2 := mkQ (2244) 1663, lam0 := mkQ (-57) 356, V_unis := [mkQ (1891) 1876, mkQ (1251) 1328] },
  { xL := mkQ (11) 80, xR := mkQ (7) 50, V1 := mkQ (121) 111, V2 := mkQ (128) 97, W2 := mkQ (1754) 1303, lam0 := mkQ (-125) 792, V_unis := [mkQ (1411) 1404, mkQ (1701) 1805] },
  { xL := mkQ (7) 50, xR := mkQ (57) 400, V1 := mkQ (1874) 1719, V2 := mkQ (2342) 1779, W2 := mkQ (944) 703, lam0 := mkQ (-47) 302, V_unis := [mkQ (1093) 1091, mkQ (791) 839] },
  { xL := mkQ (57) 400, xR := mkQ (29) 200, V1 := mkQ (1643) 1507, V2 := mkQ (2121) 1615, W2 := mkQ (2623) 1958, lam0 := mkQ (-301) 1962, V_unis := [mkQ (933) 934, mkQ (1478) 1567] },
  { xL := mkQ (29) 200, xR := mkQ (59) 400, V1 := mkQ (169) 155, V2 := mkQ (2530) 1931, W2 := mkQ (2189) 1638, lam0 := mkQ (-249) 1646, V_unis := [mkQ (1816) 1823, mkQ (1525) 1616] }
]

private theorem ok1B_4_3 : checkBoxes siv1B (mkQ (51) 400) (mkQ (59) 400) boxes1B_4_3 = true := rfl

private theorem cov1B_4_3 : ∀ x ∈ Set.Icc ((mkQ (51) 400 : ℚ) : ℝ) ((mkQ (59) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_4_3]) (siv1B_eq ▸ ok1B_4_3)

private def boxes1B_4_4 : List BoxCert := [
  { xL := mkQ (59) 400, xR := mkQ (3) 20, V1 := mkQ (1556) 1427, V2 := mkQ (1630) 1247, W2 := mkQ (2665) 1999, lam0 := mkQ (-118) 791, V_unis := [mkQ (743) 748, mkQ (1389) 1471] },
  { xL := mkQ (3) 20, xR := mkQ (61) 400, V1 := mkQ (229) 210, V2 := mkQ (2423) 1858, W2 := mkQ (133) 100, lam0 := mkQ (-94) 639, V_unis := [mkQ (1497) 1511, mkQ (668) 707] },
  { xL := mkQ (61) 400, xR := mkQ (31) 200, V1 := mkQ (1397) 1281, V2 := mkQ (2442) 1877, W2 := mkQ (548) 413, lam0 := mkQ (-256) 1765, V_unis := [mkQ (1071) 1084, mkQ (469) 496] },
  { xL := mkQ (31) 200, xR := mkQ (63) 400, V1 := mkQ (1071) 982, V2 := mkQ (2304) 1775, W2 := mkQ (1329) 1004, lam0 := mkQ (-201) 1405, V_unis := [mkQ (750) 761, mkQ (1305) 1379] },
  { xL := mkQ (63) 400, xR := mkQ (4) 25, V1 := mkQ (1984) 1819, V2 := mkQ (2445) 1888, W2 := mkQ (1141) 864, lam0 := mkQ (-261) 1850, V_unis := [mkQ (1453) 1478, mkQ (1733) 1830] },
  { xL := mkQ (4) 25, xR := mkQ (13) 80, V1 := mkQ (1622) 1487, V2 := mkQ (2513) 1945, W2 := mkQ (1888) 1433, lam0 := mkQ (-16) 115, V_unis := [mkQ (1537) 1567, mkQ (999) 1054] },
  { xL := mkQ (13) 80, xR := mkQ (33) 200, V1 := mkQ (2173) 1992, V2 := mkQ (2546) 1975, W2 := mkQ (1434) 1091, lam0 := mkQ (-7) 51, V_unis := [mkQ (318) 325, mkQ (979) 1032] },
  { xL := mkQ (33) 200, xR := mkQ (67) 400, V1 := mkQ (2171) 1990, V2 := mkQ (827) 643, W2 := mkQ (1352) 1031, lam0 := mkQ (-129) 953, V_unis := [mkQ (1773) 1816, mkQ (546) 575] }
]

private theorem ok1B_4_4 : checkBoxes siv1B (mkQ (59) 400) (mkQ (67) 400) boxes1B_4_4 = true := rfl

private theorem cov1B_4_4 : ∀ x ∈ Set.Icc ((mkQ (59) 400 : ℚ) : ℝ) ((mkQ (67) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_4_4]) (siv1B_eq ▸ ok1B_4_4)

private def boxes1B_4_5 : List BoxCert := [
  { xL := mkQ (67) 400, xR := mkQ (17) 100, V1 := mkQ (1786) 1637, V2 := mkQ (2537) 1977, W2 := mkQ (1969) 1505, lam0 := mkQ (-241) 1805, V_unis := [mkQ (1918) 1969, mkQ (1858) 1955] },
  { xL := mkQ (17) 100, xR := mkQ (69) 400, V1 := mkQ (2096) 1921, V2 := mkQ (1000) 781, W2 := mkQ (124) 95, lam0 := mkQ (-49) 372, V_unis := [mkQ (174) 179, mkQ (1891) 1988] },
  { xL := mkQ (69) 400, xR := mkQ (7) 40, V1 := mkQ (371) 340, V2 := mkQ (2251) 1762, W2 := mkQ (2499) 1919, lam0 := mkQ (-191) 1470, V_unis := [mkQ (1903) 1962, mkQ (1294) 1359] },
  { xL := mkQ (7) 40, xR := mkQ (71) 400, V1 := mkQ (287) 263, V2 := mkQ (761) 597, W2 := mkQ (1333) 1026, lam0 := mkQ (-251) 1958, V_unis := [mkQ (1852) 1913, mkQ (591) 620] },
  { xL := mkQ (71) 400, xR := mkQ (9) 50, V1 := mkQ (1637) 1500, V2 := mkQ (1904) 1497, W2 := mkQ (792) 611, lam0 := mkQ (-173) 1368, V_unis := [mkQ (1743) 1804, mkQ (1247) 1307] },
  { xL := mkQ (9) 50, xR := mkQ (73) 400, V1 := mkQ (2173) 1991, V2 := mkQ (1816) 1431, W2 := mkQ (2474) 1913, lam0 := mkQ (-191) 1531, V_unis := [mkQ (1162) 1205, mkQ (1191) 1247] },
  { xL := mkQ (73) 400, xR := mkQ (37) 200, V1 := mkQ (1706) 1563, V2 := mkQ (2240) 1769, W2 := mkQ (2209) 1712, lam0 := mkQ (-8) 65, V_unis := [mkQ (1107) 1150, mkQ (1677) 1754] },
  { xL := mkQ (37) 200, xR := mkQ (3) 16, V1 := mkQ (1955) 1791, V2 := mkQ (398) 315, W2 := mkQ (1205) 936, lam0 := mkQ (-161) 1326, V_unis := [mkQ (172) 179, mkQ (1762) 1841] }
]

private theorem ok1B_4_5 : checkBoxes siv1B (mkQ (67) 400) (mkQ (3) 16) boxes1B_4_5 = true := rfl

private theorem cov1B_4_5 : ∀ x ∈ Set.Icc ((mkQ (67) 400 : ℚ) : ℝ) ((mkQ (3) 16 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_4_5]) (siv1B_eq ▸ ok1B_4_5)

private def boxes1B_4_6 : List BoxCert := [
  { xL := mkQ (3) 16, xR := mkQ (19) 100, V1 := mkQ (1477) 1353, V2 := mkQ (440) 349, W2 := mkQ (2524) 1965, lam0 := mkQ (-204) 1703, V_unis := [mkQ (1411) 1471, mkQ (1231) 1285] },
  { xL := mkQ (19) 100, xR := mkQ (77) 400, V1 := mkQ (607) 556, V2 := mkQ (1297) 1031, W2 := mkQ (355) 277, lam0 := mkQ (-145) 1227, V_unis := [mkQ (1377) 1438, mkQ (117) 122] },
  { xL := mkQ (77) 400, xR := mkQ (39) 200, V1 := mkQ (1439) 1318, V2 := mkQ (59) 47, W2 := mkQ (78) 61, lam0 := mkQ (-33) 283, V_unis := [mkQ (1455) 1522, mkQ (1919) 1999] },
  { xL := mkQ (39) 200, xR := mkQ (79) 400, V1 := mkQ (915) 838, V2 := mkQ (2048) 1635, W2 := mkQ (2535) 1987, lam0 := mkQ (-172) 1495, V_unis := [mkQ (1070) 1121, mkQ (1577) 1641] },
  { xL := mkQ (79) 400, xR := mkQ (1) 5, V1 := mkQ (1223) 1120, V2 := mkQ (5) 4, W2 := mkQ (2346) 1843, lam0 := mkQ (-83) 731, V_unis := [mkQ (1603) 1682, mkQ (177) 184] },
  { xL := mkQ (1) 5, xR := mkQ (81) 400, V1 := mkQ (700) 641, V2 := mkQ (2255) 1808, W2 := mkQ (2083) 1640, lam0 := mkQ (-187) 1670, V_unis := [mkQ (532) 559, mkQ (1925) 1999] }
]

private theorem ok1B_4_6 : checkBoxes siv1B (mkQ (3) 16) (mkQ (81) 400) boxes1B_4_6 = true := rfl

private theorem cov1B_4_6 : ∀ x ∈ Set.Icc ((mkQ (3) 16 : ℚ) : ℝ) ((mkQ (81) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_4_6]) (siv1B_eq ▸ ok1B_4_6)

theorem cert1B_chunk4_covers : ∀ x ∈ Set.Icc ((mkQ (7) 80 : ℚ) : ℝ) ((mkQ (81) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1B_4_1) cov1B_4_2) cov1B_4_3) cov1B_4_4) cov1B_4_5) cov1B_4_6

end VPlusTetra
