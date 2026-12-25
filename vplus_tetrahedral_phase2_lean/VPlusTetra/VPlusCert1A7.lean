/-
VPlusTetra.VPlusCert1A7
=======================
Certificate `combined_rs_primary` — Region 2 chunk 7/8 (39 boxes: [31/100, 67/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_7_1 : List BoxCert := [
  { xL := mkQ (31) 100, xR := mkQ (63) 200, V1 := mkQ (2060) 1869, V2 := mkQ (293) 257, W2 := mkQ (1418) 1229, lam0 := mkQ (-115) 1937, V_unis := [mkQ (1595) 1719, mkQ (1626) 1649] },
  { xL := mkQ (63) 200, xR := mkQ (8) 25, V1 := mkQ (1443) 1309, V2 := mkQ (209) 184, W2 := mkQ (1964) 1709, lam0 := mkQ (-73) 1270, V_unis := [mkQ (1849) 1994, mkQ (76) 77] },
  { xL := mkQ (8) 25, xR := mkQ (13) 40, V1 := mkQ (1387) 1258, V2 := mkQ (2156) 1905, W2 := mkQ (1915) 1673, lam0 := mkQ (-94) 1689, V_unis := [mkQ (1193) 1287, mkQ (1627) 1647] },
  { xL := mkQ (13) 40, xR := mkQ (33) 100, V1 := mkQ (365) 331, V2 := mkQ (1131) 1003, W2 := mkQ (2042) 1791, lam0 := mkQ (-43) 799, V_unis := [mkQ (1175) 1268, mkQ (1319) 1334] },
  { xL := mkQ (33) 100, xR := mkQ (67) 200, V1 := mkQ (1790) 1623, V2 := mkQ (2219) 1975, W2 := mkQ (1247) 1098, lam0 := mkQ (-83) 1596, V_unis := [mkQ (920) 993, mkQ (659) 666] },
  { xL := mkQ (67) 200, xR := mkQ (17) 50, V1 := mkQ (1113) 1009, V2 := mkQ (431) 385, W2 := mkQ (2241) 1981, lam0 := mkQ (-11) 219, V_unis := [mkQ (516) 557, mkQ (1317) 1330] },
  { xL := mkQ (17) 50, xR := mkQ (7) 20, V1 := mkQ (694) 629, V2 := mkQ (1050) 943, W2 := mkQ (424) 377, lam0 := mkQ (-93) 1954, V_unis := [mkQ (691) 746, mkQ (1944) 1961] },
  { xL := mkQ (7) 20, xR := mkQ (9) 25, V1 := mkQ (926) 839, V2 := mkQ (1498) 1355, W2 := mkQ (1184) 1061, lam0 := mkQ (-19) 430, V_unis := [mkQ (920) 993, mkQ (1979) 1994] }
]

private theorem ok1A_7_1 : checkBoxes siv1A (mkQ (31) 100) (mkQ (9) 25) boxes1A_7_1 = true := rfl

private theorem cov1A_7_1 : ∀ x ∈ Set.Icc ((mkQ (31) 100 : ℚ) : ℝ) ((mkQ (9) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_7_1]) (siv1A_eq ▸ ok1A_7_1)

private def boxes1A_7_2 : List BoxCert := [
  { xL := mkQ (9) 25, xR := mkQ (37) 100, V1 := mkQ (1008) 913, V2 := mkQ (629) 573, W2 := mkQ (361) 326, lam0 := mkQ (-57) 1396, V_unis := [mkQ (1769) 1908, mkQ (1883) 1895] },
  { xL := mkQ (37) 100, xR := mkQ (19) 50, V1 := mkQ (1777) 1609, V2 := mkQ (1659) 1522, W2 := mkQ (1901) 1730, lam0 := mkQ (-34) 905, V_unis := [mkQ (1289) 1389, mkQ (185) 186] },
  { xL := mkQ (19) 50, xR := mkQ (39) 100, V1 := mkQ (1782) 1613, V2 := mkQ (749) 692, W2 := mkQ (1965) 1802, lam0 := mkQ (-26) 757, V_unis := [mkQ (131) 141, mkQ (216) 217] },
  { xL := mkQ (39) 100, xR := mkQ (2) 5, V1 := mkQ (925) 837, V2 := mkQ (1882) 1751, W2 := mkQ (1409) 1302, lam0 := mkQ (-12) 385, V_unis := [mkQ (467) 502, mkQ (1816) 1823] },
  { xL := mkQ (2) 5, xR := mkQ (41) 100, V1 := mkQ (2190) 1981, V2 := mkQ (1489) 1395, W2 := mkQ (2061) 1919, lam0 := mkQ (-11) 392, V_unis := [mkQ (1831) 1965, mkQ (1219) 1223] },
  { xL := mkQ (41) 100, xR := mkQ (21) 50, V1 := mkQ (1055) 954, V2 := mkQ (2085) 1967, W2 := mkQ (437) 410, lam0 := mkQ (-1) 40, V_unis := [mkQ (1303) 1396, mkQ (356) 357] },
  { xL := mkQ (21) 50, xR := mkQ (43) 100, V1 := mkQ (656) 593, V2 := mkQ (939) 892, W2 := mkQ (1609) 1521, lam0 := mkQ (-37) 1685, V_unis := [mkQ (1026) 1097, mkQ (442) 443] },
  { xL := mkQ (43) 100, xR := mkQ (11) 25, V1 := mkQ (519) 469, V2 := mkQ (23) 22, W2 := mkQ (1409) 1342, lam0 := mkQ (-17) 897, V_unis := [mkQ (1687) 1800, mkQ (1091) 1093] }
]

private theorem ok1A_7_2 : checkBoxes siv1A (mkQ (9) 25) (mkQ (11) 25) boxes1A_7_2 = true := rfl

private theorem cov1A_7_2 : ∀ x ∈ Set.Icc ((mkQ (9) 25 : ℚ) : ℝ) ((mkQ (11) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_7_2]) (siv1A_eq ▸ ok1A_7_2)

private def boxes1A_7_3 : List BoxCert := [
  { xL := mkQ (11) 25, xR := mkQ (9) 20, V1 := mkQ (1728) 1561, V2 := mkQ (1463) 1409, W2 := mkQ (1908) 1831, lam0 := mkQ (-31) 1937, V_unis := [mkQ (543) 578, mkQ (1181) 1183] },
  { xL := mkQ (9) 20, xR := mkQ (23) 50, V1 := mkQ (1475) 1332, V2 := mkQ (529) 513, W2 := mkQ (1479) 1430, lam0 := mkQ (-10) 767, V_unis := [mkQ (1033) 1097, mkQ (1495) 1497] },
  { xL := mkQ (23) 50, xR := mkQ (47) 100, V1 := mkQ (2077) 1875, V2 := mkQ (1229) 1200, W2 := mkQ (1431) 1394, lam0 := mkQ (-16) 1581, V_unis := [mkQ (941) 997, mkQ (933) 934] },
  { xL := mkQ (47) 100, xR := mkQ (12) 25, V1 := mkQ (41) 37, V2 := mkQ (1477) 1452, W2 := mkQ (1997) 1960, lam0 := mkQ (-10) 1383, V_unis := [mkQ (1305) 1379, mkQ (1088) 1089] },
  { xL := mkQ (12) 25, xR := mkQ (49) 100, V1 := mkQ (2023) 1825, V2 := mkQ (1669) 1652, W2 := mkQ (448) 443, lam0 := mkQ (-8) 1847, V_unis := [mkQ (979) 1032, mkQ (1372) 1373] },
  { xL := mkQ (49) 100, xR := mkQ (1) 2, V1 := mkQ (2149) 1938, V2 := mkQ (295) 294, W2 := mkQ (1881) 1874, lam0 := mkQ (-2) 1387, V_unis := [mkQ (1323) 1391, mkQ (1902) 1903] },
  { xL := mkQ (1) 2, xR := mkQ (51) 100, V1 := mkQ (599) 540, V2 := mkQ (1473) 1478, W2 := mkQ (1328) 1333, lam0 := mkQ (1) 704, V_unis := [mkQ (349) 366, mkQ (1999) 2000] },
  { xL := mkQ (51) 100, xR := mkQ (13) 25, V1 := mkQ (1346) 1213, V2 := mkQ (1263) 1276, W2 := mkQ (1595) 1613, lam0 := mkQ (6) 1385, V_unis := [mkQ (1455) 1522, mkQ (1999) 2000] }
]

private theorem ok1A_7_3 : checkBoxes siv1A (mkQ (11) 25) (mkQ (13) 25) boxes1A_7_3 = true := rfl

private theorem cov1A_7_3 : ∀ x ∈ Set.Icc ((mkQ (11) 25 : ℚ) : ℝ) ((mkQ (13) 25 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_7_3]) (siv1A_eq ▸ ok1A_7_3)

private def boxes1A_7_4 : List BoxCert := [
  { xL := mkQ (13) 25, xR := mkQ (53) 100, V1 := mkQ (1947) 1754, V2 := mkQ (581) 591, W2 := mkQ (1748) 1781, lam0 := mkQ (11) 1522, V_unis := [mkQ (1036) 1081, mkQ (1999) 2000] },
  { xL := mkQ (53) 100, xR := mkQ (27) 50, V1 := mkQ (1076) 969, V2 := mkQ (952) 975, W2 := mkQ (1697) 1742, lam0 := mkQ (10) 987, V_unis := [mkQ (172) 179, mkQ (1999) 2000] },
  { xL := mkQ (27) 50, xR := mkQ (11) 20, V1 := mkQ (2085) 1877, V2 := mkQ (545) 562, W2 := mkQ (1372) 1419, lam0 := mkQ (26) 1993, V_unis := [mkQ (1649) 1712, mkQ (1) 1] },
  { xL := mkQ (11) 20, xR := mkQ (14) 25, V1 := mkQ (1259) 1133, V2 := mkQ (1541) 1600, W2 := mkQ (880) 917, lam0 := mkQ (24) 1501, V_unis := [mkQ (1459) 1511, mkQ (1) 1] },
  { xL := mkQ (14) 25, xR := mkQ (57) 100, V1 := mkQ (2002) 1801, V2 := mkQ (22) 23, W2 := mkQ (681) 715, lam0 := mkQ (17) 897, V_unis := [mkQ (1141) 1179, mkQ (1) 1] },
  { xL := mkQ (57) 100, xR := mkQ (29) 50, V1 := mkQ (2214) 1991, V2 := mkQ (1063) 1119, W2 := mkQ (1729) 1829, lam0 := mkQ (19) 865, V_unis := [mkQ (1903) 1962, mkQ (1) 1] },
  { xL := mkQ (29) 50, xR := mkQ (59) 100, V1 := mkQ (287) 258, V2 := mkQ (50) 53, W2 := mkQ (1321) 1408, lam0 := mkQ (1) 40, V_unis := [mkQ (174) 179, mkQ (1) 1] },
  { xL := mkQ (59) 100, xR := mkQ (3) 5, V1 := mkQ (365) 328, V2 := mkQ (757) 808, W2 := mkQ (1149) 1234, lam0 := mkQ (46) 1639, V_unis := [mkQ (1918) 1969, mkQ (1) 1] }
]

private theorem ok1A_7_4 : checkBoxes siv1A (mkQ (13) 25) (mkQ (3) 5) boxes1A_7_4 = true := rfl

private theorem cov1A_7_4 : ∀ x ∈ Set.Icc ((mkQ (13) 25 : ℚ) : ℝ) ((mkQ (3) 5 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_7_4]) (siv1A_eq ▸ ok1A_7_4)

private def boxes1A_7_5 : List BoxCert := [
  { xL := mkQ (3) 5, xR := mkQ (61) 100, V1 := mkQ (59) 53, V2 := mkQ (1564) 1681, W2 := mkQ (1217) 1317, lam0 := mkQ (25) 802, V_unis := [mkQ (1923) 1970, mkQ (1) 1] },
  { xL := mkQ (61) 100, xR := mkQ (31) 50, V1 := mkQ (2225) 1998, V2 := mkQ (1773) 1919, W2 := mkQ (1426) 1555, lam0 := mkQ (47) 1369, V_unis := [mkQ (760) 777, mkQ (1) 1] },
  { xL := mkQ (31) 50, xR := mkQ (63) 100, V1 := mkQ (723) 649, V2 := mkQ (1011) 1102, W2 := mkQ (1689) 1856, lam0 := mkQ (46) 1225, V_unis := [mkQ (534) 545, mkQ (1) 1] },
  { xL := mkQ (63) 100, xR := mkQ (16) 25, V1 := mkQ (1753) 1573, V2 := mkQ (174) 191, W2 := mkQ (1267) 1403, lam0 := mkQ (65) 1592, V_unis := [mkQ (1815) 1849, mkQ (1) 1] },
  { xL := mkQ (16) 25, xR := mkQ (13) 20, V1 := mkQ (1029) 923, V2 := mkQ (1611) 1781, W2 := mkQ (1535) 1713, lam0 := mkQ (14) 317, V_unis := [mkQ (1464) 1489, mkQ (1) 1] },
  { xL := mkQ (13) 20, xR := mkQ (33) 50, V1 := mkQ (1674) 1501, V2 := mkQ (793) 883, W2 := mkQ (361) 406, lam0 := mkQ (1) 21, V_unis := [mkQ (1612) 1637, mkQ (1) 1] },
  { xL := mkQ (33) 50, xR := mkQ (67) 100, V1 := mkQ (299) 268, V2 := mkQ (1481) 1661, W2 := mkQ (1356) 1537, lam0 := mkQ (98) 1917, V_unis := [mkQ (997) 1011, mkQ (1) 1] }
]

private theorem ok1A_7_5 : checkBoxes siv1A (mkQ (3) 5) (mkQ (67) 100) boxes1A_7_5 = true := rfl

private theorem cov1A_7_5 : ∀ x ∈ Set.Icc ((mkQ (3) 5 : ℚ) : ℝ) ((mkQ (67) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_7_5]) (siv1A_eq ▸ ok1A_7_5)

theorem cert1A_chunk7_covers : ∀ x ∈ Set.Icc ((mkQ (31) 100 : ℚ) : ℝ) ((mkQ (67) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_7_1) cov1A_7_2) cov1A_7_3) cov1A_7_4) cov1A_7_5

end VPlusTetra
