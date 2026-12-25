/-
VPlusTetra.VPlusCert1A6
=======================
Certificate `combined_rs_primary` — Region 2 chunk 6/8 (39 boxes: [71/400, 31/100]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_6_1 : List BoxCert := [
  { xL := mkQ (71) 400, xR := mkQ (9) 50, V1 := mkQ (2079) 1894, V2 := mkQ (2193) 1730, W2 := mkQ (727) 563, lam0 := mkQ (-16) 127, V_unis := [mkQ (1845) 1867, mkQ (896) 947] },
  { xL := mkQ (9) 50, xR := mkQ (73) 400, V1 := mkQ (1763) 1606, V2 := mkQ (425) 336, W2 := mkQ (1997) 1550, lam0 := mkQ (-221) 1778, V_unis := [mkQ (1626) 1649, mkQ (1871) 1976] },
  { xL := mkQ (73) 400, xR := mkQ (37) 200, V1 := mkQ (864) 787, V2 := mkQ (130) 103, W2 := mkQ (986) 767, lam0 := mkQ (-45) 367, V_unis := [mkQ (851) 865, mkQ (1391) 1468] },
  { xL := mkQ (37) 200, xR := mkQ (3) 16, V1 := mkQ (370) 337, V2 := mkQ (2306) 1831, W2 := mkQ (2546) 1985, lam0 := mkQ (-132) 1091, V_unis := [mkQ (1555) 1584, mkQ (1725) 1819] },
  { xL := mkQ (3) 16, xR := mkQ (19) 100, V1 := mkQ (605) 551, V2 := mkQ (93) 74, W2 := mkQ (2548) 1991, lam0 := mkQ (-194) 1625, V_unis := [mkQ (48) 49, mkQ (1247) 1314] },
  { xL := mkQ (19) 100, xR := mkQ (77) 400, V1 := mkQ (459) 418, V2 := mkQ (1713) 1366, W2 := mkQ (83) 65, lam0 := mkQ (-167) 1418, V_unis := [mkQ (1051) 1075, mkQ (1646) 1733] },
  { xL := mkQ (77) 400, xR := mkQ (39) 200, V1 := mkQ (1499) 1365, V2 := mkQ (911) 728, W2 := mkQ (1334) 1047, lam0 := mkQ (-160) 1377, V_unis := [mkQ (1925) 1973, mkQ (1347) 1417] },
  { xL := mkQ (39) 200, xR := mkQ (79) 400, V1 := mkQ (816) 743, V2 := mkQ (1245) 997, W2 := mkQ (2357) 1854, lam0 := mkQ (-18) 157, V_unis := [mkQ (1374) 1411, mkQ (1820) 1913] }
]

private theorem ok1A_6_1 : checkBoxes siv1A (mkQ (71) 400) (mkQ (79) 400) boxes1A_6_1 = true := rfl

private theorem cov1A_6_1 : ∀ x ∈ Set.Icc ((mkQ (71) 400 : ℚ) : ℝ) ((mkQ (79) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_6_1]) (siv1A_eq ▸ ok1A_6_1)

private def boxes1A_6_2 : List BoxCert := [
  { xL := mkQ (79) 400, xR := mkQ (1) 5, V1 := mkQ (1910) 1739, V2 := mkQ (2486) 1995, W2 := mkQ (2485) 1959, lam0 := mkQ (-25) 221, V_unis := [mkQ (932) 959, mkQ (1294) 1359] },
  { xL := mkQ (1) 5, xR := mkQ (81) 400, V1 := mkQ (1317) 1199, V2 := mkQ (2344) 1885, W2 := mkQ (1453) 1148, lam0 := mkQ (-119) 1066, V_unis := [mkQ (1903) 1962, mkQ (1603) 1682] },
  { xL := mkQ (81) 400, xR := mkQ (41) 200, V1 := mkQ (658) 599, V2 := mkQ (2004) 1615, W2 := mkQ (2075) 1643, lam0 := mkQ (-161) 1462, V_unis := [mkQ (1069) 1104, mkQ (1409) 1477] },
  { xL := mkQ (41) 200, xR := mkQ (83) 400, V1 := mkQ (1393) 1268, V2 := mkQ (2167) 1750, W2 := mkQ (1177) 934, lam0 := mkQ (-187) 1721, V_unis := [mkQ (807) 835, mkQ (1309) 1371] },
  { xL := mkQ (83) 400, xR := mkQ (21) 100, V1 := mkQ (1726) 1571, V2 := mkQ (173) 140, W2 := mkQ (1231) 979, lam0 := mkQ (-153) 1427, V_unis := [mkQ (1699) 1761, mkQ (1834) 1919] },
  { xL := mkQ (21) 100, xR := mkQ (17) 80, V1 := mkQ (701) 638, V2 := mkQ (2385) 1934, W2 := mkQ (1069) 852, lam0 := mkQ (-179) 1692, V_unis := [mkQ (1649) 1712, mkQ (397) 415] },
  { xL := mkQ (17) 80, xR := mkQ (43) 200, V1 := mkQ (1501) 1366, V2 := mkQ (635) 516, W2 := mkQ (472) 377, lam0 := mkQ (-55) 527, V_unis := [mkQ (1427) 1484, mkQ (1437) 1501] },
  { xL := mkQ (43) 200, xR := mkQ (87) 400, V1 := mkQ (1111) 1011, V2 := mkQ (813) 662, W2 := mkQ (827) 662, lam0 := mkQ (-193) 1874, V_unis := [mkQ (1919) 1999, mkQ (1036) 1081] }
]

private theorem ok1A_6_2 : checkBoxes siv1A (mkQ (79) 400) (mkQ (87) 400) boxes1A_6_2 = true := rfl

private theorem cov1A_6_2 : ∀ x ∈ Set.Icc ((mkQ (79) 400 : ℚ) : ℝ) ((mkQ (87) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_6_2]) (siv1A_eq ▸ ok1A_6_2)

private def boxes1A_6_3 : List BoxCert := [
  { xL := mkQ (87) 400, xR := mkQ (11) 50, V1 := mkQ (2187) 1990, V2 := mkQ (2401) 1959, W2 := mkQ (2073) 1663, lam0 := mkQ (-187) 1840, V_unis := [mkQ (1177) 1228, mkQ (916) 955] },
  { xL := mkQ (11) 50, xR := mkQ (89) 400, V1 := mkQ (477) 434, V2 := mkQ (1195) 977, W2 := mkQ (2443) 1964, lam0 := mkQ (-115) 1147, V_unis := [mkQ (1762) 1841, mkQ (1781) 1855] },
  { xL := mkQ (89) 400, xR := mkQ (9) 40, V1 := mkQ (787) 716, V2 := mkQ (946) 775, W2 := mkQ (2300) 1853, lam0 := mkQ (-155) 1567, V_unis := [mkQ (1184) 1239, mkQ (1577) 1641] },
  { xL := mkQ (9) 40, xR := mkQ (91) 400, V1 := mkQ (1894) 1723, V2 := mkQ (1999) 1641, W2 := mkQ (514) 415, lam0 := mkQ (-150) 1537, V_unis := [mkQ (167) 175, mkQ (680) 707] },
  { xL := mkQ (91) 400, xR := mkQ (23) 100, V1 := mkQ (819) 745, V2 := mkQ (2012) 1655, W2 := mkQ (351) 284, lam0 := mkQ (-57) 592, V_unis := [mkQ (1823) 1913, mkQ (1807) 1877] },
  { xL := mkQ (23) 100, xR := mkQ (93) 400, V1 := mkQ (2057) 1871, V2 := mkQ (165) 136, W2 := mkQ (1052) 853, lam0 := mkQ (-189) 1990, V_unis := [mkQ (1573) 1653, mkQ (953) 989] },
  { xL := mkQ (93) 400, xR := mkQ (47) 200, V1 := mkQ (1967) 1789, V2 := mkQ (1993) 1646, W2 := mkQ (1862) 1513, lam0 := mkQ (-180) 1921, V_unis := [mkQ (1858) 1955, mkQ (1223) 1268] },
  { xL := mkQ (47) 200, xR := mkQ (19) 80, V1 := mkQ (1049) 954, V2 := mkQ (777) 643, W2 := mkQ (1836) 1495, lam0 := mkQ (-161) 1742, V_unis := [mkQ (1474) 1553, mkQ (865) 896] }
]

private theorem ok1A_6_3 : checkBoxes siv1A (mkQ (87) 400) (mkQ (19) 80) boxes1A_6_3 = true := rfl

private theorem cov1A_6_3 : ∀ x ∈ Set.Icc ((mkQ (87) 400 : ℚ) : ℝ) ((mkQ (19) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_6_3]) (siv1A_eq ▸ ok1A_6_3)

private def boxes1A_6_4 : List BoxCert := [
  { xL := mkQ (19) 80, xR := mkQ (6) 25, V1 := mkQ (1313) 1194, V2 := mkQ (1651) 1369, W2 := mkQ (587) 479, lam0 := mkQ (-151) 1656, V_unis := [mkQ (91) 96, mkQ (1883) 1949] },
  { xL := mkQ (6) 25, xR := mkQ (49) 200, V1 := mkQ (2105) 1914, V2 := mkQ (897) 746, W2 := mkQ (1990) 1629, lam0 := mkQ (-103) 1153, V_unis := [mkQ (1305) 1379, mkQ (1452) 1501] },
  { xL := mkQ (49) 200, xR := mkQ (1) 4, V1 := mkQ (2190) 1991, V2 := mkQ (2193) 1831, W2 := mkQ (1815) 1492, lam0 := mkQ (-115) 1323, V_unis := [mkQ (827) 876, mkQ (1815) 1873] },
  { xL := mkQ (1) 4, xR := mkQ (51) 200, V1 := mkQ (1703) 1548, V2 := mkQ (513) 430, W2 := mkQ (2137) 1764, lam0 := mkQ (-146) 1727, V_unis := [mkQ (1774) 1883, mkQ (1061) 1093] },
  { xL := mkQ (51) 200, xR := mkQ (13) 50, V1 := mkQ (1843) 1675, V2 := mkQ (2063) 1736, W2 := mkQ (2069) 1715, lam0 := mkQ (-135) 1642, V_unis := [mkQ (1763) 1875, mkQ (35) 36] },
  { xL := mkQ (13) 50, xR := mkQ (53) 200, V1 := mkQ (2114) 1921, V2 := mkQ (1475) 1246, W2 := mkQ (1843) 1534, lam0 := mkQ (-63) 788, V_unis := [mkQ (717) 764, mkQ (1374) 1411] },
  { xL := mkQ (53) 200, xR := mkQ (27) 100, V1 := mkQ (689) 626, V2 := mkQ (329) 279, W2 := mkQ (1699) 1420, lam0 := mkQ (-143) 1840, V_unis := [mkQ (743) 793, mkQ (1661) 1703] },
  { xL := mkQ (27) 100, xR := mkQ (11) 40, V1 := mkQ (1223) 1111, V2 := mkQ (1795) 1528, W2 := mkQ (1779) 1493, lam0 := mkQ (-140) 1853, V_unis := [mkQ (1870) 1999, mkQ (1129) 1156] }
]

private theorem ok1A_6_4 : checkBoxes siv1A (mkQ (19) 80) (mkQ (11) 40) boxes1A_6_4 = true := rfl

private theorem cov1A_6_4 : ∀ x ∈ Set.Icc ((mkQ (19) 80 : ℚ) : ℝ) ((mkQ (11) 40 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_6_4]) (siv1A_eq ▸ ok1A_6_4)

private def boxes1A_6_5 : List BoxCert := [
  { xL := mkQ (11) 40, xR := mkQ (7) 25, V1 := mkQ (785) 713, V2 := mkQ (873) 746, W2 := mkQ (2339) 1971, lam0 := mkQ (-8) 109, V_unis := [mkQ (1303) 1395, mkQ (760) 777] },
  { xL := mkQ (7) 25, xR := mkQ (57) 200, V1 := mkQ (1241) 1127, V2 := mkQ (1596) 1369, W2 := mkQ (1306) 1105, lam0 := mkQ (-103) 1445, V_unis := [mkQ (903) 968, mkQ (1750) 1787] },
  { xL := mkQ (57) 200, xR := mkQ (29) 100, V1 := mkQ (1163) 1056, V2 := mkQ (2309) 1988, W2 := mkQ (1894) 1609, lam0 := mkQ (-65) 939, V_unis := [mkQ (1831) 1965, mkQ (1877) 1914] },
  { xL := mkQ (29) 100, xR := mkQ (59) 200, V1 := mkQ (1617) 1468, V2 := mkQ (2040) 1763, W2 := mkQ (1401) 1195, lam0 := mkQ (-103) 1533, V_unis := [mkQ (1358) 1459, mkQ (488) 497] },
  { xL := mkQ (59) 200, xR := mkQ (3) 10, V1 := mkQ (791) 718, V2 := mkQ (430) 373, W2 := mkQ (2117) 1813, lam0 := mkQ (-115) 1764, V_unis := [mkQ (146) 157, mkQ (1271) 1293] },
  { xL := mkQ (3) 10, xR := mkQ (61) 200, V1 := mkQ (1493) 1355, V2 := mkQ (1361) 1185, W2 := mkQ (1948) 1675, lam0 := mkQ (-65) 1028, V_unis := [mkQ (1741) 1874, mkQ (1921) 1952] },
  { xL := mkQ (61) 200, xR := mkQ (31) 100, V1 := mkQ (1037) 941, V2 := mkQ (1531) 1338, W2 := mkQ (1558) 1345, lam0 := mkQ (-81) 1322, V_unis := [mkQ (1297) 1397, mkQ (1128) 1145] }
]

private theorem ok1A_6_5 : checkBoxes siv1A (mkQ (11) 40) (mkQ (31) 100) boxes1A_6_5 = true := rfl

private theorem cov1A_6_5 : ∀ x ∈ Set.Icc ((mkQ (11) 40 : ℚ) : ℝ) ((mkQ (31) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_6_5]) (siv1A_eq ▸ ok1A_6_5)

theorem cert1A_chunk6_covers : ∀ x ∈ Set.Icc ((mkQ (71) 400 : ℚ) : ℝ) ((mkQ (31) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_6_1) cov1A_6_2) cov1A_6_3) cov1A_6_4) cov1A_6_5

end VPlusTetra
