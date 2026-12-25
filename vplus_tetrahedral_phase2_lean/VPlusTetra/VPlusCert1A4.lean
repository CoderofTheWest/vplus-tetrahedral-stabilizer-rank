/-
VPlusTetra.VPlusCert1A4
=======================
Certificate `combined_rs_primary` — Region 2 chunk 4/8 (40 boxes: [71/1600, 67/800]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_4_1 : List BoxCert := [
  { xL := mkQ (71) 1600, xR := mkQ (9) 200, V1 := mkQ (1603) 1466, V2 := mkQ (2299) 1580, W2 := mkQ (1238) 839, lam0 := mkQ (-318) 1099, V_unis := [mkQ (1120) 891, mkQ (1268) 1175] },
  { xL := mkQ (9) 200, xR := mkQ (73) 1600, V1 := mkQ (1591) 1455, V2 := mkQ (426) 293, W2 := mkQ (2868) 1945, lam0 := mkQ (-404) 1403, V_unis := [mkQ (2125) 1694, mkQ (1519) 1411] },
  { xL := mkQ (73) 1600, xR := mkQ (37) 800, V1 := mkQ (655) 599, V2 := mkQ (2461) 1694, W2 := mkQ (2617) 1776, lam0 := mkQ (-241) 841, V_unis := [mkQ (2212) 1767, mkQ (1756) 1635] },
  { xL := mkQ (37) 800, xR := mkQ (3) 64, V1 := mkQ (1415) 1294, V2 := mkQ (1186) 817, W2 := mkQ (2627) 1784, lam0 := mkQ (-77) 270, V_unis := [mkQ (461) 369, mkQ (809) 755] },
  { xL := mkQ (3) 64, xR := mkQ (19) 400, V1 := mkQ (2163) 1978, V2 := mkQ (1948) 1343, W2 := mkQ (2069) 1406, lam0 := mkQ (-319) 1124, V_unis := [mkQ (2161) 1733, mkQ (1097) 1026] },
  { xL := mkQ (19) 400, xR := mkQ (77) 1600, V1 := mkQ (2186) 1999, V2 := mkQ (558) 385, W2 := mkQ (2547) 1732, lam0 := mkQ (-383) 1356, V_unis := [mkQ (1532) 1231, mkQ (1422) 1333] },
  { xL := mkQ (77) 1600, xR := mkQ (39) 800, V1 := mkQ (187) 171, V2 := mkQ (1903) 1314, W2 := mkQ (169) 115, lam0 := mkQ (-357) 1270, V_unis := [mkQ (1961) 1579, mkQ (248) 233] },
  { xL := mkQ (39) 800, xR := mkQ (79) 1600, V1 := mkQ (1449) 1325, V2 := mkQ (2641) 1825, W2 := mkQ (2125) 1447, lam0 := mkQ (-289) 1033, V_unis := [mkQ (745) 601, mkQ (1008) 949] }
]

private theorem ok1A_4_1 : checkBoxes siv1A (mkQ (71) 1600) (mkQ (79) 1600) boxes1A_4_1 = true := rfl

private theorem cov1A_4_1 : ∀ x ∈ Set.Icc ((mkQ (71) 1600 : ℚ) : ℝ) ((mkQ (79) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_4_1]) (siv1A_eq ▸ ok1A_4_1)

private def boxes1A_4_2 : List BoxCert := [
  { xL := mkQ (79) 1600, xR := mkQ (1) 20, V1 := mkQ (701) 641, V2 := mkQ (1138) 787, W2 := mkQ (1651) 1125, lam0 := mkQ (-536) 1925, V_unis := [mkQ (2144) 1733, mkQ (2021) 1907] },
  { xL := mkQ (1) 20, xR := mkQ (81) 1600, V1 := mkQ (806) 737, V2 := mkQ (2673) 1850, W2 := mkQ (1864) 1271, lam0 := mkQ (-447) 1613, V_unis := [mkQ (1856) 1503, mkQ (496) 469] },
  { xL := mkQ (81) 1600, xR := mkQ (41) 800, V1 := mkQ (1273) 1164, V2 := mkQ (2144) 1485, W2 := mkQ (85) 58, lam0 := mkQ (-307) 1113, V_unis := [mkQ (1569) 1273, mkQ (2059) 1951] },
  { xL := mkQ (41) 800, xR := mkQ (83) 1600, V1 := mkQ (1156) 1057, V2 := mkQ (629) 436, W2 := mkQ (2705) 1847, lam0 := mkQ (-456) 1661, V_unis := [mkQ (1481) 1204, mkQ (575) 546] },
  { xL := mkQ (83) 1600, xR := mkQ (21) 400, V1 := mkQ (1471) 1345, V2 := mkQ (2589) 1796, W2 := mkQ (221) 151, lam0 := mkQ (-97) 355, V_unis := [mkQ (1644) 1339, mkQ (2057) 1957] },
  { xL := mkQ (21) 400, xR := mkQ (17) 320, V1 := mkQ (677) 619, V2 := mkQ (278) 193, W2 := mkQ (215) 147, lam0 := mkQ (-226) 831, V_unis := [mkQ (201) 164, mkQ (1996) 1903] },
  { xL := mkQ (17) 320, xR := mkQ (43) 800, V1 := mkQ (2159) 1974, V2 := mkQ (1530) 1063, W2 := mkQ (2321) 1588, lam0 := mkQ (-461) 1703, V_unis := [mkQ (1873) 1531, mkQ (1901) 1816] },
  { xL := mkQ (43) 800, xR := mkQ (87) 1600, V1 := mkQ (2182) 1995, V2 := mkQ (2025) 1408, W2 := mkQ (2911) 1993, lam0 := mkQ (-499) 1852, V_unis := [mkQ (1851) 1516, mkQ (1841) 1762] }
]

private theorem ok1A_4_2 : checkBoxes siv1A (mkQ (79) 1600) (mkQ (87) 1600) boxes1A_4_2 = true := rfl

private theorem cov1A_4_2 : ∀ x ∈ Set.Icc ((mkQ (79) 1600 : ℚ) : ℝ) ((mkQ (87) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_4_2]) (siv1A_eq ▸ ok1A_4_2)

private def boxes1A_4_3 : List BoxCert := [
  { xL := mkQ (87) 1600, xR := mkQ (11) 200, V1 := mkQ (35) 32, V2 := mkQ (2719) 1892, W2 := mkQ (2874) 1969, lam0 := mkQ (-129) 481, V_unis := [mkQ (2317) 1901, mkQ (583) 559] },
  { xL := mkQ (11) 200, xR := mkQ (9) 160, V1 := mkQ (968) 885, V2 := mkQ (89) 62, W2 := mkQ (1375) 943, lam0 := mkQ (-391) 1468, V_unis := [mkQ (485) 399, mkQ (1484) 1427] },
  { xL := mkQ (9) 160, xR := mkQ (23) 400, V1 := mkQ (1399) 1279, V2 := mkQ (43) 30, W2 := mkQ (83) 57, lam0 := mkQ (-403) 1527, V_unis := [mkQ (1899) 1568, mkQ (2032) 1961] },
  { xL := mkQ (23) 400, xR := mkQ (47) 800, V1 := mkQ (303) 277, V2 := mkQ (946) 661, W2 := mkQ (2587) 1779, lam0 := mkQ (-159) 608, V_unis := [mkQ (2029) 1681, mkQ (604) 585] },
  { xL := mkQ (47) 800, xR := mkQ (3) 50, V1 := mkQ (1363) 1246, V2 := mkQ (2055) 1438, W2 := mkQ (228) 157, lam0 := mkQ (-283) 1092, V_unis := [mkQ (89) 74, mkQ (959) 932] },
  { xL := mkQ (3) 50, xR := mkQ (49) 800, V1 := mkQ (361) 330, V2 := mkQ (1621) 1136, W2 := mkQ (1881) 1297, lam0 := mkQ (-47) 183, V_unis := [mkQ (754) 629, mkQ (1525) 1487] },
  { xL := mkQ (49) 800, xR := mkQ (1) 16, V1 := mkQ (2107) 1926, V2 := mkQ (815) 572, W2 := mkQ (575) 397, lam0 := mkQ (-253) 994, V_unis := [mkQ (2044) 1711, mkQ (647) 633] },
  { xL := mkQ (1) 16, xR := mkQ (51) 800, V1 := mkQ (128) 117, V2 := mkQ (1831) 1287, W2 := mkQ (2255) 1559, lam0 := mkQ (-503) 1994, V_unis := [mkQ (1199) 1007, mkQ (323) 317] }
]

private theorem ok1A_4_3 : checkBoxes siv1A (mkQ (87) 1600) (mkQ (51) 800) boxes1A_4_3 = true := rfl

private theorem cov1A_4_3 : ∀ x ∈ Set.Icc ((mkQ (87) 1600 : ℚ) : ℝ) ((mkQ (51) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_4_3]) (siv1A_eq ▸ ok1A_4_3)

private def boxes1A_4_4 : List BoxCert := [
  { xL := mkQ (51) 800, xR := mkQ (13) 200, V1 := mkQ (1012) 925, V2 := mkQ (814) 573, W2 := mkQ (2889) 2000, lam0 := mkQ (-1) 4, V_unis := [mkQ (782) 659, mkQ (1736) 1709] },
  { xL := mkQ (13) 200, xR := mkQ (53) 800, V1 := mkQ (500) 457, V2 := mkQ (2047) 1443, W2 := mkQ (2487) 1724, lam0 := mkQ (-86) 347, V_unis := [mkQ (1702) 1439, mkQ (1987) 1962] },
  { xL := mkQ (53) 800, xR := mkQ (27) 400, V1 := mkQ (988) 903, V2 := mkQ (2663) 1880, W2 := mkQ (2841) 1972, lam0 := mkQ (-411) 1673, V_unis := [mkQ (79) 67, mkQ (1330) 1317] },
  { xL := mkQ (27) 400, xR := mkQ (11) 160, V1 := mkQ (244) 223, V2 := mkQ (1744) 1233, W2 := mkQ (2148) 1493, lam0 := mkQ (-311) 1277, V_unis := [mkQ (1682) 1431, mkQ (713) 708] },
  { xL := mkQ (11) 160, xR := mkQ (7) 100, V1 := mkQ (1568) 1433, V2 := mkQ (1185) 839, W2 := mkQ (967) 673, lam0 := mkQ (-197) 816, V_unis := [mkQ (2108) 1799, mkQ (1172) 1167] },
  { xL := mkQ (7) 100, xR := mkQ (57) 800, V1 := mkQ (1997) 1825, V2 := mkQ (787) 558, W2 := mkQ (1323) 922, lam0 := mkQ (-371) 1550, V_unis := [mkQ (709) 607, mkQ (1183) 1181] },
  { xL := mkQ (57) 800, xR := mkQ (29) 400, V1 := mkQ (383) 350, V2 := mkQ (1176) 835, W2 := mkQ (867) 605, lam0 := mkQ (-369) 1555, V_unis := [mkQ (2002) 1719, mkQ (1151) 1152] },
  { xL := mkQ (29) 400, xR := mkQ (59) 800, V1 := mkQ (1311) 1198, V2 := mkQ (533) 379, W2 := mkQ (239) 167, lam0 := mkQ (-467) 1985, V_unis := [mkQ (1629) 1403, mkQ (880) 883] }
]

private theorem ok1A_4_4 : checkBoxes siv1A (mkQ (51) 800) (mkQ (59) 800) boxes1A_4_4 = true := rfl

private theorem cov1A_4_4 : ∀ x ∈ Set.Icc ((mkQ (51) 800 : ℚ) : ℝ) ((mkQ (59) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_4_4]) (siv1A_eq ▸ ok1A_4_4)

private def boxes1A_4_5 : List BoxCert := [
  { xL := mkQ (59) 800, xR := mkQ (3) 40, V1 := mkQ (1844) 1685, V2 := mkQ (2518) 1793, W2 := mkQ (2567) 1796, lam0 := mkQ (-136) 583, V_unis := [mkQ (595) 514, mkQ (1913) 1924] },
  { xL := mkQ (3) 40, xR := mkQ (61) 800, V1 := mkQ (1681) 1536, V2 := mkQ (237) 169, W2 := mkQ (2311) 1619, lam0 := mkQ (-133) 575, V_unis := [mkQ (1653) 1432, mkQ (1094) 1103] },
  { xL := mkQ (61) 800, xR := mkQ (31) 400, V1 := mkQ (1240) 1133, V2 := mkQ (2623) 1873, W2 := mkQ (1752) 1229, lam0 := mkQ (-353) 1539, V_unis := [mkQ (1365) 1186, mkQ (1521) 1537] },
  { xL := mkQ (31) 400, xR := mkQ (63) 800, V1 := mkQ (892) 815, V2 := mkQ (2039) 1458, W2 := mkQ (2107) 1480, lam0 := mkQ (-53) 233, V_unis := [mkQ (1663) 1449, mkQ (1962) 1987] },
  { xL := mkQ (63) 800, xR := mkQ (2) 25, V1 := mkQ (2096) 1915, V2 := mkQ (2342) 1677, W2 := mkQ (2828) 1989, lam0 := mkQ (-427) 1893, V_unis := [mkQ (848) 741, mkQ (1282) 1301] },
  { xL := mkQ (2) 25, xR := mkQ (13) 160, V1 := mkQ (382) 349, V2 := mkQ (873) 626, W2 := mkQ (1748) 1231, lam0 := mkQ (-440) 1967, V_unis := [mkQ (1955) 1713, mkQ (707) 719] },
  { xL := mkQ (13) 160, xR := mkQ (33) 400, V1 := mkQ (81) 74, V2 := mkQ (1181) 848, W2 := mkQ (2174) 1533, lam0 := mkQ (-270) 1217, V_unis := [mkQ (1615) 1419, mkQ (317) 323] },
  { xL := mkQ (33) 400, xR := mkQ (67) 800, V1 := mkQ (1897) 1733, V2 := mkQ (573) 412, W2 := mkQ (2453) 1732, lam0 := mkQ (-314) 1427, V_unis := [mkQ (1202) 1059, mkQ (812) 829] }
]

private theorem ok1A_4_5 : checkBoxes siv1A (mkQ (59) 800) (mkQ (67) 800) boxes1A_4_5 = true := rfl

private theorem cov1A_4_5 : ∀ x ∈ Set.Icc ((mkQ (59) 800 : ℚ) : ℝ) ((mkQ (67) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_4_5]) (siv1A_eq ▸ ok1A_4_5)

theorem cert1A_chunk4_covers : ∀ x ∈ Set.Icc ((mkQ (71) 1600 : ℚ) : ℝ) ((mkQ (67) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_4_1) cov1A_4_2) cov1A_4_3) cov1A_4_4) cov1A_4_5

end VPlusTetra
