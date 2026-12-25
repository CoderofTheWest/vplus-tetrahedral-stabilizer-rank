/-
VPlusTetra.VPlusCert2B2
=======================
Certificate `standalone_pure1pool` — Region 2 chunk 2/5 (49 boxes: [19/1600, 1/16]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2B_2_1 : List BoxCert := [
  { xL := mkQ (19) 1600, xR := mkQ (1) 80, V1 := mkQ (155) 141, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2645) 1722, mkQ (2655) 1834, mkQ (2001) 1511] },
  { xL := mkQ (1) 80, xR := mkQ (21) 1600, V1 := mkQ (2070) 1883, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2957) 1927, mkQ (1346) 933, mkQ (433) 329] },
  { xL := mkQ (21) 1600, xR := mkQ (11) 800, V1 := mkQ (1804) 1641, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3056) 1993, mkQ (2841) 1976, mkQ (2366) 1809] },
  { xL := mkQ (11) 800, xR := mkQ (23) 1600, V1 := mkQ (1184) 1077, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2416) 1577, mkQ (2770) 1933, mkQ (511) 393] },
  { xL := mkQ (23) 1600, xR := mkQ (3) 200, V1 := mkQ (1571) 1429, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (349) 228, mkQ (787) 551, mkQ (1095) 847] },
  { xL := mkQ (3) 200, xR := mkQ (1) 64, V1 := mkQ (1803) 1640, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2057) 1345, mkQ (541) 380, mkQ (815) 634] },
  { xL := mkQ (1) 64, xR := mkQ (13) 800, V1 := mkQ (1493) 1358, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2416) 1581, mkQ (552) 389, mkQ (418) 327] },
  { xL := mkQ (13) 800, xR := mkQ (27) 1600, V1 := mkQ (387) 352, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2287) 1498, mkQ (1433) 1013, mkQ (1569) 1234] },
  { xL := mkQ (27) 1600, xR := mkQ (7) 400, V1 := mkQ (1404) 1277, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1109) 727, mkQ (416) 295, mkQ (43) 34] },
  { xL := mkQ (7) 400, xR := mkQ (29) 1600, V1 := mkQ (1249) 1136, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1724) 1131, mkQ (2439) 1735, mkQ (1823) 1449] }
]

private theorem ok2B_2_1 : checkBoxes siv2B (mkQ (19) 1600) (mkQ (29) 1600) boxes2B_2_1 = true := rfl

private theorem cov2B_2_1 : ∀ x ∈ Set.Icc ((mkQ (19) 1600 : ℚ) : ℝ) ((mkQ (29) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_2_1]) (siv2B_eq ▸ ok2B_2_1)

private def boxes2B_2_2 : List BoxCert := [
  { xL := mkQ (29) 1600, xR := mkQ (3) 160, V1 := mkQ (1083) 985, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (399) 262, mkQ (625) 446, mkQ (2361) 1886] },
  { xL := mkQ (3) 160, xR := mkQ (31) 1600, V1 := mkQ (1580) 1437, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (388) 255, mkQ (2776) 1987, mkQ (2084) 1673] },
  { xL := mkQ (31) 1600, xR := mkQ (1) 50, V1 := mkQ (707) 643, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1379) 907, mkQ (397) 285, mkQ (745) 601] },
  { xL := mkQ (1) 50, xR := mkQ (33) 1600, V1 := mkQ (1723) 1567, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2882) 1897, mkQ (2261) 1628, mkQ (1801) 1460] },
  { xL := mkQ (33) 1600, xR := mkQ (17) 800, V1 := mkQ (2065) 1878, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (126) 83, mkQ (1177) 850, mkQ (1644) 1339] },
  { xL := mkQ (17) 800, xR := mkQ (7) 320, V1 := mkQ (1899) 1727, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (593) 391, mkQ (359) 260, mkQ (2436) 1993] },
  { xL := mkQ (7) 320, xR := mkQ (9) 400, V1 := mkQ (1998) 1817, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1229) 811, mkQ (932) 677, mkQ (2364) 1943] },
  { xL := mkQ (9) 400, xR := mkQ (37) 1600, V1 := mkQ (2108) 1917, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1063) 702, mkQ (81) 59, mkQ (321) 265] },
  { xL := mkQ (37) 1600, xR := mkQ (19) 800, V1 := mkQ (320) 291, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2307) 1525, mkQ (1165) 851, mkQ (2201) 1825] },
  { xL := mkQ (19) 800, xR := mkQ (1) 40, V1 := mkQ (1401) 1274, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2785) 1843, mkQ (2143) 1572, mkQ (2143) 1788] }
]

private theorem ok2B_2_2 : checkBoxes siv2B (mkQ (29) 1600) (mkQ (1) 40) boxes2B_2_2 = true := rfl

private theorem cov2B_2_2 : ∀ x ∈ Set.Icc ((mkQ (29) 1600 : ℚ) : ℝ) ((mkQ (1) 40 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_2_2]) (siv2B_eq ▸ ok2B_2_2)

private def boxes2B_2_3 : List BoxCert := [
  { xL := mkQ (1) 40, xR := mkQ (21) 800, V1 := mkQ (805) 732, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2821) 1870, mkQ (621) 458, mkQ (1669) 1404] },
  { xL := mkQ (21) 800, xR := mkQ (11) 400, V1 := mkQ (474) 431, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2773) 1841, mkQ (1397) 1036, mkQ (1105) 937] },
  { xL := mkQ (11) 400, xR := mkQ (23) 800, V1 := mkQ (573) 521, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1418) 943, mkQ (2566) 1913, mkQ (1819) 1554] },
  { xL := mkQ (23) 800, xR := mkQ (3) 100, V1 := mkQ (2192) 1993, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1818) 1211, mkQ (2067) 1549, mkQ (2174) 1871] },
  { xL := mkQ (3) 100, xR := mkQ (1) 32, V1 := mkQ (1002) 911, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2124) 1417, mkQ (1523) 1147, mkQ (1810) 1569] },
  { xL := mkQ (1) 32, xR := mkQ (13) 400, V1 := mkQ (1607) 1461, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2369) 1583, mkQ (1901) 1439, mkQ (1603) 1399] },
  { xL := mkQ (13) 400, xR := mkQ (27) 800, V1 := mkQ (2190) 1991, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1539) 1030, mkQ (589) 448, mkQ (634) 557] },
  { xL := mkQ (27) 800, xR := mkQ (7) 200, V1 := mkQ (11) 10, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2903) 1946, mkQ (2007) 1534, mkQ (1201) 1062] },
  { xL := mkQ (7) 200, xR := mkQ (29) 800, V1 := mkQ (2023) 1839, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1911) 1283, mkQ (2202) 1691, mkQ (1079) 960] },
  { xL := mkQ (29) 800, xR := mkQ (3) 80, V1 := mkQ (1154) 1049, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (925) 622, mkQ (2197) 1695, mkQ (2126) 1903] }
]

private theorem ok2B_2_3 : checkBoxes siv2B (mkQ (1) 40) (mkQ (3) 80) boxes2B_2_3 = true := rfl

private theorem cov2B_2_3 : ∀ x ∈ Set.Icc ((mkQ (1) 40 : ℚ) : ℝ) ((mkQ (3) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_2_3]) (siv2B_eq ▸ ok2B_2_3)

private def boxes2B_2_4 : List BoxCert := [
  { xL := mkQ (3) 80, xR := mkQ (31) 800, V1 := mkQ (1615) 1468, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1265) 852, mkQ (2112) 1637, mkQ (241) 217] },
  { xL := mkQ (31) 800, xR := mkQ (1) 25, V1 := mkQ (1856) 1687, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (421) 284, mkQ (623) 485, mkQ (793) 718] },
  { xL := mkQ (1) 25, xR := mkQ (33) 800, V1 := mkQ (2009) 1826, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2278) 1539, mkQ (1317) 1030, mkQ (759) 691] },
  { xL := mkQ (33) 800, xR := mkQ (17) 400, V1 := mkQ (2118) 1925, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1166) 789, mkQ (1771) 1391, mkQ (2090) 1913] },
  { xL := mkQ (17) 400, xR := mkQ (7) 160, V1 := mkQ (1097) 997, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1294) 877, mkQ (1378) 1087, mkQ (25) 23] },
  { xL := mkQ (7) 160, xR := mkQ (9) 200, V1 := mkQ (965) 877, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2297) 1559, mkQ (2304) 1825, mkQ (1206) 1115] },
  { xL := mkQ (9) 200, xR := mkQ (37) 800, V1 := mkQ (1721) 1564, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (153) 104, mkQ (2322) 1847, mkQ (141) 131] },
  { xL := mkQ (37) 800, xR := mkQ (19) 400, V1 := mkQ (2071) 1882, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2299) 1565, mkQ (2469) 1972, mkQ (1397) 1304] },
  { xL := mkQ (19) 400, xR := mkQ (39) 800, V1 := mkQ (2125) 1931, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2731) 1862, mkQ (1832) 1469, mkQ (1010) 947] },
  { xL := mkQ (39) 800, xR := mkQ (1) 20, V1 := mkQ (1084) 985, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (905) 618, mkQ (1985) 1598, mkQ (1409) 1327] }
]

private theorem ok2B_2_4 : checkBoxes siv2B (mkQ (3) 80) (mkQ (1) 20) boxes2B_2_4 = true := rfl

private theorem cov2B_2_4 : ∀ x ∈ Set.Icc ((mkQ (3) 80 : ℚ) : ℝ) ((mkQ (1) 20 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_2_4]) (siv2B_eq ▸ ok2B_2_4)

private def boxes2B_2_5 : List BoxCert := [
  { xL := mkQ (1) 20, xR := mkQ (41) 800, V1 := mkQ (602) 547, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1730) 1183, mkQ (73) 59, mkQ (240) 227] },
  { xL := mkQ (41) 800, xR := mkQ (21) 400, V1 := mkQ (186) 169, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2155) 1476, mkQ (1569) 1273, mkQ (1733) 1646] },
  { xL := mkQ (21) 400, xR := mkQ (43) 800, V1 := mkQ (2089) 1898, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2875) 1972, mkQ (1104) 899, mkQ (1574) 1501] },
  { xL := mkQ (43) 800, xR := mkQ (11) 200, V1 := mkQ (2121) 1927, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2245) 1542, mkQ (1873) 1531, mkQ (1501) 1437] },
  { xL := mkQ (11) 200, xR := mkQ (9) 160, V1 := mkQ (1541) 1400, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1567) 1078, mkQ (2317) 1901, mkQ (1131) 1087] },
  { xL := mkQ (9) 160, xR := mkQ (23) 400, V1 := mkQ (437) 397, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (45) 31, mkQ (1376) 1133, mkQ (1726) 1665] },
  { xL := mkQ (23) 400, xR := mkQ (47) 800, V1 := mkQ (1933) 1756, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1503) 1037, mkQ (1353) 1118, mkQ (1348) 1305] },
  { xL := mkQ (47) 800, xR := mkQ (3) 50, V1 := mkQ (131) 119, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (835) 577, mkQ (949) 787, mkQ (701) 681] },
  { xL := mkQ (3) 50, xR := mkQ (1) 16, V1 := mkQ (611) 555, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (374) 259, mkQ (1887) 1573, mkQ (1654) 1615] }
]

private theorem ok2B_2_5 : checkBoxes siv2B (mkQ (1) 20) (mkQ (1) 16) boxes2B_2_5 = true := rfl

private theorem cov2B_2_5 : ∀ x ∈ Set.Icc ((mkQ (1) 20 : ℚ) : ℝ) ((mkQ (1) 16 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_2_5]) (siv2B_eq ▸ ok2B_2_5)

theorem cert2B_chunk2_covers : ∀ x ∈ Set.Icc ((mkQ (19) 1600 : ℚ) : ℝ) ((mkQ (1) 16 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2B_2_1) cov2B_2_2) cov2B_2_3) cov2B_2_4) cov2B_2_5

end VPlusTetra
