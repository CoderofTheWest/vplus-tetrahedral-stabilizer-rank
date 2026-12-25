/-
VPlusTetra.VPlusCert1A3
=======================
Certificate `combined_rs_primary` — Region 2 chunk 3/8 (40 boxes: [31/1600, 71/1600]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_3_1 : List BoxCert := [
  { xL := mkQ (31) 1600, xR := mkQ (1) 50, V1 := mkQ (2169) 1985, V2 := mkQ (2942) 1955, W2 := mkQ (889) 586, lam0 := mkQ (-701) 1965, V_unis := [mkQ (2223) 1604, mkQ (498) 403] },
  { xL := mkQ (1) 50, xR := mkQ (33) 1600, V1 := mkQ (165) 151, V2 := mkQ (1063) 707, W2 := mkQ (1942) 1281, lam0 := mkQ (-569) 1604, V_unis := [mkQ (1643) 1189, mkQ (1257) 1022] },
  { xL := mkQ (33) 1600, xR := mkQ (17) 800, V1 := mkQ (2015) 1844, V2 := mkQ (2731) 1818, W2 := mkQ (965) 637, lam0 := mkQ (-224) 635, V_unis := [mkQ (1746) 1267, mkQ (2139) 1747] },
  { xL := mkQ (17) 800, xR := mkQ (7) 320, V1 := mkQ (1779) 1628, V2 := mkQ (866) 577, W2 := mkQ (2843) 1878, lam0 := mkQ (-422) 1203, V_unis := [mkQ (1613) 1174, mkQ (2317) 1901] },
  { xL := mkQ (7) 320, xR := mkQ (9) 400, V1 := mkQ (1708) 1563, V2 := mkQ (1519) 1013, W2 := mkQ (1773) 1172, lam0 := mkQ (-15) 43, V_unis := [mkQ (396) 289, mkQ (1171) 965] },
  { xL := mkQ (9) 400, xR := mkQ (37) 1600, V1 := mkQ (1849) 1692, V2 := mkQ (1687) 1126, W2 := mkQ (2638) 1745, lam0 := mkQ (-264) 761, V_unis := [mkQ (2660) 1947, mkQ (238) 197] },
  { xL := mkQ (37) 1600, xR := mkQ (19) 800, V1 := mkQ (1778) 1627, V2 := mkQ (2657) 1775, W2 := mkQ (1689) 1118, lam0 := mkQ (-424) 1229, V_unis := [mkQ (2691) 1975, mkQ (314) 261] },
  { xL := mkQ (19) 800, xR := mkQ (39) 1600, V1 := mkQ (259) 237, V2 := mkQ (1865) 1247, W2 := mkQ (2657) 1760, lam0 := mkQ (-316) 921, V_unis := [mkQ (1795) 1321, mkQ (1023) 854] }
]

private theorem ok1A_3_1 : checkBoxes siv1A (mkQ (31) 1600) (mkQ (39) 1600) boxes1A_3_1 = true := rfl

private theorem cov1A_3_1 : ∀ x ∈ Set.Icc ((mkQ (31) 1600 : ℚ) : ℝ) ((mkQ (39) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_3_1]) (siv1A_eq ▸ ok1A_3_1)

private def boxes1A_3_2 : List BoxCert := [
  { xL := mkQ (39) 1600, xR := mkQ (1) 40, V1 := mkQ (718) 657, V2 := mkQ (2987) 1999, W2 := mkQ (175) 116, lam0 := mkQ (-245) 718, V_unis := [mkQ (2469) 1822, mkQ (661) 554] },
  { xL := mkQ (1) 40, xR := mkQ (41) 1600, V1 := mkQ (2083) 1906, V2 := mkQ (1905) 1276, W2 := mkQ (300) 199, lam0 := mkQ (-487) 1435, V_unis := [mkQ (1915) 1417, mkQ (1963) 1652] },
  { xL := mkQ (41) 1600, xR := mkQ (21) 800, V1 := mkQ (1459) 1335, V2 := mkQ (2145) 1438, W2 := mkQ (809) 537, lam0 := mkQ (-429) 1271, V_unis := [mkQ (1937) 1437, mkQ (2063) 1743] },
  { xL := mkQ (21) 800, xR := mkQ (43) 1600, V1 := mkQ (1894) 1733, V2 := mkQ (1319) 885, W2 := mkQ (1796) 1193, lam0 := mkQ (-659) 1963, V_unis := [mkQ (324) 241, mkQ (718) 609] },
  { xL := mkQ (43) 1600, xR := mkQ (11) 400, V1 := mkQ (247) 226, V2 := mkQ (2521) 1693, W2 := mkQ (1882) 1251, lam0 := mkQ (-391) 1171, V_unis := [mkQ (59) 44, mkQ (929) 791] },
  { xL := mkQ (11) 400, xR := mkQ (9) 320, V1 := mkQ (1223) 1119, V2 := mkQ (61) 41, W2 := mkQ (2470) 1643, lam0 := mkQ (-636) 1915, V_unis := [mkQ (1213) 907, mkQ (172) 147] },
  { xL := mkQ (9) 320, xR := mkQ (23) 800, V1 := mkQ (1987) 1818, V2 := mkQ (2701) 1817, W2 := mkQ (2910) 1937, lam0 := mkQ (-625) 1892, V_unis := [mkQ (2345) 1758, mkQ (1470) 1261] },
  { xL := mkQ (23) 800, xR := mkQ (47) 1600, V1 := mkQ (1681) 1538, V2 := mkQ (2880) 1939, W2 := mkQ (2387) 1590, lam0 := mkQ (-531) 1616, V_unis := [mkQ (1731) 1301, mkQ (2019) 1738] }
]

private theorem ok1A_3_2 : checkBoxes siv1A (mkQ (39) 1600) (mkQ (47) 1600) boxes1A_3_2 = true := rfl

private theorem cov1A_3_2 : ∀ x ∈ Set.Icc ((mkQ (39) 1600 : ℚ) : ℝ) ((mkQ (47) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_3_2]) (siv1A_eq ▸ ok1A_3_2)

private def boxes1A_3_3 : List BoxCert := [
  { xL := mkQ (47) 1600, xR := mkQ (3) 100, V1 := mkQ (952) 871, V2 := mkQ (1205) 812, W2 := mkQ (2999) 1999, lam0 := mkQ (-151) 462, V_unis := [mkQ (2479) 1868, mkQ (1610) 1391] },
  { xL := mkQ (3) 100, xR := mkQ (49) 1600, V1 := mkQ (2174) 1989, V2 := mkQ (2964) 1999, W2 := mkQ (904) 603, lam0 := mkQ (-607) 1867, V_unis := [mkQ (2122) 1603, mkQ (218) 189] },
  { xL := mkQ (49) 1600, xR := mkQ (1) 32, V1 := mkQ (2150) 1967, V2 := mkQ (1963) 1325, W2 := mkQ (2006) 1339, lam0 := mkQ (-163) 504, V_unis := [mkQ (1982) 1501, mkQ (100) 87] },
  { xL := mkQ (1) 32, xR := mkQ (51) 1600, V1 := mkQ (834) 763, V2 := mkQ (1501) 1014, W2 := mkQ (2852) 1905, lam0 := mkQ (-517) 1607, V_unis := [mkQ (1499) 1138, mkQ (433) 378] },
  { xL := mkQ (51) 1600, xR := mkQ (13) 400, V1 := mkQ (2067) 1891, V2 := mkQ (1337) 904, W2 := mkQ (2283) 1526, lam0 := mkQ (-361) 1128, V_unis := [mkQ (389) 296, mkQ (588) 515] },
  { xL := mkQ (13) 400, xR := mkQ (53) 1600, V1 := mkQ (1867) 1708, V2 := mkQ (631) 427, W2 := mkQ (2872) 1921, lam0 := mkQ (-617) 1938, V_unis := [mkQ (1286) 981, mkQ (1615) 1419] },
  { xL := mkQ (53) 1600, xR := mkQ (27) 800, V1 := mkQ (587) 537, V2 := mkQ (220) 149, W2 := mkQ (2247) 1504, lam0 := mkQ (-502) 1585, V_unis := [mkQ (361) 276, mkQ (76) 67] },
  { xL := mkQ (27) 800, xR := mkQ (11) 320, V1 := mkQ (1925) 1761, V2 := mkQ (1462) 991, W2 := mkQ (1799) 1205, lam0 := mkQ (-403) 1279, V_unis := [mkQ (2449) 1877, mkQ (147) 130] }
]

private theorem ok1A_3_3 : checkBoxes siv1A (mkQ (47) 1600) (mkQ (11) 320) boxes1A_3_3 = true := rfl

private theorem cov1A_3_3 : ∀ x ∈ Set.Icc ((mkQ (47) 1600 : ℚ) : ℝ) ((mkQ (11) 320 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_3_3]) (siv1A_eq ▸ ok1A_3_3)

private def boxes1A_3_4 : List BoxCert := [
  { xL := mkQ (11) 320, xR := mkQ (7) 200, V1 := mkQ (1021) 934, V2 := mkQ (939) 637, W2 := mkQ (1477) 990, lam0 := mkQ (-463) 1477, V_unis := [mkQ (2295) 1763, mkQ (1533) 1360] },
  { xL := mkQ (7) 200, xR := mkQ (57) 1600, V1 := mkQ (176) 161, V2 := mkQ (2931) 1990, W2 := mkQ (1063) 713, lam0 := mkQ (-523) 1677, V_unis := [mkQ (1609) 1239, mkQ (2187) 1946] },
  { xL := mkQ (57) 1600, xR := mkQ (29) 800, V1 := mkQ (1877) 1717, V2 := mkQ (2593) 1762, W2 := mkQ (2053) 1378, lam0 := mkQ (-453) 1460, V_unis := [mkQ (1774) 1369, mkQ (1489) 1329] },
  { xL := mkQ (29) 800, xR := mkQ (59) 1600, V1 := mkQ (1818) 1663, V2 := mkQ (919) 625, W2 := mkQ (399) 268, lam0 := mkQ (-71) 230, V_unis := [mkQ (1095) 847, mkQ (2126) 1903] },
  { xL := mkQ (59) 1600, xR := mkQ (3) 80, V1 := mkQ (2146) 1963, V2 := mkQ (2577) 1754, W2 := mkQ (1400) 941, lam0 := mkQ (-211) 687, V_unis := [mkQ (2573) 1995, mkQ (2113) 1897] },
  { xL := mkQ (3) 80, xR := mkQ (61) 1600, V1 := mkQ (2087) 1909, V2 := mkQ (367) 250, W2 := mkQ (2874) 1933, lam0 := mkQ (-543) 1777, V_unis := [mkQ (287) 223, mkQ (241) 217] },
  { xL := mkQ (61) 1600, xR := mkQ (31) 800, V1 := mkQ (2028) 1855, V2 := mkQ (2718) 1853, W2 := mkQ (1826) 1229, lam0 := mkQ (-128) 421, V_unis := [mkQ (2495) 1943, mkQ (1142) 1031] },
  { xL := mkQ (31) 800, xR := mkQ (63) 1600, V1 := mkQ (1383) 1265, V2 := mkQ (1514) 1033, W2 := mkQ (1412) 951, lam0 := mkQ (-566) 1871, V_unis := [mkQ (1667) 1301, mkQ (793) 718] }
]

private theorem ok1A_3_4 : checkBoxes siv1A (mkQ (11) 320) (mkQ (63) 1600) boxes1A_3_4 = true := rfl

private theorem cov1A_3_4 : ∀ x ∈ Set.Icc ((mkQ (11) 320 : ℚ) : ℝ) ((mkQ (63) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_3_4]) (siv1A_eq ▸ ok1A_3_4)

private def boxes1A_3_5 : List BoxCert := [
  { xL := mkQ (63) 1600, xR := mkQ (1) 25, V1 := mkQ (1289) 1179, V2 := mkQ (1914) 1307, W2 := mkQ (2776) 1871, lam0 := mkQ (-90) 299, V_unis := [mkQ (1937) 1515, mkQ (1858) 1687] },
  { xL := mkQ (1) 25, xR := mkQ (13) 320, V1 := mkQ (1980) 1811, V2 := mkQ (2249) 1537, W2 := mkQ (2101) 1417, lam0 := mkQ (-239) 798, V_unis := [mkQ (273) 214, mkQ (2152) 1959] },
  { xL := mkQ (13) 320, xR := mkQ (33) 800, V1 := mkQ (2167) 1982, V2 := mkQ (655) 448, W2 := mkQ (686) 463, lam0 := mkQ (-301) 1010, V_unis := [mkQ (695) 546, mkQ (126) 115] },
  { xL := mkQ (33) 800, xR := mkQ (67) 1600, V1 := mkQ (1909) 1746, V2 := mkQ (1813) 1241, W2 := mkQ (191) 129, lam0 := mkQ (-43) 145, V_unis := [mkQ (1114) 877, mkQ (613) 561] },
  { xL := mkQ (67) 1600, xR := mkQ (17) 400, V1 := mkQ (1733) 1585, V2 := mkQ (2029) 1390, W2 := mkQ (2437) 1647, lam0 := mkQ (-581) 1969, V_unis := [mkQ (2127) 1678, mkQ (509) 467] },
  { xL := mkQ (17) 400, xR := mkQ (69) 1600, V1 := mkQ (480) 439, V2 := mkQ (1021) 700, W2 := mkQ (2181) 1475, lam0 := mkQ (-106) 361, V_unis := [mkQ (43) 34, mkQ (187) 172] },
  { xL := mkQ (69) 1600, xR := mkQ (7) 160, V1 := mkQ (913) 835, V2 := mkQ (1077) 739, W2 := mkQ (2209) 1495, lam0 := mkQ (-393) 1345, V_unis := [mkQ (2306) 1827, mkQ (1337) 1233] },
  { xL := mkQ (7) 160, xR := mkQ (71) 1600, V1 := mkQ (1615) 1477, V2 := mkQ (2678) 1839, W2 := mkQ (2683) 1817, lam0 := mkQ (-362) 1245, V_unis := [mkQ (621) 493, mkQ (1681) 1554] }
]

private theorem ok1A_3_5 : checkBoxes siv1A (mkQ (63) 1600) (mkQ (71) 1600) boxes1A_3_5 = true := rfl

private theorem cov1A_3_5 : ∀ x ∈ Set.Icc ((mkQ (63) 1600 : ℚ) : ℝ) ((mkQ (71) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_3_5]) (siv1A_eq ▸ ok1A_3_5)

theorem cert1A_chunk3_covers : ∀ x ∈ Set.Icc ((mkQ (31) 1600 : ℚ) : ℝ) ((mkQ (71) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_3_1) cov1A_3_2) cov1A_3_3) cov1A_3_4) cov1A_3_5

end VPlusTetra
