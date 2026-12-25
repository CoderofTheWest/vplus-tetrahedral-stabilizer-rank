/-
VPlusTetra.VPlusCert1B3
=======================
Certificate `standalone_rs_primary` — Region 2 chunk 3/6 (46 boxes: [1/40, 7/80]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1B_3_1 : List BoxCert := [
  { xL := mkQ (1) 40, xR := mkQ (21) 800, V1 := mkQ (1015) 934, V2 := mkQ (2582) 1719, W2 := mkQ (2097) 1382, lam0 := mkQ (-517) 1509, V_unis := [mkQ (1933) 1456, mkQ (2089) 1799] },
  { xL := mkQ (21) 800, xR := mkQ (11) 400, V1 := mkQ (2167) 1994, V2 := mkQ (1201) 801, W2 := mkQ (1844) 1217, lam0 := mkQ (-592) 1747, V_unis := [mkQ (516) 391, mkQ (2109) 1831] },
  { xL := mkQ (11) 400, xR := mkQ (23) 800, V1 := mkQ (1177) 1083, V2 := mkQ (2064) 1379, W2 := mkQ (174) 115, lam0 := mkQ (-661) 1972, V_unis := [mkQ (2418) 1843, mkQ (8) 7] },
  { xL := mkQ (23) 800, xR := mkQ (3) 100, V1 := mkQ (1139) 1048, V2 := mkQ (2924) 1957, W2 := mkQ (2771) 1834, lam0 := mkQ (-569) 1716, V_unis := [mkQ (651) 499, mkQ (76) 67] },
  { xL := mkQ (3) 100, xR := mkQ (1) 32, V1 := mkQ (2127) 1957, V2 := mkQ (88) 59, W2 := mkQ (2672) 1771, lam0 := mkQ (-455) 1387, V_unis := [mkQ (2518) 1941, mkQ (2053) 1823] },
  { xL := mkQ (1) 32, xR := mkQ (13) 400, V1 := mkQ (1801) 1657, V2 := mkQ (2689) 1806, W2 := mkQ (1811) 1202, lam0 := mkQ (-37) 114, V_unis := [mkQ (1995) 1546, mkQ (2142) 1915] },
  { xL := mkQ (13) 400, xR := mkQ (27) 800, V1 := mkQ (2163) 1990, V2 := mkQ (1421) 956, W2 := mkQ (2848) 1893, lam0 := mkQ (-211) 657, V_unis := [mkQ (2114) 1647, mkQ (1793) 1614] },
  { xL := mkQ (27) 800, xR := mkQ (7) 200, V1 := mkQ (2162) 1989, V2 := mkQ (1009) 680, W2 := mkQ (2877) 1915, lam0 := mkQ (-457) 1438, V_unis := [mkQ (2209) 1730, mkQ (1573) 1425] }
]

private theorem ok1B_3_1 : checkBoxes siv1B (mkQ (1) 40) (mkQ (7) 200) boxes1B_3_1 = true := rfl

private theorem cov1B_3_1 : ∀ x ∈ Set.Icc ((mkQ (1) 40 : ℚ) : ℝ) ((mkQ (7) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_3_1]) (siv1B_eq ▸ ok1B_3_1)

private def boxes1B_3_2 : List BoxCert := [
  { xL := mkQ (7) 200, xR := mkQ (29) 800, V1 := mkQ (837) 770, V2 := mkQ (2582) 1743, W2 := mkQ (2999) 1999, lam0 := mkQ (-518) 1647, V_unis := [mkQ (1114) 877, mkQ (2059) 1877] },
  { xL := mkQ (29) 800, xR := mkQ (3) 80, V1 := mkQ (512) 471, V2 := mkQ (2829) 1913, W2 := mkQ (1188) 793, lam0 := mkQ (-541) 1738, V_unis := [mkQ (1384) 1095, mkQ (1048) 961] },
  { xL := mkQ (3) 80, xR := mkQ (31) 800, V1 := mkQ (1835) 1688, V2 := mkQ (1813) 1228, W2 := mkQ (2633) 1760, lam0 := mkQ (-175) 568, V_unis := [mkQ (2084) 1657, mkQ (1571) 1449] },
  { xL := mkQ (31) 800, xR := mkQ (1) 25, V1 := mkQ (287) 264, V2 := mkQ (1045) 709, W2 := mkQ (2689) 1800, lam0 := mkQ (-484) 1587, V_unis := [mkQ (940) 751, mkQ (2003) 1858] },
  { xL := mkQ (1) 25, xR := mkQ (33) 800, V1 := mkQ (2108) 1939, V2 := mkQ (696) 473, W2 := mkQ (1553) 1041, lam0 := mkQ (-461) 1527, V_unis := [mkQ (2084) 1673, mkQ (1230) 1147] },
  { xL := mkQ (33) 800, xR := mkQ (17) 400, V1 := mkQ (1783) 1640, V2 := mkQ (2659) 1810, W2 := mkQ (1518) 1019, lam0 := mkQ (-81) 271, V_unis := [mkQ (1970) 1589, mkQ (1422) 1333] },
  { xL := mkQ (17) 400, xR := mkQ (7) 160, V1 := mkQ (860) 791, V2 := mkQ (2923) 1993, W2 := mkQ (2941) 1977, lam0 := mkQ (-588) 1987, V_unis := [mkQ (2113) 1712, mkQ (1883) 1774] },
  { xL := mkQ (7) 160, xR := mkQ (9) 200, V1 := mkQ (760) 699, V2 := mkQ (1659) 1133, W2 := mkQ (2059) 1386, lam0 := mkQ (-477) 1628, V_unis := [mkQ (1424) 1159, mkQ (2044) 1935] }
]

private theorem ok1B_3_2 : checkBoxes siv1B (mkQ (7) 200) (mkQ (9) 200) boxes1B_3_2 = true := rfl

private theorem cov1B_3_2 : ∀ x ∈ Set.Icc ((mkQ (7) 200 : ℚ) : ℝ) ((mkQ (9) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_3_2]) (siv1B_eq ▸ ok1B_3_2)

private def boxes1B_3_3 : List BoxCert := [
  { xL := mkQ (9) 200, xR := mkQ (37) 800, V1 := mkQ (2167) 1993, V2 := mkQ (2687) 1838, W2 := mkQ (2869) 1934, lam0 := mkQ (-562) 1937, V_unis := [mkQ (1935) 1582, mkQ (2070) 1969] },
  { xL := mkQ (37) 800, xR := mkQ (19) 400, V1 := mkQ (1108) 1019, V2 := mkQ (343) 235, W2 := mkQ (1794) 1211, lam0 := mkQ (-514) 1789, V_unis := [mkQ (2269) 1863, mkQ (1977) 1889] },
  { xL := mkQ (19) 400, xR := mkQ (39) 800, V1 := mkQ (112) 103, V2 := mkQ (2129) 1461, W2 := mkQ (1537) 1039, lam0 := mkQ (-451) 1585, V_unis := [mkQ (1277) 1053, mkQ (1960) 1881] },
  { xL := mkQ (39) 800, xR := mkQ (1) 20, V1 := mkQ (311) 286, V2 := mkQ (355) 244, W2 := mkQ (1461) 989, lam0 := mkQ (-485) 1721, V_unis := [mkQ (2052) 1699, mkQ (1686) 1625] },
  { xL := mkQ (1) 20, xR := mkQ (41) 800, V1 := mkQ (1629) 1498, V2 := mkQ (1547) 1065, W2 := mkQ (1698) 1151, lam0 := mkQ (-465) 1666, V_unis := [mkQ (89) 74, mkQ (1179) 1141] },
  { xL := mkQ (41) 800, xR := mkQ (21) 400, V1 := mkQ (2051) 1886, V2 := mkQ (1855) 1279, W2 := mkQ (2005) 1361, lam0 := mkQ (-543) 1964, V_unis := [mkQ (1023) 854, mkQ (1231) 1196] },
  { xL := mkQ (21) 400, xR := mkQ (43) 800, V1 := mkQ (584) 537, V2 := mkQ (2773) 1915, W2 := mkQ (1555) 1057, lam0 := mkQ (-459) 1676, V_unis := [mkQ (661) 554, mkQ (607) 592] },
  { xL := mkQ (43) 800, xR := mkQ (11) 200, V1 := mkQ (2037) 1873, V2 := mkQ (467) 323, W2 := mkQ (999) 680, lam0 := mkQ (-191) 704, V_unis := [mkQ (990) 833, mkQ (1949) 1908] }
]

private theorem ok1B_3_3 : checkBoxes siv1B (mkQ (9) 200) (mkQ (11) 200) boxes1B_3_3 = true := rfl

private theorem cov1B_3_3 : ∀ x ∈ Set.Icc ((mkQ (9) 200 : ℚ) : ℝ) ((mkQ (11) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_3_3]) (siv1B_eq ▸ ok1B_3_3)

private def boxes1B_3_4 : List BoxCert := [
  { xL := mkQ (11) 200, xR := mkQ (9) 160, V1 := mkQ (1552) 1427, V2 := mkQ (1676) 1161, W2 := mkQ (1693) 1154, lam0 := mkQ (-490) 1823, V_unis := [mkQ (103) 87, mkQ (1994) 1959] },
  { xL := mkQ (9) 160, xR := mkQ (23) 400, V1 := mkQ (1328) 1221, V2 := mkQ (1953) 1355, W2 := mkQ (2577) 1759, lam0 := mkQ (-437) 1641, V_unis := [mkQ (1105) 937, mkQ (637) 628] },
  { xL := mkQ (23) 400, xR := mkQ (47) 800, V1 := mkQ (1923) 1768, V2 := mkQ (2861) 1988, W2 := mkQ (2512) 1717, lam0 := mkQ (-119) 451, V_unis := [mkQ (2197) 1870, mkQ (652) 645] },
  { xL := mkQ (47) 800, xR := mkQ (3) 50, V1 := mkQ (1513) 1391, V2 := mkQ (1447) 1007, W2 := mkQ (2551) 1746, lam0 := mkQ (-40) 153, V_unis := [mkQ (2174) 1857, mkQ (1994) 1979] },
  { xL := mkQ (3) 50, xR := mkQ (49) 800, V1 := mkQ (781) 718, V2 := mkQ (1462) 1019, W2 := mkQ (944) 647, lam0 := mkQ (-243) 938, V_unis := [mkQ (1921) 1647, mkQ (1811) 1803] },
  { xL := mkQ (49) 800, xR := mkQ (1) 16, V1 := mkQ (1549) 1424, V2 := mkQ (1434) 1001, W2 := mkQ (1983) 1361, lam0 := mkQ (-124) 483, V_unis := [mkQ (2013) 1732, mkQ (650) 649] },
  { xL := mkQ (1) 16, xR := mkQ (51) 800, V1 := mkQ (2143) 1970, V2 := mkQ (2848) 1991, W2 := mkQ (1733) 1191, lam0 := mkQ (-461) 1812, V_unis := [mkQ (842) 727, mkQ (649) 650] },
  { xL := mkQ (51) 800, xR := mkQ (13) 200, V1 := mkQ (1845) 1696, V2 := mkQ (2381) 1667, W2 := mkQ (2075) 1428, lam0 := mkQ (-469) 1860, V_unis := [mkQ (1071) 928, mkQ (1167) 1172] }
]

private theorem ok1B_3_4 : checkBoxes siv1B (mkQ (11) 200) (mkQ (13) 200) boxes1B_3_4 = true := rfl

private theorem cov1B_3_4 : ∀ x ∈ Set.Icc ((mkQ (11) 200 : ℚ) : ℝ) ((mkQ (13) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_3_4]) (siv1B_eq ▸ ok1B_3_4)

private def boxes1B_3_5 : List BoxCert := [
  { xL := mkQ (13) 200, xR := mkQ (53) 800, V1 := mkQ (557) 512, V2 := mkQ (2771) 1943, W2 := mkQ (1039) 716, lam0 := mkQ (-499) 1997, V_unis := [mkQ (834) 725, mkQ (1868) 1881] },
  { xL := mkQ (53) 800, xR := mkQ (27) 400, V1 := mkQ (1559) 1433, V2 := mkQ (1219) 856, W2 := mkQ (2707) 1868, lam0 := mkQ (-458) 1849, V_unis := [mkQ (1903) 1660, mkQ (413) 417] },
  { xL := mkQ (27) 400, xR := mkQ (11) 160, V1 := mkQ (2016) 1853, V2 := mkQ (1075) 756, W2 := mkQ (2793) 1930, lam0 := mkQ (-316) 1287, V_unis := [mkQ (1962) 1717, mkQ (1627) 1647] },
  { xL := mkQ (11) 160, xR := mkQ (7) 100, V1 := mkQ (136) 125, V2 := mkQ (1072) 755, W2 := mkQ (409) 283, lam0 := mkQ (-340) 1397, V_unis := [mkQ (41) 36, mkQ (750) 761] },
  { xL := mkQ (7) 100, xR := mkQ (57) 800, V1 := mkQ (1137) 1045, V2 := mkQ (526) 371, W2 := mkQ (2709) 1877, lam0 := mkQ (-373) 1546, V_unis := [mkQ (1738) 1531, mkQ (1464) 1489] },
  { xL := mkQ (57) 800, xR := mkQ (29) 400, V1 := mkQ (803) 738, V2 := mkQ (2057) 1453, W2 := mkQ (2861) 1985, lam0 := mkQ (-326) 1363, V_unis := [mkQ (2095) 1851, mkQ (1601) 1632] },
  { xL := mkQ (29) 400, xR := mkQ (59) 800, V1 := mkQ (2087) 1918, V2 := mkQ (2645) 1871, W2 := mkQ (2814) 1955, lam0 := mkQ (-419) 1767, V_unis := [mkQ (2253) 1997, mkQ (1621) 1656] },
  { xL := mkQ (59) 800, xR := mkQ (3) 40, V1 := mkQ (1864) 1713, V2 := mkQ (1334) 945, W2 := mkQ (1321) 919, lam0 := mkQ (-359) 1527, V_unis := [mkQ (820) 729, mkQ (464) 475] }
]

private theorem ok1B_3_5 : checkBoxes siv1B (mkQ (13) 200) (mkQ (3) 40) boxes1B_3_5 = true := rfl

private theorem cov1B_3_5 : ∀ x ∈ Set.Icc ((mkQ (13) 200 : ℚ) : ℝ) ((mkQ (3) 40 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_3_5]) (siv1B_eq ▸ ok1B_3_5)

private def boxes1B_3_6 : List BoxCert := [
  { xL := mkQ (3) 40, xR := mkQ (61) 800, V1 := mkQ (654) 601, V2 := mkQ (265) 188, W2 := mkQ (2673) 1862, lam0 := mkQ (-31) 133, V_unis := [mkQ (786) 701, mkQ (193) 198] },
  { xL := mkQ (61) 800, xR := mkQ (31) 400, V1 := mkQ (2171) 1995, V2 := mkQ (2307) 1639, W2 := mkQ (162) 113, lam0 := mkQ (-419) 1813, V_unis := [mkQ (417) 373, mkQ (1865) 1917] },
  { xL := mkQ (31) 400, xR := mkQ (2) 25, V1 := mkQ (1467) 1348, V2 := mkQ (1111) 791, W2 := mkQ (475) 332, lam0 := mkQ (-89) 390, V_unis := [mkQ (1635) 1469, mkQ (617) 636] },
  { xL := mkQ (2) 25, xR := mkQ (33) 400, V1 := mkQ (271) 249, V2 := mkQ (881) 629, W2 := mkQ (2236) 1567, lam0 := mkQ (-193) 860, V_unis := [mkQ (2197) 1985, mkQ (959) 992] },
  { xL := mkQ (33) 400, xR := mkQ (17) 200, V1 := mkQ (997) 916, V2 := mkQ (1088) 779, W2 := mkQ (2667) 1874, lam0 := mkQ (-292) 1323, V_unis := [mkQ (1137) 1033, mkQ (611) 634] },
  { xL := mkQ (17) 200, xR := mkQ (7) 80, V1 := mkQ (1316) 1209, V2 := mkQ (2053) 1474, W2 := mkQ (951) 670, lam0 := mkQ (-307) 1414, V_unis := [mkQ (1097) 1002, mkQ (956) 995] }
]

private theorem ok1B_3_6 : checkBoxes siv1B (mkQ (3) 40) (mkQ (7) 80) boxes1B_3_6 = true := rfl

private theorem cov1B_3_6 : ∀ x ∈ Set.Icc ((mkQ (3) 40 : ℚ) : ℝ) ((mkQ (7) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_3_6]) (siv1B_eq ▸ ok1B_3_6)

theorem cert1B_chunk3_covers : ∀ x ∈ Set.Icc ((mkQ (1) 40 : ℚ) : ℝ) ((mkQ (7) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1B_3_1) cov1B_3_2) cov1B_3_3) cov1B_3_4) cov1B_3_5) cov1B_3_6

end VPlusTetra
