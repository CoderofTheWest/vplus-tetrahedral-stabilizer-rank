/-
VPlusTetra.VPlusCert1B2
=======================
Certificate `standalone_rs_primary` — Region 2 chunk 2/6 (46 boxes: [183103/25000000, 1/40]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1B_2_1 : List BoxCert := [
  { xL := mkQ (183103) 25000000, xR := mkQ (373639) 50000000, V1 := mkQ (2117) 1949, V2 := mkQ (3007) 1948, W2 := mkQ (1509) 974, lam0 := mkQ (-564) 1387, V_unis := [mkQ (2103) 1426, mkQ (62) 45] },
  { xL := mkQ (373639) 50000000, xR := mkQ (23817) 3125000, V1 := mkQ (63) 58, V2 := mkQ (3014) 1953, W2 := mkQ (3050) 1969, lam0 := mkQ (-229) 564, V_unis := [mkQ (2297) 1559, mkQ (2218) 1613] },
  { xL := mkQ (23817) 3125000, xR := mkQ (77701) 10000000, V1 := mkQ (63) 58, V2 := mkQ (3041) 1971, W2 := mkQ (1747) 1128, lam0 := mkQ (-628) 1549, V_unis := [mkQ (1694) 1151, mkQ (129) 94] },
  { xL := mkQ (77701) 10000000, xR := mkQ (197969) 25000000, V1 := mkQ (2167) 1995, V2 := mkQ (2903) 1882, W2 := mkQ (1070) 691, lam0 := mkQ (-487) 1203, V_unis := [mkQ (1591) 1082, mkQ (993) 725] },
  { xL := mkQ (197969) 25000000, xR := mkQ (403371) 50000000, V1 := mkQ (1852) 1705, V2 := mkQ (987) 640, W2 := mkQ (980) 633, lam0 := mkQ (-268) 663, V_unis := [mkQ (2347) 1598, mkQ (797) 583] },
  { xL := mkQ (403371) 50000000, xR := mkQ (102701) 12500000, V1 := mkQ (1348) 1241, V2 := mkQ (3079) 1997, W2 := mkQ (2308) 1491, lam0 := mkQ (-312) 773, V_unis := [mkQ (2710) 1847, mkQ (543) 398] },
  { xL := mkQ (102701) 12500000, xR := mkQ (418237) 50000000, V1 := mkQ (2003) 1844, V2 := mkQ (911) 591, W2 := mkQ (1461) 944, lam0 := mkQ (-293) 727, V_unis := [mkQ (2681) 1829, mkQ (625) 459] },
  { xL := mkQ (418237) 50000000, xR := mkQ (42567) 5000000, V1 := mkQ (1625) 1496, V2 := mkQ (225) 146, W2 := mkQ (1877) 1213, lam0 := mkQ (-563) 1399, V_unis := [mkQ (1577) 1077, mkQ (1124) 827] }
]

private theorem ok1B_2_1 : checkBoxes siv1B (mkQ (183103) 25000000) (mkQ (42567) 5000000) boxes1B_2_1 = true := rfl

private theorem cov1B_2_1 : ∀ x ∈ Set.Icc ((mkQ (183103) 25000000 : ℚ) : ℝ) ((mkQ (42567) 5000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_2_1]) (siv1B_eq ▸ ok1B_2_1)

private def boxes1B_2_2 : List BoxCert := [
  { xL := mkQ (42567) 5000000, xR := mkQ (433103) 50000000, V1 := mkQ (2091) 1925, V2 := mkQ (473) 307, W2 := mkQ (1165) 753, lam0 := mkQ (-219) 545, V_unis := [mkQ (2424) 1657, mkQ (628) 463] },
  { xL := mkQ (433103) 50000000, xR := mkQ (55067) 6250000, V1 := mkQ (592) 545, V2 := mkQ (1451) 942, W2 := mkQ (2011) 1300, lam0 := mkQ (-518) 1291, V_unis := [mkQ (719) 492, mkQ (88) 65] },
  { xL := mkQ (55067) 6250000, xR := mkQ (447969) 50000000, V1 := mkQ (529) 487, V2 := mkQ (2792) 1813, W2 := mkQ (3033) 1961, lam0 := mkQ (-494) 1233, V_unis := [mkQ (2581) 1768, mkQ (1915) 1417] },
  { xL := mkQ (447969) 50000000, xR := mkQ (227701) 25000000, V1 := mkQ (466) 429, V2 := mkQ (505) 328, W2 := mkQ (2884) 1865, lam0 := mkQ (-799) 1997, V_unis := [mkQ (1912) 1311, mkQ (1264) 937] },
  { xL := mkQ (227701) 25000000, xR := mkQ (92567) 10000000, V1 := mkQ (1272) 1171, V2 := mkQ (1801) 1170, W2 := mkQ (1543) 998, lam0 := mkQ (-759) 1900, V_unis := [mkQ (118) 81, mkQ (649) 482] },
  { xL := mkQ (92567) 10000000, xR := mkQ (117567) 12500000, V1 := mkQ (1549) 1426, V2 := mkQ (1345) 874, W2 := mkQ (2648) 1713, lam0 := mkQ (-716) 1795, V_unis := [mkQ (473) 325, mkQ (2567) 1910] },
  { xL := mkQ (117567) 12500000, xR := mkQ (242567) 25000000, V1 := mkQ (340) 313, V2 := mkQ (1543) 1003, W2 := mkQ (17) 11, lam0 := mkQ (-759) 1907, V_unis := [mkQ (2831) 1948, mkQ (382) 285] },
  { xL := mkQ (242567) 25000000, xR := mkQ (1) 100, V1 := mkQ (894) 823, V2 := mkQ (469) 305, W2 := mkQ (791) 512, lam0 := mkQ (-327) 824, V_unis := [mkQ (715) 493, mkQ (1262) 945] }
]

private theorem ok1B_2_2 : checkBoxes siv1B (mkQ (42567) 5000000) (mkQ (1) 100) boxes1B_2_2 = true := rfl

private theorem cov1B_2_2 : ∀ x ∈ Set.Icc ((mkQ (42567) 5000000 : ℚ) : ℝ) ((mkQ (1) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_2_2]) (siv1B_eq ▸ ok1B_2_2)

private def boxes1B_2_3 : List BoxCert := [
  { xL := mkQ (1) 100, xR := mkQ (33) 3200, V1 := mkQ (1045) 962, V2 := mkQ (1019) 663, W2 := mkQ (2993) 1938, lam0 := mkQ (-419) 1059, V_unis := [mkQ (2655) 1834, mkQ (326) 245] },
  { xL := mkQ (33) 3200, xR := mkQ (17) 1600, V1 := mkQ (1624) 1495, V2 := mkQ (1951) 1270, W2 := mkQ (2518) 1631, lam0 := mkQ (-71) 180, V_unis := [mkQ (1927) 1334, mkQ (1046) 789] },
  { xL := mkQ (17) 1600, xR := mkQ (7) 640, V1 := mkQ (2077) 1912, V2 := mkQ (2251) 1466, W2 := mkQ (1480) 959, lam0 := mkQ (-733) 1864, V_unis := [mkQ (2452) 1701, mkQ (745) 564] },
  { xL := mkQ (7) 640, xR := mkQ (9) 800, V1 := mkQ (1523) 1402, V2 := mkQ (2563) 1670, W2 := mkQ (1191) 772, lam0 := mkQ (-463) 1181, V_unis := [mkQ (1781) 1238, mkQ (799) 607] },
  { xL := mkQ (9) 800, xR := mkQ (37) 3200, V1 := mkQ (1913) 1761, V2 := mkQ (925) 603, W2 := mkQ (2941) 1907, lam0 := mkQ (-521) 1333, V_unis := [mkQ (481) 335, mkQ (2134) 1627] },
  { xL := mkQ (37) 3200, xR := mkQ (19) 1600, V1 := mkQ (2089) 1923, V2 := mkQ (1153) 752, W2 := mkQ (1463) 949, lam0 := mkQ (-754) 1935, V_unis := [mkQ (2770) 1933, mkQ (949) 726] },
  { xL := mkQ (19) 1600, xR := mkQ (39) 3200, V1 := mkQ (151) 139, V2 := mkQ (2973) 1940, W2 := mkQ (2851) 1850, lam0 := mkQ (-425) 1094, V_unis := [mkQ (2839) 1985, mkQ (1679) 1289] },
  { xL := mkQ (39) 3200, xR := mkQ (1) 80, V1 := mkQ (1535) 1413, V2 := mkQ (2388) 1559, W2 := mkQ (1519) 986, lam0 := mkQ (-653) 1686, V_unis := [mkQ (1957) 1371, mkQ (2451) 1888] }
]

private theorem ok1B_2_3 : checkBoxes siv1B (mkQ (1) 100) (mkQ (1) 80) boxes1B_2_3 = true := rfl

private theorem cov1B_2_3 : ∀ x ∈ Set.Icc ((mkQ (1) 100 : ℚ) : ℝ) ((mkQ (1) 80 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_2_3]) (siv1B_eq ▸ ok1B_2_3)

private def boxes1B_2_4 : List BoxCert := [
  { xL := mkQ (1) 80, xR := mkQ (41) 3200, V1 := mkQ (390) 359, V2 := mkQ (2194) 1433, W2 := mkQ (2792) 1813, lam0 := mkQ (-719) 1862, V_unis := [mkQ (2305) 1618, mkQ (779) 602] },
  { xL := mkQ (41) 3200, xR := mkQ (21) 1600, V1 := mkQ (1107) 1019, V2 := mkQ (2906) 1899, W2 := mkQ (2791) 1813, lam0 := mkQ (-728) 1891, V_unis := [mkQ (2686) 1889, mkQ (2561) 1986] },
  { xL := mkQ (21) 1600, xR := mkQ (43) 3200, V1 := mkQ (1044) 961, V2 := mkQ (2718) 1777, W2 := mkQ (1999) 1299, lam0 := mkQ (-712) 1855, V_unis := [mkQ (606) 427, mkQ (815) 634] },
  { xL := mkQ (43) 3200, xR := mkQ (11) 800, V1 := mkQ (1874) 1725, V2 := mkQ (2865) 1874, W2 := mkQ (1826) 1187, lam0 := mkQ (-623) 1628, V_unis := [mkQ (1527) 1078, mkQ (1667) 1301] },
  { xL := mkQ (11) 800, xR := mkQ (23) 1600, V1 := mkQ (918) 845, V2 := mkQ (3054) 1999, W2 := mkQ (655) 426, lam0 := mkQ (-8) 21, V_unis := [mkQ (2497) 1768, mkQ (1121) 879] },
  { xL := mkQ (23) 1600, xR := mkQ (3) 200, V1 := mkQ (1207) 1111, V2 := mkQ (29) 19, W2 := mkQ (2890) 1881, lam0 := mkQ (-626) 1653, V_unis := [mkQ (2437) 1732, mkQ (2127) 1678] },
  { xL := mkQ (3) 200, xR := mkQ (1) 64, V1 := mkQ (1961) 1805, V2 := mkQ (1717) 1126, W2 := mkQ (1715) 1117, lam0 := mkQ (-579) 1538, V_unis := [mkQ (2138) 1525, mkQ (1420) 1127] },
  { xL := mkQ (1) 64, xR := mkQ (13) 800, V1 := mkQ (553) 509, V2 := mkQ (1269) 833, W2 := mkQ (2622) 1709, lam0 := mkQ (-561) 1499, V_unis := [mkQ (2312) 1655, mkQ (1597) 1275] }
]

private theorem ok1B_2_4 : checkBoxes siv1B (mkQ (1) 80) (mkQ (13) 800) boxes1B_2_4 = true := rfl

private theorem cov1B_2_4 : ∀ x ∈ Set.Icc ((mkQ (1) 80 : ℚ) : ℝ) ((mkQ (13) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_2_4]) (siv1B_eq ▸ ok1B_2_4)

private def boxes1B_2_5 : List BoxCert := [
  { xL := mkQ (13) 800, xR := mkQ (27) 1600, V1 := mkQ (1244) 1145, V2 := mkQ (242) 159, W2 := mkQ (1642) 1071, lam0 := mkQ (-237) 637, V_unis := [mkQ (2447) 1758, mkQ (2065) 1658] },
  { xL := mkQ (27) 1600, xR := mkQ (7) 400, V1 := mkQ (1985) 1827, V2 := mkQ (406) 267, W2 := mkQ (2128) 1389, lam0 := mkQ (-199) 538, V_unis := [mkQ (1147) 827, mkQ (1958) 1581] },
  { xL := mkQ (7) 400, xR := mkQ (29) 1600, V1 := mkQ (515) 474, V2 := mkQ (2341) 1541, W2 := mkQ (1707) 1115, lam0 := mkQ (-538) 1463, V_unis := [mkQ (1447) 1047, mkQ (1271) 1032] },
  { xL := mkQ (29) 1600, xR := mkQ (3) 160, V1 := mkQ (1394) 1283, V2 := mkQ (2219) 1462, W2 := mkQ (2893) 1891, lam0 := mkQ (-623) 1704, V_unis := [mkQ (1427) 1036, mkQ (381) 311] },
  { xL := mkQ (3) 160, xR := mkQ (31) 1600, V1 := mkQ (2122) 1953, V2 := mkQ (232) 153, W2 := mkQ (2524) 1651, lam0 := mkQ (-249) 685, V_unis := [mkQ (501) 365, mkQ (925) 759] },
  { xL := mkQ (31) 1600, xR := mkQ (1) 50, V1 := mkQ (1519) 1398, V2 := mkQ (1877) 1239, W2 := mkQ (1132) 741, lam0 := mkQ (-682) 1887, V_unis := [mkQ (197) 144, mkQ (1061) 875] },
  { xL := mkQ (1) 50, xR := mkQ (33) 1600, V1 := mkQ (979) 901, V2 := mkQ (1061) 701, W2 := mkQ (258) 169, lam0 := mkQ (-709) 1973, V_unis := [mkQ (1861) 1365, mkQ (1863) 1544] },
  { xL := mkQ (33) 1600, xR := mkQ (17) 800, V1 := mkQ (1669) 1536, V2 := mkQ (1119) 740, W2 := mkQ (2993) 1962, lam0 := mkQ (-601) 1682, V_unis := [mkQ (2048) 1507, mkQ (2340) 1949] }
]

private theorem ok1B_2_5 : checkBoxes siv1B (mkQ (13) 800) (mkQ (17) 800) boxes1B_2_5 = true := rfl

private theorem cov1B_2_5 : ∀ x ∈ Set.Icc ((mkQ (13) 800 : ℚ) : ℝ) ((mkQ (17) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_2_5]) (siv1B_eq ▸ ok1B_2_5)

private def boxes1B_2_6 : List BoxCert := [
  { xL := mkQ (17) 800, xR := mkQ (7) 320, V1 := mkQ (1079) 993, V2 := mkQ (1115) 738, W2 := mkQ (125) 82, lam0 := mkQ (-151) 425, V_unis := [mkQ (2529) 1867, mkQ (515) 431] },
  { xL := mkQ (7) 320, xR := mkQ (9) 400, V1 := mkQ (853) 785, V2 := mkQ (80) 53, W2 := mkQ (2902) 1905, lam0 := mkQ (-183) 518, V_unis := [mkQ (1430) 1059, mkQ (2079) 1748] },
  { xL := mkQ (9) 400, xR := mkQ (37) 1600, V1 := mkQ (301) 277, V2 := mkQ (2995) 1986, W2 := mkQ (2119) 1392, lam0 := mkQ (-176) 501, V_unis := [mkQ (1949) 1448, mkQ (103) 87] },
  { xL := mkQ (37) 1600, xR := mkQ (19) 800, V1 := mkQ (1116) 1027, V2 := mkQ (2792) 1853, W2 := mkQ (2227) 1464, lam0 := mkQ (-553) 1583, V_unis := [mkQ (2077) 1548, mkQ (33) 28] },
  { xL := mkQ (19) 800, xR := mkQ (39) 1600, V1 := mkQ (1868) 1719, V2 := mkQ (1117) 742, W2 := mkQ (605) 398, lam0 := mkQ (-173) 498, V_unis := [mkQ (2666) 1993, mkQ (2299) 1959] },
  { xL := mkQ (39) 1600, xR := mkQ (1) 40, V1 := mkQ (727) 669, V2 := mkQ (1125) 748, W2 := mkQ (2915) 1919, lam0 := mkQ (-674) 1951, V_unis := [mkQ (2367) 1775, mkQ (659) 564] }
]

private theorem ok1B_2_6 : checkBoxes siv1B (mkQ (17) 800) (mkQ (1) 40) boxes1B_2_6 = true := rfl

private theorem cov1B_2_6 : ∀ x ∈ Set.Icc ((mkQ (17) 800 : ℚ) : ℝ) ((mkQ (1) 40 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_2_6]) (siv1B_eq ▸ ok1B_2_6)

theorem cert1B_chunk2_covers : ∀ x ∈ Set.Icc ((mkQ (183103) 25000000 : ℚ) : ℝ) ((mkQ (1) 40 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1B_2_1) cov1B_2_2) cov1B_2_3) cov1B_2_4) cov1B_2_5) cov1B_2_6

end VPlusTetra
