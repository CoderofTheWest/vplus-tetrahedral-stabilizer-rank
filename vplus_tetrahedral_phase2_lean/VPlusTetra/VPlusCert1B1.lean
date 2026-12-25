/-
VPlusTetra.VPlusCert1B1
=======================
Certificate `standalone_rs_primary` — Region 2 chunk 1/6 (46 boxes: [1/100000000, 183103/25000000]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1B_1_1 : List BoxCert := [
  { xL := mkQ (1) 100000000, xR := mkQ (1) 50000000, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-79) 180, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 50000000, xR := mkQ (1) 25000000, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-79) 180, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 25000000, xR := mkQ (1) 12500000, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-79) 180, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 12500000, xR := mkQ (1) 6250000, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-79) 180, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 6250000, xR := mkQ (1) 3125000, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-79) 180, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 3125000, xR := mkQ (1) 1562500, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-79) 180, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 1562500, xR := mkQ (1) 781250, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-851) 1939, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (1) 781250, xR := mkQ (1) 390625, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-675) 1538, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] }
]

private theorem ok1B_1_1 : checkBoxes siv1B (mkQ (1) 100000000) (mkQ (1) 390625) boxes1B_1_1 = true := rfl

private theorem cov1B_1_1 : ∀ x ∈ Set.Icc ((mkQ (1) 100000000 : ℚ) : ℝ) ((mkQ (1) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_1_1]) (siv1B_eq ▸ ok1B_1_1)

private def boxes1B_1_2 : List BoxCert := [
  { xL := mkQ (1) 390625, xR := mkQ (2) 390625, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-779) 1775, V_unis := [mkQ (2648) 1695, mkQ (2648) 1695] },
  { xL := mkQ (2) 390625, xR := mkQ (4) 390625, V1 := mkQ (2147) 1977, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-567) 1292, V_unis := [mkQ (2648) 1695, mkQ (214) 137] },
  { xL := mkQ (4) 390625, xR := mkQ (6) 390625, V1 := mkQ (1806) 1663, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-721) 1643, V_unis := [mkQ (214) 137, mkQ (3016) 1931] },
  { xL := mkQ (6) 390625, xR := mkQ (8) 390625, V1 := mkQ (1806) 1663, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-839) 1912, V_unis := [mkQ (214) 137, mkQ (2828) 1811] },
  { xL := mkQ (8) 390625, xR := mkQ (12) 390625, V1 := mkQ (1465) 1349, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-842) 1919, V_unis := [mkQ (3016) 1931, mkQ (751) 481] },
  { xL := mkQ (12) 390625, xR := mkQ (16) 390625, V1 := mkQ (1465) 1349, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-605) 1379, V_unis := [mkQ (3016) 1931, mkQ (281) 180] },
  { xL := mkQ (16) 390625, xR := mkQ (24) 390625, V1 := mkQ (1124) 1035, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-690) 1573, V_unis := [mkQ (114) 73, mkQ (671) 430] },
  { xL := mkQ (24) 390625, xR := mkQ (32) 390625, V1 := mkQ (1907) 1756, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-389) 887, V_unis := [mkQ (509) 326, mkQ (911) 584] }
]

private theorem ok1B_1_2 : checkBoxes siv1B (mkQ (1) 390625) (mkQ (32) 390625) boxes1B_1_2 = true := rfl

private theorem cov1B_1_2 : ∀ x ∈ Set.Icc ((mkQ (1) 390625 : ℚ) : ℝ) ((mkQ (32) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_1_2]) (siv1B_eq ▸ ok1B_1_2)

private def boxes1B_1_3 : List BoxCert := [
  { xL := mkQ (32) 390625, xR := mkQ (48) 390625, V1 := mkQ (783) 721, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-719) 1640, V_unis := [mkQ (857) 549, mkQ (915) 587] },
  { xL := mkQ (48) 390625, xR := mkQ (64) 390625, V1 := mkQ (1225) 1128, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-227) 518, V_unis := [mkQ (2954) 1893, mkQ (1933) 1241] },
  { xL := mkQ (64) 390625, xR := mkQ (96) 390625, V1 := mkQ (442) 407, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-875) 1998, V_unis := [mkQ (733) 470, mkQ (2725) 1752] },
  { xL := mkQ (96) 390625, xR := mkQ (128) 390625, V1 := mkQ (1427) 1314, V2 := mkQ (3123) 2000, W2 := mkQ (3123) 2000, lam0 := mkQ (-466) 1065, V_unis := [mkQ (1136) 729, mkQ (1177) 758] },
  { xL := mkQ (128) 390625, xR := mkQ (192) 390625, V1 := mkQ (543) 500, V2 := mkQ (153) 98, W2 := mkQ (3123) 2000, lam0 := mkQ (-267) 611, V_unis := [mkQ (3028) 1945, mkQ (2503) 1616] },
  { xL := mkQ (192) 390625, xR := mkQ (256) 390625, V1 := mkQ (2134) 1965, V2 := mkQ (1528) 979, W2 := mkQ (1491) 955, lam0 := mkQ (-301) 690, V_unis := [mkQ (2621) 1686, mkQ (2749) 1781] },
  { xL := mkQ (256) 390625, xR := mkQ (384) 390625, V1 := mkQ (1250) 1151, V2 := mkQ (376) 241, W2 := mkQ (2399) 1537, lam0 := mkQ (-771) 1772, V_unis := [mkQ (1725) 1112, mkQ (966) 629] },
  { xL := mkQ (384) 390625, xR := mkQ (512) 390625, V1 := mkQ (101) 93, V2 := mkQ (92) 59, W2 := mkQ (1735) 1112, lam0 := mkQ (-431) 994, V_unis := [mkQ (2514) 1625, mkQ (447) 293] }
]

private theorem ok1B_1_3 : checkBoxes siv1B (mkQ (32) 390625) (mkQ (512) 390625) boxes1B_1_3 = true := rfl

private theorem cov1B_1_3 : ∀ x ∈ Set.Icc ((mkQ (32) 390625 : ℚ) : ℝ) ((mkQ (512) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_1_3]) (siv1B_eq ▸ ok1B_1_3)

private def boxes1B_1_4 : List BoxCert := [
  { xL := mkQ (512) 390625, xR := mkQ (128) 78125, V1 := mkQ (1275) 1174, V2 := mkQ (1133) 727, W2 := mkQ (2221) 1424, lam0 := mkQ (-436) 1009, V_unis := [mkQ (2424) 1571, mkQ (2471) 1630] },
  { xL := mkQ (128) 78125, xR := mkQ (768) 390625, V1 := mkQ (1237) 1139, V2 := mkQ (338) 217, W2 := mkQ (3059) 1962, lam0 := mkQ (-568) 1319, V_unis := [mkQ (1871) 1216, mkQ (2442) 1621] },
  { xL := mkQ (768) 390625, xR := mkQ (896) 390625, V1 := mkQ (833) 767, V2 := mkQ (1577) 1013, W2 := mkQ (3089) 1982, lam0 := mkQ (-524) 1221, V_unis := [mkQ (1719) 1120, mkQ (277) 185] },
  { xL := mkQ (896) 390625, xR := mkQ (1024) 390625, V1 := mkQ (631) 581, V2 := mkQ (459) 295, W2 := mkQ (927) 595, lam0 := mkQ (-139) 325, V_unis := [mkQ (476) 311, mkQ (2405) 1616] },
  { xL := mkQ (1024) 390625, xR := mkQ (1152) 390625, V1 := mkQ (1754) 1615, V2 := mkQ (1241) 798, W2 := mkQ (1154) 741, lam0 := mkQ (-809) 1898, V_unis := [mkQ (2560) 1677, mkQ (2761) 1866] },
  { xL := mkQ (1152) 390625, xR := mkQ (256) 78125, V1 := mkQ (1880) 1731, V2 := mkQ (973) 626, W2 := mkQ (1082) 695, lam0 := mkQ (-658) 1549, V_unis := [mkQ (1774) 1165, mkQ (153) 104] },
  { xL := mkQ (256) 78125, xR := mkQ (1408) 390625, V1 := mkQ (1249) 1150, V2 := mkQ (2397) 1543, W2 := mkQ (2227) 1431, lam0 := mkQ (-533) 1259, V_unis := [mkQ (2152) 1417, mkQ (2424) 1657] },
  { xL := mkQ (1408) 390625, xR := mkQ (1536) 390625, V1 := mkQ (2031) 1870, V2 := mkQ (1697) 1093, W2 := mkQ (1439) 925, lam0 := mkQ (-281) 666, V_unis := [mkQ (1539) 1016, mkQ (2725) 1873] }
]

private theorem ok1B_1_4 : checkBoxes siv1B (mkQ (512) 390625) (mkQ (1536) 390625) boxes1B_1_4 = true := rfl

private theorem cov1B_1_4 : ∀ x ∈ Set.Icc ((mkQ (512) 390625 : ℚ) : ℝ) ((mkQ (1536) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_1_4]) (siv1B_eq ▸ ok1B_1_4)

private def boxes1B_1_5 : List BoxCert := [
  { xL := mkQ (1536) 390625, xR := mkQ (1664) 390625, V1 := mkQ (555) 511, V2 := mkQ (2652) 1709, W2 := mkQ (1709) 1099, lam0 := mkQ (-201) 478, V_unis := [mkQ (2785) 1843, mkQ (2172) 1501] },
  { xL := mkQ (1664) 390625, xR := mkQ (1792) 390625, V1 := mkQ (1627) 1498, V2 := mkQ (2663) 1717, W2 := mkQ (1441) 927, lam0 := mkQ (-764) 1823, V_unis := [mkQ (915) 607, mkQ (2273) 1579] },
  { xL := mkQ (1792) 390625, xR := mkQ (384) 78125, V1 := mkQ (227) 209, V2 := mkQ (3091) 1994, W2 := mkQ (1916) 1233, lam0 := mkQ (-718) 1719, V_unis := [mkQ (845) 562, mkQ (1906) 1331] },
  { xL := mkQ (384) 78125, xR := mkQ (2048) 390625, V1 := mkQ (1778) 1637, V2 := mkQ (581) 375, W2 := mkQ (1499) 965, lam0 := mkQ (-823) 1977, V_unis := [mkQ (2998) 1999, mkQ (768) 539] },
  { xL := mkQ (2048) 390625, xR := mkQ (27701) 5000000, V1 := mkQ (290) 267, V2 := mkQ (2967) 1916, W2 := mkQ (2455) 1581, lam0 := mkQ (-771) 1858, V_unis := [mkQ (2246) 1501, mkQ (889) 627] },
  { xL := mkQ (27701) 5000000, xR := mkQ (72969) 12500000, V1 := mkQ (1349) 1242, V2 := mkQ (2461) 1590, W2 := mkQ (1262) 813, lam0 := mkQ (-688) 1663, V_unis := [mkQ (775) 519, mkQ (2815) 1994] },
  { xL := mkQ (72969) 12500000, xR := mkQ (153371) 25000000, V1 := mkQ (1185) 1091, V2 := mkQ (1691) 1093, W2 := mkQ (2593) 1671, lam0 := mkQ (-728) 1765, V_unis := [mkQ (1697) 1139, mkQ (1570) 1117] },
  { xL := mkQ (153371) 25000000, xR := mkQ (40201) 6250000, V1 := mkQ (479) 441, V2 := mkQ (2884) 1865, W2 := mkQ (2589) 1669, lam0 := mkQ (-359) 873, V_unis := [mkQ (1103) 742, mkQ (1699) 1214] }
]

private theorem ok1B_1_5 : checkBoxes siv1B (mkQ (1536) 390625) (mkQ (40201) 6250000) boxes1B_1_5 = true := rfl

private theorem cov1B_1_5 : ∀ x ∈ Set.Icc ((mkQ (1536) 390625 : ℚ) : ℝ) ((mkQ (40201) 6250000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_1_5]) (siv1B_eq ▸ ok1B_1_5)

private def boxes1B_1_6 : List BoxCert := [
  { xL := mkQ (40201) 6250000, xR := mkQ (329041) 50000000, V1 := mkQ (1147) 1056, V2 := mkQ (2059) 1332, W2 := mkQ (2883) 1859, lam0 := mkQ (-247) 602, V_unis := [mkQ (2777) 1871, mkQ (2638) 1891] },
  { xL := mkQ (329041) 50000000, xR := mkQ (168237) 25000000, V1 := mkQ (668) 615, V2 := mkQ (17) 11, W2 := mkQ (1825) 1177, lam0 := mkQ (-313) 764, V_unis := [mkQ (814) 549, mkQ (1239) 890] },
  { xL := mkQ (168237) 25000000, xR := mkQ (343907) 50000000, V1 := mkQ (794) 731, V2 := mkQ (2537) 1642, W2 := mkQ (1217) 785, lam0 := mkQ (-812) 1985, V_unis := [mkQ (2537) 1713, mkQ (2399) 1727] },
  { xL := mkQ (343907) 50000000, xR := mkQ (17567) 2500000, V1 := mkQ (1903) 1752, V2 := mkQ (777) 503, W2 := mkQ (2928) 1889, lam0 := mkQ (-560) 1371, V_unis := [mkQ (2416) 1633, mkQ (61) 44] },
  { xL := mkQ (17567) 2500000, xR := mkQ (358773) 50000000, V1 := mkQ (1235) 1137, V2 := mkQ (1027) 665, W2 := mkQ (1525) 984, lam0 := mkQ (-582) 1427, V_unis := [mkQ (2297) 1554, mkQ (1631) 1179] },
  { xL := mkQ (358773) 50000000, xR := mkQ (183103) 25000000, V1 := mkQ (1676) 1543, V2 := mkQ (3037) 1967, W2 := mkQ (2377) 1534, lam0 := mkQ (-90) 221, V_unis := [mkQ (2377) 1610, mkQ (1625) 1177] }
]

private theorem ok1B_1_6 : checkBoxes siv1B (mkQ (40201) 6250000) (mkQ (183103) 25000000) boxes1B_1_6 = true := rfl

private theorem cov1B_1_6 : ∀ x ∈ Set.Icc ((mkQ (40201) 6250000 : ℚ) : ℝ) ((mkQ (183103) 25000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1B_valid spec1B_Kmax_lt qS1B_mem qN1B_mem (by simp [boxes1B_1_6]) (siv1B_eq ▸ ok1B_1_6)

theorem cert1B_chunk1_covers : ∀ x ∈ Set.Icc ((mkQ (1) 100000000 : ℚ) : ℝ) ((mkQ (183103) 25000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1B tr x ∧ psiTilted spec1B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1B_1_1) cov1B_1_2) cov1B_1_3) cov1B_1_4) cov1B_1_5) cov1B_1_6

end VPlusTetra
