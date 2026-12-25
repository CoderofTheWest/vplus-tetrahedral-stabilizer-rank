/-
VPlusTetra.VPlusCert1A1
=======================
Certificate `combined_rs_primary` — Region 2 chunk 1/8 (40 boxes: [1/100000000, 168237/25000000]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_1_1 : List BoxCert := [
  { xL := mkQ (1) 100000000, xR := mkQ (1) 50000000, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-443) 1026, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] },
  { xL := mkQ (1) 50000000, xR := mkQ (1) 25000000, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-443) 1026, V_unis := [mkQ (1923) 1240, mkQ (1923) 1240] },
  { xL := mkQ (1) 25000000, xR := mkQ (1) 12500000, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-655) 1517, V_unis := [mkQ (1923) 1240, mkQ (1923) 1240] },
  { xL := mkQ (1) 12500000, xR := mkQ (1) 6250000, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-655) 1517, V_unis := [mkQ (1923) 1240, mkQ (1923) 1240] },
  { xL := mkQ (1) 6250000, xR := mkQ (1) 3125000, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-655) 1517, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] },
  { xL := mkQ (1) 3125000, xR := mkQ (1) 1562500, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-212) 491, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] },
  { xL := mkQ (1) 1562500, xR := mkQ (1) 781250, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-405) 938, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] },
  { xL := mkQ (1) 781250, xR := mkQ (1) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-560) 1297, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] }
]

private theorem ok1A_1_1 : checkBoxes siv1A (mkQ (1) 100000000) (mkQ (1) 390625) boxes1A_1_1 = true := rfl

private theorem cov1A_1_1 : ∀ x ∈ Set.Icc ((mkQ (1) 100000000 : ℚ) : ℝ) ((mkQ (1) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_1_1]) (siv1A_eq ▸ ok1A_1_1)

private def boxes1A_1_2 : List BoxCert := [
  { xL := mkQ (1) 390625, xR := mkQ (2) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-794) 1839, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] },
  { xL := mkQ (2) 390625, xR := mkQ (4) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-623) 1443, V_unis := [mkQ (1735) 1119, mkQ (1735) 1119] },
  { xL := mkQ (4) 390625, xR := mkQ (8) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-433) 1003, V_unis := [mkQ (1735) 1119, mkQ (2947) 1901] },
  { xL := mkQ (8) 390625, xR := mkQ (12) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-739) 1712, V_unis := [mkQ (231) 149, mkQ (975) 629] },
  { xL := mkQ (12) 390625, xR := mkQ (16) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-669) 1550, V_unis := [mkQ (2947) 1901, mkQ (2800) 1807] },
  { xL := mkQ (16) 390625, xR := mkQ (24) 390625, V1 := mkQ (83) 76, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-643) 1490, V_unis := [mkQ (975) 629, mkQ (1241) 801] },
  { xL := mkQ (24) 390625, xR := mkQ (32) 390625, V1 := mkQ (2146) 1965, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-107) 248, V_unis := [mkQ (2974) 1919, mkQ (271) 175] },
  { xL := mkQ (32) 390625, xR := mkQ (48) 390625, V1 := mkQ (2146) 1965, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-719) 1667, V_unis := [mkQ (2800) 1807, mkQ (2574) 1663] }
]

private theorem ok1A_1_2 : checkBoxes siv1A (mkQ (1) 390625) (mkQ (48) 390625) boxes1A_1_2 = true := rfl

private theorem cov1A_1_2 : ∀ x ∈ Set.Icc ((mkQ (1) 390625 : ℚ) : ℝ) ((mkQ (48) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_1_2]) (siv1A_eq ▸ ok1A_1_2)

private def boxes1A_1_3 : List BoxCert := [
  { xL := mkQ (48) 390625, xR := mkQ (64) 390625, V1 := mkQ (2146) 1965, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-698) 1619, V_unis := [mkQ (2861) 1847, mkQ (2549) 1648] },
  { xL := mkQ (64) 390625, xR := mkQ (96) 390625, V1 := mkQ (1897) 1737, V2 := mkQ (31) 20, W2 := mkQ (31) 20, lam0 := mkQ (-620) 1439, V_unis := [mkQ (2883) 1862, mkQ (2798) 1811] },
  { xL := mkQ (96) 390625, xR := mkQ (128) 390625, V1 := mkQ (1399) 1281, V2 := mkQ (1412) 911, W2 := mkQ (31) 20, lam0 := mkQ (-353) 820, V_unis := [mkQ (1761) 1138, mkQ (2647) 1716] },
  { xL := mkQ (128) 390625, xR := mkQ (192) 390625, V1 := mkQ (2051) 1878, V2 := mkQ (2997) 1934, W2 := mkQ (2466) 1591, lam0 := mkQ (-764) 1777, V_unis := [mkQ (586) 379, mkQ (2572) 1671] },
  { xL := mkQ (192) 390625, xR := mkQ (256) 390625, V1 := mkQ (1553) 1422, V2 := mkQ (299) 193, W2 := mkQ (3011) 1943, lam0 := mkQ (-482) 1123, V_unis := [mkQ (1824) 1181, mkQ (1719) 1120] },
  { xL := mkQ (256) 390625, xR := mkQ (384) 390625, V1 := mkQ (1624) 1487, V2 := mkQ (1163) 751, W2 := mkQ (3083) 1990, lam0 := mkQ (-134) 313, V_unis := [mkQ (2897) 1879, mkQ (81) 53] },
  { xL := mkQ (384) 390625, xR := mkQ (512) 390625, V1 := mkQ (403) 369, V2 := mkQ (1085) 701, W2 := mkQ (477) 308, lam0 := mkQ (-32) 75, V_unis := [mkQ (3063) 1991, mkQ (2038) 1341] },
  { xL := mkQ (512) 390625, xR := mkQ (128) 78125, V1 := mkQ (320) 293, V2 := mkQ (2059) 1331, W2 := mkQ (2974) 1921, lam0 := mkQ (-327) 769, V_unis := [mkQ (1552) 1011, mkQ (201) 133] }
]

private theorem ok1A_1_3 : checkBoxes siv1A (mkQ (48) 390625) (mkQ (128) 78125) boxes1A_1_3 = true := rfl

private theorem cov1A_1_3 : ∀ x ∈ Set.Icc ((mkQ (48) 390625 : ℚ) : ℝ) ((mkQ (128) 78125 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_1_3]) (siv1A_eq ▸ ok1A_1_3)

private def boxes1A_1_4 : List BoxCert := [
  { xL := mkQ (128) 78125, xR := mkQ (768) 390625, V1 := mkQ (1825) 1671, V2 := mkQ (1659) 1073, W2 := mkQ (1871) 1209, lam0 := mkQ (-317) 748, V_unis := [mkQ (1046) 683, mkQ (935) 622] },
  { xL := mkQ (768) 390625, xR := mkQ (896) 390625, V1 := mkQ (1102) 1009, V2 := mkQ (1108) 717, W2 := mkQ (2995) 1936, lam0 := mkQ (-185) 438, V_unis := [mkQ (81) 53, mkQ (2937) 1964] },
  { xL := mkQ (896) 390625, xR := mkQ (1024) 390625, V1 := mkQ (2109) 1931, V2 := mkQ (1265) 819, W2 := mkQ (2731) 1766, lam0 := mkQ (-719) 1708, V_unis := [mkQ (1345) 882, mkQ (2554) 1717] },
  { xL := mkQ (1024) 390625, xR := mkQ (1152) 390625, V1 := mkQ (853) 781, V2 := mkQ (2984) 1933, W2 := mkQ (657) 425, lam0 := mkQ (-751) 1790, V_unis := [mkQ (388) 255, mkQ (1853) 1252] },
  { xL := mkQ (1152) 390625, xR := mkQ (256) 78125, V1 := mkQ (154) 141, V2 := mkQ (2964) 1921, W2 := mkQ (1482) 959, lam0 := mkQ (-281) 672, V_unis := [mkQ (2616) 1723, mkQ (2851) 1936] },
  { xL := mkQ (256) 78125, xR := mkQ (1408) 390625, V1 := mkQ (1528) 1399, V2 := mkQ (1445) 937, W2 := mkQ (2969) 1922, lam0 := mkQ (-701) 1682, V_unis := [mkQ (1465) 967, mkQ (1892) 1291] },
  { xL := mkQ (1408) 390625, xR := mkQ (1536) 390625, V1 := mkQ (379) 347, V2 := mkQ (2668) 1731, W2 := mkQ (2182) 1413, lam0 := mkQ (-27) 65, V_unis := [mkQ (2041) 1350, mkQ (1912) 1311] },
  { xL := mkQ (1536) 390625, xR := mkQ (1664) 390625, V1 := mkQ (1279) 1171, V2 := mkQ (1730) 1123, W2 := mkQ (1573) 1019, lam0 := mkQ (-662) 1599, V_unis := [mkQ (2043) 1354, mkQ (45) 31] }
]

private theorem ok1A_1_4 : checkBoxes siv1A (mkQ (128) 78125) (mkQ (1664) 390625) boxes1A_1_4 = true := rfl

private theorem cov1A_1_4 : ∀ x ∈ Set.Icc ((mkQ (128) 78125 : ℚ) : ℝ) ((mkQ (1664) 390625 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_1_4]) (siv1A_eq ▸ ok1A_1_4)

private def boxes1A_1_5 : List BoxCert := [
  { xL := mkQ (1664) 390625, xR := mkQ (1792) 390625, V1 := mkQ (971) 889, V2 := mkQ (659) 428, W2 := mkQ (2347) 1521, lam0 := mkQ (-359) 870, V_unis := [mkQ (1182) 785, mkQ (2663) 1843] },
  { xL := mkQ (1792) 390625, xR := mkQ (384) 78125, V1 := mkQ (1705) 1561, V2 := mkQ (1876) 1219, W2 := mkQ (1288) 835, lam0 := mkQ (-758) 1843, V_unis := [mkQ (2783) 1852, mkQ (2569) 1786] },
  { xL := mkQ (384) 78125, xR := mkQ (2048) 390625, V1 := mkQ (1693) 1550, V2 := mkQ (2801) 1821, W2 := mkQ (1121) 727, lam0 := mkQ (-817) 1993, V_unis := [mkQ (1375) 917, mkQ (1167) 815] },
  { xL := mkQ (2048) 390625, xR := mkQ (27701) 5000000, V1 := mkQ (1681) 1539, V2 := mkQ (2858) 1859, W2 := mkQ (911) 591, lam0 := mkQ (-85) 208, V_unis := [mkQ (2369) 1583, mkQ (298) 209] },
  { xL := mkQ (27701) 5000000, xR := mkQ (72969) 12500000, V1 := mkQ (1598) 1463, V2 := mkQ (2093) 1362, W2 := mkQ (339) 220, lam0 := mkQ (-416) 1021, V_unis := [mkQ (239) 160, mkQ (419) 295] },
  { xL := mkQ (72969) 12500000, xR := mkQ (153371) 25000000, V1 := mkQ (1515) 1387, V2 := mkQ (192) 125, W2 := mkQ (1163) 755, lam0 := mkQ (-808) 1989, V_unis := [mkQ (2881) 1932, mkQ (1433) 1013] },
  { xL := mkQ (153371) 25000000, xR := mkQ (40201) 6250000, V1 := mkQ (1219) 1116, V2 := mkQ (2980) 1941, W2 := mkQ (887) 576, lam0 := mkQ (-595) 1469, V_unis := [mkQ (2404) 1615, mkQ (2789) 1979] },
  { xL := mkQ (40201) 6250000, xR := mkQ (168237) 25000000, V1 := mkQ (2142) 1961, V2 := mkQ (1909) 1244, W2 := mkQ (1544) 1003, lam0 := mkQ (-21) 52, V_unis := [mkQ (939) 632, mkQ (1651) 1176] }
]

private theorem ok1A_1_5 : checkBoxes siv1A (mkQ (1664) 390625) (mkQ (168237) 25000000) boxes1A_1_5 = true := rfl

private theorem cov1A_1_5 : ∀ x ∈ Set.Icc ((mkQ (1664) 390625 : ℚ) : ℝ) ((mkQ (168237) 25000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_1_5]) (siv1A_eq ▸ ok1A_1_5)

theorem cert1A_chunk1_covers : ∀ x ∈ Set.Icc ((mkQ (1) 100000000 : ℚ) : ℝ) ((mkQ (168237) 25000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_1_1) cov1A_1_2) cov1A_1_3) cov1A_1_4) cov1A_1_5

end VPlusTetra
