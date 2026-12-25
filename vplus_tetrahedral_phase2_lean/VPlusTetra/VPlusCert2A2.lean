/-
VPlusTetra.VPlusCert2A2
=======================
Certificate `combined_pure1pool` — Region 2 chunk 2/6 (45 boxes: [7/640, 21/400]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2A_2_1 : List BoxCert := [
  { xL := mkQ (7) 640, xR := mkQ (9) 800, V1 := mkQ (1918) 1747, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2897) 1896, mkQ (2255) 1557, mkQ (2345) 1758] },
  { xL := mkQ (9) 800, xR := mkQ (37) 3200, V1 := mkQ (729) 664, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2847) 1864, mkQ (1456) 1007, mkQ (2602) 1957] },
  { xL := mkQ (37) 3200, xR := mkQ (19) 1600, V1 := mkQ (157) 143, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (455) 298, mkQ (599) 415, mkQ (2203) 1662] },
  { xL := mkQ (19) 1600, xR := mkQ (39) 3200, V1 := mkQ (841) 766, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (850) 557, mkQ (2206) 1531, mkQ (691) 523] },
  { xL := mkQ (39) 3200, xR := mkQ (1) 80, V1 := mkQ (2007) 1828, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1109) 727, mkQ (1109) 771, mkQ (2530) 1921] },
  { xL := mkQ (1) 80, xR := mkQ (41) 3200, V1 := mkQ (796) 725, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1345) 882, mkQ (1768) 1231, mkQ (805) 613] },
  { xL := mkQ (41) 3200, xR := mkQ (21) 1600, V1 := mkQ (1973) 1797, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1861) 1221, mkQ (529) 369, mkQ (72) 55] },
  { xL := mkQ (21) 1600, xR := mkQ (11) 800, V1 := mkQ (1289) 1174, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2891) 1898, mkQ (2839) 1985, mkQ (533) 409] },
  { xL := mkQ (11) 800, xR := mkQ (23) 1600, V1 := mkQ (1356) 1235, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (557) 366, mkQ (345) 242, mkQ (995) 768] },
  { xL := mkQ (23) 1600, xR := mkQ (3) 200, V1 := mkQ (493) 449, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1983) 1304, mkQ (1931) 1359, mkQ (2114) 1641] }
]

private theorem ok2A_2_1 : checkBoxes siv2A (mkQ (7) 640) (mkQ (3) 200) boxes2A_2_1 = true := rfl

private theorem cov2A_2_1 : ∀ x ∈ Set.Icc ((mkQ (7) 640 : ℚ) : ℝ) ((mkQ (3) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_2_1]) (siv2A_eq ▸ ok2A_2_1)

private def boxes2A_2_2 : List BoxCert := [
  { xL := mkQ (3) 200, xR := mkQ (1) 64, V1 := mkQ (885) 806, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2840) 1869, mkQ (1527) 1078, mkQ (2557) 1996] },
  { xL := mkQ (1) 64, xR := mkQ (13) 800, V1 := mkQ (56) 51, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2649) 1745, mkQ (2026) 1435, mkQ (1678) 1317] },
  { xL := mkQ (13) 800, xR := mkQ (27) 1600, V1 := mkQ (1411) 1285, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (581) 383, mkQ (791) 562, mkQ (2356) 1859] },
  { xL := mkQ (27) 1600, xR := mkQ (7) 400, V1 := mkQ (1825) 1662, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2989) 1972, mkQ (1771) 1262, mkQ (1963) 1557] },
  { xL := mkQ (7) 400, xR := mkQ (29) 1600, V1 := mkQ (1959) 1784, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2758) 1821, mkQ (256) 183, mkQ (2125) 1694] },
  { xL := mkQ (29) 1600, xR := mkQ (3) 160, V1 := mkQ (291) 265, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2385) 1576, mkQ (2314) 1659, mkQ (1695) 1358] },
  { xL := mkQ (3) 160, xR := mkQ (31) 1600, V1 := mkQ (2059) 1875, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2041) 1350, mkQ (1150) 827, mkQ (1961) 1579] },
  { xL := mkQ (31) 1600, xR := mkQ (1) 50, V1 := mkQ (2081) 1895, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1201) 795, mkQ (61) 44, mkQ (707) 572] },
  { xL := mkQ (1) 50, xR := mkQ (33) 1600, V1 := mkQ (481) 438, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (80) 53, mkQ (875) 633, mkQ (1384) 1125] },
  { xL := mkQ (33) 1600, xR := mkQ (17) 800, V1 := mkQ (1823) 1660, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (994) 659, mkQ (244) 177, mkQ (1631) 1332] }
]

private theorem ok2A_2_2 : checkBoxes siv2A (mkQ (3) 200) (mkQ (17) 800) boxes2A_2_2 = true := rfl

private theorem cov2A_2_2 : ∀ x ∈ Set.Icc ((mkQ (3) 200 : ℚ) : ℝ) ((mkQ (17) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_2_2]) (siv2A_eq ▸ ok2A_2_2)

private def boxes2A_2_3 : List BoxCert := [
  { xL := mkQ (17) 800, xR := mkQ (9) 400, V1 := mkQ (1174) 1069, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2442) 1621, mkQ (1514) 1103, mkQ (2181) 1793] },
  { xL := mkQ (9) 400, xR := mkQ (19) 800, V1 := mkQ (1643) 1496, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2742) 1823, mkQ (2248) 1647, mkQ (1605) 1331] },
  { xL := mkQ (19) 800, xR := mkQ (1) 40, V1 := mkQ (2134) 1943, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (985) 656, mkQ (2442) 1799, mkQ (336) 281] },
  { xL := mkQ (1) 40, xR := mkQ (21) 800, V1 := mkQ (927) 844, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2646) 1765, mkQ (2696) 1997, mkQ (2327) 1962] },
  { xL := mkQ (21) 800, xR := mkQ (11) 400, V1 := mkQ (882) 803, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (744) 497, mkQ (2459) 1831, mkQ (1350) 1147] },
  { xL := mkQ (11) 400, xR := mkQ (23) 800, V1 := mkQ (904) 823, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1499) 1003, mkQ (167) 125, mkQ (709) 607] },
  { xL := mkQ (23) 800, xR := mkQ (3) 100, V1 := mkQ (1997) 1818, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (852) 571, mkQ (1405) 1057, mkQ (1256) 1083] },
  { xL := mkQ (3) 100, xR := mkQ (1) 32, V1 := mkQ (2197) 2000, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1697) 1139, mkQ (41) 31, mkQ (1253) 1088] },
  { xL := mkQ (1) 32, xR := mkQ (13) 400, V1 := mkQ (301) 274, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2554) 1717, mkQ (2461) 1870, mkQ (2179) 1905] },
  { xL := mkQ (13) 400, xR := mkQ (27) 800, V1 := mkQ (1315) 1197, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2672) 1799, mkQ (2579) 1969, mkQ (25) 22] }
]

private theorem ok2A_2_3 : checkBoxes siv2A (mkQ (17) 800) (mkQ (27) 800) boxes2A_2_3 = true := rfl

private theorem cov2A_2_3 : ∀ x ∈ Set.Icc ((mkQ (17) 800 : ℚ) : ℝ) ((mkQ (27) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_2_3]) (siv2A_eq ▸ ok2A_2_3)

private def boxes2A_2_4 : List BoxCert := [
  { xL := mkQ (27) 800, xR := mkQ (7) 200, V1 := mkQ (557) 507, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1167) 787, mkQ (2005) 1538, mkQ (1950) 1727] },
  { xL := mkQ (7) 200, xR := mkQ (29) 800, V1 := mkQ (2049) 1865, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (114) 77, mkQ (894) 689, mkQ (2045) 1822] },
  { xL := mkQ (29) 800, xR := mkQ (3) 80, V1 := mkQ (1436) 1307, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2287) 1547, mkQ (31) 24, mkQ (1399) 1254] },
  { xL := mkQ (3) 80, xR := mkQ (31) 800, V1 := mkQ (523) 476, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2357) 1597, mkQ (1003) 780, mkQ (1503) 1355] },
  { xL := mkQ (31) 800, xR := mkQ (1) 25, V1 := mkQ (990) 901, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2846) 1931, mkQ (754) 589, mkQ (1422) 1289] },
  { xL := mkQ (1) 25, xR := mkQ (33) 800, V1 := mkQ (1768) 1609, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2606) 1771, mkQ (1861) 1460, mkQ (2066) 1883] },
  { xL := mkQ (33) 800, xR := mkQ (17) 400, V1 := mkQ (289) 263, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (692) 471, mkQ (514) 405, mkQ (2162) 1981] },
  { xL := mkQ (17) 400, xR := mkQ (7) 160, V1 := mkQ (100) 91, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2051) 1398, mkQ (2295) 1816, mkQ (1973) 1817] },
  { xL := mkQ (7) 160, xR := mkQ (9) 200, V1 := mkQ (311) 283, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1440) 983, mkQ (2516) 1999, mkQ (362) 335] },
  { xL := mkQ (9) 200, xR := mkQ (37) 800, V1 := mkQ (1399) 1273, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2893) 1978, mkQ (2310) 1843, mkQ (157) 146] }
]

private theorem ok2A_2_4 : checkBoxes siv2A (mkQ (27) 800) (mkQ (37) 800) boxes2A_2_4 = true := rfl

private theorem cov2A_2_4 : ∀ x ∈ Set.Icc ((mkQ (27) 800 : ℚ) : ℝ) ((mkQ (37) 800 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_2_4]) (siv2A_eq ▸ ok2A_2_4)

private def boxes2A_2_5 : List BoxCert := [
  { xL := mkQ (37) 800, xR := mkQ (19) 400, V1 := mkQ (1121) 1020, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2727) 1867, mkQ (2458) 1969, mkQ (1807) 1688] },
  { xL := mkQ (19) 400, xR := mkQ (39) 800, V1 := mkQ (1986) 1807, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1912) 1311, mkQ (2155) 1733, mkQ (926) 869] },
  { xL := mkQ (39) 800, xR := mkQ (1) 20, V1 := mkQ (122) 111, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1899) 1304, mkQ (2097) 1693, mkQ (1287) 1213] },
  { xL := mkQ (1) 20, xR := mkQ (41) 800, V1 := mkQ (2173) 1977, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (237) 163, mkQ (2210) 1791, mkQ (1289) 1220] },
  { xL := mkQ (41) 800, xR := mkQ (21) 400, V1 := mkQ (1474) 1341, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1873) 1290, mkQ (697) 567, mkQ (1955) 1858] }
]

private theorem ok2A_2_5 : checkBoxes siv2A (mkQ (37) 800) (mkQ (21) 400) boxes2A_2_5 = true := rfl

private theorem cov2A_2_5 : ∀ x ∈ Set.Icc ((mkQ (37) 800 : ℚ) : ℝ) ((mkQ (21) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_2_5]) (siv2A_eq ▸ ok2A_2_5)

theorem cert2A_chunk2_covers : ∀ x ∈ Set.Icc ((mkQ (7) 640 : ℚ) : ℝ) ((mkQ (21) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2A_2_1) cov2A_2_2) cov2A_2_3) cov2A_2_4) cov2A_2_5

end VPlusTetra
