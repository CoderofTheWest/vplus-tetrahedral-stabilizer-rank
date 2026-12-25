/-
VPlusTetra.VPlusCert2A3
=======================
Certificate `combined_pure1pool` — Region 2 chunk 3/6 (45 boxes: [21/400, 59/400]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2A_3_1 : List BoxCert := [
  { xL := mkQ (21) 400, xR := mkQ (43) 800, V1 := mkQ (986) 897, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (419) 289, mkQ (2447) 1998, mkQ (175) 167] },
  { xL := mkQ (43) 800, xR := mkQ (11) 200, V1 := mkQ (1783) 1622, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1562) 1079, mkQ (1269) 1040, mkQ (1285) 1231] },
  { xL := mkQ (11) 200, xR := mkQ (9) 160, V1 := mkQ (786) 715, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1476) 1021, mkQ (1093) 899, mkQ (1484) 1427] },
  { xL := mkQ (9) 160, xR := mkQ (23) 400, V1 := mkQ (2169) 1973, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2083) 1443, mkQ (487) 402, mkQ (2032) 1961] },
  { xL := mkQ (23) 400, xR := mkQ (47) 800, V1 := mkQ (2135) 1942, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2452) 1701, mkQ (2313) 1916, mkQ (604) 585] },
  { xL := mkQ (47) 800, xR := mkQ (3) 50, V1 := mkQ (2090) 1901, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2273) 1579, mkQ (314) 261, mkQ (959) 932] },
  { xL := mkQ (3) 50, xR := mkQ (49) 800, V1 := mkQ (409) 372, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2389) 1662, mkQ (1043) 870, mkQ (1525) 1487] },
  { xL := mkQ (49) 800, xR := mkQ (1) 16, V1 := mkQ (221) 201, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2548) 1775, mkQ (503) 421, mkQ (647) 633] },
  { xL := mkQ (1) 16, xR := mkQ (51) 800, V1 := mkQ (961) 874, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (893) 623, mkQ (1909) 1603, mkQ (323) 317] },
  { xL := mkQ (51) 800, xR := mkQ (13) 200, V1 := mkQ (2109) 1918, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (720) 503, mkQ (768) 647, mkQ (1736) 1709] }
]

private theorem ok2A_3_1 : checkBoxes siv2A (mkQ (21) 400) (mkQ (13) 200) boxes2A_3_1 = true := rfl

private theorem cov2A_3_1 : ∀ x ∈ Set.Icc ((mkQ (21) 400 : ℚ) : ℝ) ((mkQ (13) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_3_1]) (siv2A_eq ▸ ok2A_3_1)

private def boxes2A_3_2 : List BoxCert := [
  { xL := mkQ (13) 200, xR := mkQ (53) 800, V1 := mkQ (2042) 1857, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (243) 170, mkQ (1337) 1130, mkQ (1810) 1787] },
  { xL := mkQ (53) 800, xR := mkQ (27) 400, V1 := mkQ (982) 893, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (284) 199, mkQ (1105) 937, mkQ (1330) 1317] },
  { xL := mkQ (27) 400, xR := mkQ (11) 160, V1 := mkQ (1489) 1354, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (754) 529, mkQ (1654) 1407, mkQ (713) 708] },
  { xL := mkQ (11) 160, xR := mkQ (7) 100, V1 := mkQ (2161) 1965, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (195) 137, mkQ (1963) 1675, mkQ (1172) 1167] },
  { xL := mkQ (7) 100, xR := mkQ (29) 400, V1 := mkQ (1697) 1543, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2517) 1772, mkQ (2171) 1861, mkQ (2001) 2000] },
  { xL := mkQ (29) 400, xR := mkQ (3) 40, V1 := mkQ (1949) 1772, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1527) 1078, mkQ (1388) 1197, mkQ (1939) 1948] },
  { xL := mkQ (3) 40, xR := mkQ (31) 400, V1 := mkQ (2190) 1991, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1657) 1173, mkQ (1479) 1283, mkQ (1497) 1511] },
  { xL := mkQ (31) 400, xR := mkQ (2) 25, V1 := mkQ (2199) 1999, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (927) 658, mkQ (243) 212, mkQ (1955) 1982] },
  { xL := mkQ (2) 25, xR := mkQ (33) 400, V1 := mkQ (1681) 1528, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (517) 368, mkQ (791) 694, mkQ (111) 113] },
  { xL := mkQ (33) 400, xR := mkQ (17) 200, V1 := mkQ (516) 469, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1631) 1164, mkQ (1289) 1137, mkQ (318) 325] }
]

private theorem ok2A_3_2 : checkBoxes siv2A (mkQ (13) 200) (mkQ (17) 200) boxes2A_3_2 = true := rfl

private theorem cov2A_3_2 : ∀ x ∈ Set.Icc ((mkQ (13) 200 : ℚ) : ℝ) ((mkQ (17) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_3_2]) (siv2A_eq ▸ ok2A_3_2)

private def boxes2A_3_3 : List BoxCert := [
  { xL := mkQ (17) 200, xR := mkQ (7) 80, V1 := mkQ (373) 339, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1136) 813, mkQ (707) 627, mkQ (1828) 1875] },
  { xL := mkQ (7) 80, xR := mkQ (9) 100, V1 := mkQ (877) 797, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1101) 790, mkQ (2091) 1864, mkQ (1196) 1231] },
  { xL := mkQ (9) 100, xR := mkQ (37) 400, V1 := mkQ (2158) 1961, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (253) 182, mkQ (2047) 1834, mkQ (585) 604] },
  { xL := mkQ (37) 400, xR := mkQ (19) 200, V1 := mkQ (1018) 925, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (61) 44, mkQ (241) 217, mkQ (310) 321] },
  { xL := mkQ (19) 200, xR := mkQ (39) 400, V1 := mkQ (1061) 964, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1463) 1058, mkQ (2194) 1985, mkQ (1925) 1999] },
  { xL := mkQ (39) 400, xR := mkQ (1) 10, V1 := mkQ (1093) 993, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2309) 1674, mkQ (747) 679, mkQ (1853) 1929] },
  { xL := mkQ (1) 10, xR := mkQ (41) 400, V1 := mkQ (699) 635, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2289) 1664, mkQ (1326) 1211, mkQ (871) 909] },
  { xL := mkQ (41) 400, xR := mkQ (21) 200, V1 := mkQ (633) 575, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1615) 1177, mkQ (1451) 1331, mkQ (1026) 1073] },
  { xL := mkQ (21) 200, xR := mkQ (43) 400, V1 := mkQ (578) 525, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (516) 377, mkQ (191) 176, mkQ (167) 175] },
  { xL := mkQ (43) 400, xR := mkQ (11) 100, V1 := mkQ (1809) 1643, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1275) 934, mkQ (362) 335, mkQ (861) 904] }
]

private theorem ok2A_3_3 : checkBoxes siv2A (mkQ (17) 200) (mkQ (11) 100) boxes2A_3_3 = true := rfl

private theorem cov2A_3_3 : ∀ x ∈ Set.Icc ((mkQ (17) 200 : ℚ) : ℝ) ((mkQ (11) 100 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_3_3]) (siv2A_eq ▸ ok2A_3_3)

private def boxes2A_3_4 : List BoxCert := [
  { xL := mkQ (11) 100, xR := mkQ (9) 80, V1 := mkQ (2069) 1879, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (941) 691, mkQ (1598) 1485, mkQ (1007) 1059] },
  { xL := mkQ (9) 80, xR := mkQ (23) 200, V1 := mkQ (642) 583, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2444) 1799, mkQ (1718) 1603, mkQ (901) 949] },
  { xL := mkQ (23) 200, xR := mkQ (47) 400, V1 := mkQ (772) 701, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1023) 755, mkQ (793) 743, mkQ (1423) 1501] },
  { xL := mkQ (47) 400, xR := mkQ (3) 25, V1 := mkQ (967) 878, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1810) 1339, mkQ (1632) 1535, mkQ (1709) 1805] },
  { xL := mkQ (3) 25, xR := mkQ (49) 400, V1 := mkQ (76) 69, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1657) 1229, mkQ (2063) 1948, mkQ (227) 240] },
  { xL := mkQ (49) 400, xR := mkQ (1) 8, V1 := mkQ (575) 522, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1945) 1446, mkQ (1054) 999, mkQ (1837) 1944] },
  { xL := mkQ (1) 8, xR := mkQ (51) 400, V1 := mkQ (477) 433, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2077) 1548, mkQ (2057) 1957, mkQ (473) 501] },
  { xL := mkQ (51) 400, xR := mkQ (13) 100, V1 := mkQ (2199) 1996, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2281) 1704, mkQ (1371) 1309, mkQ (1816) 1925] },
  { xL := mkQ (13) 100, xR := mkQ (53) 400, V1 := mkQ (1050) 953, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1573) 1178, mkQ (909) 871, mkQ (691) 733] },
  { xL := mkQ (53) 400, xR := mkQ (27) 200, V1 := mkQ (649) 589, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1641) 1232, mkQ (1688) 1623, mkQ (1747) 1854] }
]

private theorem ok2A_3_4 : checkBoxes siv2A (mkQ (11) 100) (mkQ (27) 200) boxes2A_3_4 = true := rfl

private theorem cov2A_3_4 : ∀ x ∈ Set.Icc ((mkQ (11) 100 : ℚ) : ℝ) ((mkQ (27) 200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_3_4]) (siv2A_eq ▸ ok2A_3_4)

private def boxes2A_3_5 : List BoxCert := [
  { xL := mkQ (27) 200, xR := mkQ (11) 80, V1 := mkQ (1751) 1589, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (206) 155, mkQ (1735) 1674, mkQ (1151) 1222] },
  { xL := mkQ (11) 80, xR := mkQ (7) 50, V1 := mkQ (2171) 1970, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1046) 789, mkQ (2026) 1961, mkQ (1033) 1097] },
  { xL := mkQ (7) 50, xR := mkQ (57) 400, V1 := mkQ (2029) 1841, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (41) 31, mkQ (1209) 1174, mkQ (1475) 1567] },
  { xL := mkQ (57) 400, xR := mkQ (29) 200, V1 := mkQ (1801) 1634, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2598) 1969, mkQ (1905) 1856, mkQ (690) 733] },
  { xL := mkQ (29) 200, xR := mkQ (59) 400, V1 := mkQ (1735) 1574, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (412) 313, mkQ (44) 43, mkQ (1807) 1920] }
]

private theorem ok2A_3_5 : checkBoxes siv2A (mkQ (27) 200) (mkQ (59) 400) boxes2A_3_5 = true := rfl

private theorem cov2A_3_5 : ∀ x ∈ Set.Icc ((mkQ (27) 200 : ℚ) : ℝ) ((mkQ (59) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2A_valid spec2A_Kmax_lt qS2A_mem qN2A_mem (by simp [boxes2A_3_5]) (siv2A_eq ▸ ok2A_3_5)

theorem cert2A_chunk3_covers : ∀ x ∈ Set.Icc ((mkQ (21) 400 : ℚ) : ℝ) ((mkQ (59) 400 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2A tr x ∧ psiTilted spec2A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2A_3_1) cov2A_3_2) cov2A_3_3) cov2A_3_4) cov2A_3_5

end VPlusTetra
