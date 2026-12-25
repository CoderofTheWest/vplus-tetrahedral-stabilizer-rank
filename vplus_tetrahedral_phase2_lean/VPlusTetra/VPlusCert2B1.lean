/-
VPlusTetra.VPlusCert2B1
=======================
Certificate `standalone_pure1pool` — Region 2 chunk 1/5 (49 boxes: [1/10000000, 19/1600]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert2BBase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes2B_1_1 : List BoxCert := [
  { xL := mkQ (1) 10000000, xR := mkQ (1) 5000000, V1 := mkQ (1989) 1810, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (1953) 1250] },
  { xL := mkQ (1) 5000000, xR := mkQ (1) 2500000, V1 := mkQ (1989) 1810, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (1953) 1250] },
  { xL := mkQ (1) 2500000, xR := mkQ (1) 1250000, V1 := mkQ (1989) 1810, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (1953) 1250] },
  { xL := mkQ (1) 1250000, xR := mkQ (1) 625000, V1 := mkQ (2089) 1901, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (1953) 1250] },
  { xL := mkQ (1) 625000, xR := mkQ (1) 312500, V1 := mkQ (2089) 1901, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (1953) 1250] },
  { xL := mkQ (1) 312500, xR := mkQ (1) 156250, V1 := mkQ (2089) 1901, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (2648) 1695] },
  { xL := mkQ (1) 156250, xR := mkQ (1) 78125, V1 := mkQ (2189) 1992, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (1953) 1250, mkQ (2648) 1695] },
  { xL := mkQ (1) 78125, xR := mkQ (2) 78125, V1 := mkQ (2189) 1992, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (2648) 1695, mkQ (3016) 1931] },
  { xL := mkQ (2) 78125, xR := mkQ (4) 78125, V1 := mkQ (2189) 1992, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1953) 1250, mkQ (214) 137, mkQ (509) 326] },
  { xL := mkQ (4) 78125, xR := mkQ (8) 78125, V1 := mkQ (2189) 1992, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2648) 1695, mkQ (114) 73, mkQ (2593) 1662] }
]

private theorem ok2B_1_1 : checkBoxes siv2B (mkQ (1) 10000000) (mkQ (8) 78125) boxes2B_1_1 = true := rfl

private theorem cov2B_1_1 : ∀ x ∈ Set.Icc ((mkQ (1) 10000000 : ℚ) : ℝ) ((mkQ (8) 78125 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_1_1]) (siv2B_eq ▸ ok2B_1_1)

private def boxes2B_1_2 : List BoxCert := [
  { xL := mkQ (8) 78125, xR := mkQ (16) 78125, V1 := mkQ (100) 91, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (214) 137, mkQ (2953) 1892, mkQ (215) 138] },
  { xL := mkQ (16) 78125, xR := mkQ (32) 78125, V1 := mkQ (2111) 1921, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3016) 1931, mkQ (2789) 1789, mkQ (87) 56] },
  { xL := mkQ (32) 78125, xR := mkQ (48) 78125, V1 := mkQ (1111) 1011, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (509) 326, mkQ (3028) 1945, mkQ (2574) 1663] },
  { xL := mkQ (48) 78125, xR := mkQ (64) 78125, V1 := mkQ (711) 647, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (977) 626, mkQ (2621) 1686, mkQ (2973) 1928] },
  { xL := mkQ (64) 78125, xR := mkQ (96) 78125, V1 := mkQ (1333) 1213, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2771) 1776, mkQ (76) 49, mkQ (3043) 1984] },
  { xL := mkQ (96) 78125, xR := mkQ (128) 78125, V1 := mkQ (2077) 1890, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1648) 1057, mkQ (2549) 1648, mkQ (399) 262] },
  { xL := mkQ (128) 78125, xR := mkQ (32) 15625, V1 := mkQ (1577) 1435, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3053) 1959, mkQ (1658) 1075, mkQ (2323) 1536] },
  { xL := mkQ (32) 15625, xR := mkQ (192) 78125, V1 := mkQ (1810) 1647, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1562) 1003, mkQ (263) 171, mkQ (2431) 1618] },
  { xL := mkQ (192) 78125, xR := mkQ (224) 78125, V1 := mkQ (755) 687, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1692) 1087, mkQ (2980) 1943, mkQ (2437) 1633] },
  { xL := mkQ (224) 78125, xR := mkQ (256) 78125, V1 := mkQ (2076) 1889, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3111) 2000, mkQ (1323) 865, mkQ (565) 381] }
]

private theorem ok2B_1_2 : checkBoxes siv2B (mkQ (8) 78125) (mkQ (256) 78125) boxes2B_1_2 = true := rfl

private theorem cov2B_1_2 : ∀ x ∈ Set.Icc ((mkQ (8) 78125 : ℚ) : ℝ) ((mkQ (256) 78125 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_1_2]) (siv2B_eq ▸ ok2B_1_2)

private def boxes2B_1_3 : List BoxCert := [
  { xL := mkQ (256) 78125, xR := mkQ (288) 78125, V1 := mkQ (111) 101, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1662) 1069, mkQ (392) 257, mkQ (2937) 1993] },
  { xL := mkQ (288) 78125, xR := mkQ (64) 15625, V1 := mkQ (1010) 919, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1793) 1154, mkQ (645) 424, mkQ (2008) 1371] },
  { xL := mkQ (64) 15625, xR := mkQ (352) 78125, V1 := mkQ (455) 414, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1379) 888, mkQ (927) 611, mkQ (2245) 1542] },
  { xL := mkQ (352) 78125, xR := mkQ (384) 78125, V1 := mkQ (577) 525, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (807) 520, mkQ (2385) 1576, mkQ (2873) 1985] },
  { xL := mkQ (384) 78125, xR := mkQ (416) 78125, V1 := mkQ (1287) 1171, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (76) 49, mkQ (1959) 1298, mkQ (2549) 1771] },
  { xL := mkQ (416) 78125, xR := mkQ (448) 78125, V1 := mkQ (1542) 1403, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2947) 1901, mkQ (2973) 1975, mkQ (156) 109] },
  { xL := mkQ (448) 78125, xR := mkQ (96) 15625, V1 := mkQ (843) 767, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (708) 457, mkQ (973) 648, mkQ (195) 137] },
  { xL := mkQ (96) 15625, xR := mkQ (496) 78125, V1 := mkQ (122) 111, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (271) 175, mkQ (2329) 1554, mkQ (2502) 1765] },
  { xL := mkQ (496) 78125, xR := mkQ (512) 78125, V1 := mkQ (2085) 1897, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2884) 1863, mkQ (901) 602, mkQ (2662) 1883] },
  { xL := mkQ (512) 78125, xR := mkQ (6769) 1000000, V1 := mkQ (865) 787, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2574) 1663, mkQ (2453) 1641, mkQ (485) 344] }
]

private theorem ok2B_1_3 : checkBoxes siv2B (mkQ (256) 78125) (mkQ (6769) 1000000) boxes2B_1_3 = true := rfl

private theorem cov2B_1_3 : ∀ x ∈ Set.Icc ((mkQ (256) 78125 : ℚ) : ℝ) ((mkQ (6769) 1000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_1_3]) (siv2B_eq ▸ ok2B_1_3)

private def boxes2B_1_4 : List BoxCert := [
  { xL := mkQ (6769) 1000000, xR := mkQ (17461) 2500000, V1 := mkQ (1619) 1473, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2293) 1482, mkQ (1924) 1289, mkQ (2123) 1510] },
  { xL := mkQ (17461) 2500000, xR := mkQ (35999) 5000000, V1 := mkQ (2007) 1826, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2549) 1648, mkQ (2773) 1860, mkQ (237) 169] },
  { xL := mkQ (35999) 5000000, xR := mkQ (9269) 1250000, V1 := mkQ (2151) 1957, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1497) 968, mkQ (1477) 992, mkQ (1067) 763] },
  { xL := mkQ (9269) 1250000, xR := mkQ (38153) 5000000, V1 := mkQ (255) 232, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1396) 903, mkQ (2971) 1998, mkQ (2314) 1659] },
  { xL := mkQ (38153) 5000000, xR := mkQ (3923) 500000, V1 := mkQ (643) 585, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1816) 1175, mkQ (695) 468, mkQ (466) 335] },
  { xL := mkQ (3923) 500000, xR := mkQ (40307) 5000000, V1 := mkQ (1685) 1533, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2798) 1811, mkQ (2938) 1981, mkQ (2689) 1938] },
  { xL := mkQ (40307) 5000000, xR := mkQ (5173) 625000, V1 := mkQ (1829) 1664, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1824) 1181, mkQ (2537) 1713, mkQ (1251) 904] },
  { xL := mkQ (5173) 625000, xR := mkQ (42461) 5000000, V1 := mkQ (1186) 1079, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3085) 1998, mkQ (1670) 1129, mkQ (617) 447] },
  { xL := mkQ (42461) 5000000, xR := mkQ (21769) 2500000, V1 := mkQ (133) 121, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2005) 1299, mkQ (814) 551, mkQ (2305) 1674] },
  { xL := mkQ (21769) 2500000, xR := mkQ (8923) 1000000, V1 := mkQ (1474) 1341, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2424) 1571, mkQ (1781) 1207, mkQ (1291) 940] }
]

private theorem ok2B_1_4 : checkBoxes siv2B (mkQ (6769) 1000000) (mkQ (8923) 1000000) boxes2B_1_4 = true := rfl

private theorem cov2B_1_4 : ∀ x ∈ Set.Icc ((mkQ (6769) 1000000 : ℚ) : ℝ) ((mkQ (8923) 1000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_1_4]) (siv2B_eq ▸ ok2B_1_4)

private def boxes2B_1_5 : List BoxCert := [
  { xL := mkQ (8923) 1000000, xR := mkQ (11423) 1250000, V1 := mkQ (676) 615, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2647) 1716, mkQ (2937) 1993, mkQ (1655) 1208] },
  { xL := mkQ (11423) 1250000, xR := mkQ (23923) 2500000, V1 := mkQ (1507) 1371, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1667) 1081, mkQ (253) 172, mkQ (793) 581] },
  { xL := mkQ (23923) 2500000, xR := mkQ (1) 100, V1 := mkQ (1673) 1522, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (94) 61, mkQ (2710) 1847, mkQ (2525) 1859] },
  { xL := mkQ (1) 100, xR := mkQ (33) 3200, V1 := mkQ (1274) 1159, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (211) 137, mkQ (956) 653, mkQ (809) 598] },
  { xL := mkQ (33) 3200, xR := mkQ (17) 1600, V1 := mkQ (2149) 1955, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2939) 1909, mkQ (19) 13, mkQ (2517) 1867] },
  { xL := mkQ (17) 1600, xR := mkQ (7) 640, V1 := mkQ (1163) 1058, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (3061) 1989, mkQ (1793) 1229, mkQ (2686) 1999] },
  { xL := mkQ (7) 640, xR := mkQ (9) 800, V1 := mkQ (1473) 1340, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1755) 1141, mkQ (1899) 1304, mkQ (1552) 1159] },
  { xL := mkQ (9) 800, xR := mkQ (37) 3200, V1 := mkQ (299) 272, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (2257) 1468, mkQ (1525) 1049, mkQ (2217) 1661] },
  { xL := mkQ (37) 3200, xR := mkQ (19) 1600, V1 := mkQ (454) 413, V2 := mkQ 1 1, W2 := mkQ 1 1, lam0 := mkQ 0 1, V_unis := [mkQ (1165) 758, mkQ (2557) 1762, mkQ (1731) 1301] }
]

private theorem ok2B_1_5 : checkBoxes siv2B (mkQ (8923) 1000000) (mkQ (19) 1600) boxes2B_1_5 = true := rfl

private theorem cov2B_1_5 : ∀ x ∈ Set.Icc ((mkQ (8923) 1000000 : ℚ) : ℝ) ((mkQ (19) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec2B_valid spec2B_Kmax_lt qS2B_mem qN2B_mem (by simp [boxes2B_1_5]) (siv2B_eq ▸ ok2B_1_5)

theorem cert2B_chunk1_covers : ∀ x ∈ Set.Icc ((mkQ (1) 10000000 : ℚ) : ℝ) ((mkQ (19) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec2B tr x ∧ psiTilted spec2B tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov2B_1_1) cov2B_1_2) cov2B_1_3) cov2B_1_4) cov2B_1_5

end VPlusTetra
