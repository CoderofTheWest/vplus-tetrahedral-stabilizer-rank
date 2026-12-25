/-
VPlusTetra.VPlusCert1A2
=======================
Certificate `combined_rs_primary` — Region 2 chunk 2/8 (40 boxes: [168237/25000000, 31/1600]).
Pure-kernel `rfl`: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusCert1ABase

namespace VPlusTetra

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

private def boxes1A_2_1 : List BoxCert := [
  { xL := mkQ (168237) 25000000, xR := mkQ (17567) 2500000, V1 := mkQ (2118) 1939, V2 := mkQ (2017) 1315, W2 := mkQ (277) 180, lam0 := mkQ (-788) 1957, V_unis := [mkQ (2938) 1981, mkQ (2263) 1618] },
  { xL := mkQ (17567) 2500000, xR := mkQ (358773) 50000000, V1 := mkQ (1550) 1419, V2 := mkQ (23) 15, W2 := mkQ (20) 13, lam0 := mkQ (-272) 677, V_unis := [mkQ (2537) 1713, mkQ (2638) 1891] },
  { xL := mkQ (358773) 50000000, xR := mkQ (183103) 25000000, V1 := mkQ (2177) 1993, V2 := mkQ (1372) 895, W2 := mkQ (2955) 1921, lam0 := mkQ (-747) 1862, V_unis := [mkQ (2677) 1809, mkQ (2711) 1947] },
  { xL := mkQ (183103) 25000000, xR := mkQ (373639) 50000000, V1 := mkQ (840) 769, V2 := mkQ (2915) 1902, W2 := mkQ (1072) 697, lam0 := mkQ (-135) 337, V_unis := [mkQ (1338) 905, mkQ (2000) 1439] },
  { xL := mkQ (373639) 50000000, xR := mkQ (23817) 3125000, V1 := mkQ (698) 639, V2 := mkQ (2067) 1349, W2 := mkQ (2405) 1564, lam0 := mkQ (-2) 5, V_unis := [mkQ (2167) 1467, mkQ (2221) 1601] },
  { xL := mkQ (23817) 3125000, xR := mkQ (77701) 10000000, V1 := mkQ (1183) 1083, V2 := mkQ (2278) 1487, W2 := mkQ (123) 80, lam0 := mkQ (-693) 1735, V_unis := [mkQ (2357) 1597, mkQ (2583) 1865] },
  { xL := mkQ (77701) 10000000, xR := mkQ (197969) 25000000, V1 := mkQ (1526) 1397, V2 := mkQ (1651) 1078, W2 := mkQ (3013) 1960, lam0 := mkQ (-550) 1379, V_unis := [mkQ (2613) 1772, mkQ (875) 633] },
  { xL := mkQ (197969) 25000000, xR := mkQ (403371) 50000000, V1 := mkQ (899) 823, V2 := mkQ (2231) 1457, W2 := mkQ (3054) 1987, lam0 := mkQ (-366) 919, V_unis := [mkQ (2297) 1559, mkQ (977) 708] }
]

private theorem ok1A_2_1 : checkBoxes siv1A (mkQ (168237) 25000000) (mkQ (403371) 50000000) boxes1A_2_1 = true := rfl

private theorem cov1A_2_1 : ∀ x ∈ Set.Icc ((mkQ (168237) 25000000 : ℚ) : ℝ) ((mkQ (403371) 50000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_2_1]) (siv1A_eq ▸ ok1A_2_1)

private def boxes1A_2_2 : List BoxCert := [
  { xL := mkQ (403371) 50000000, xR := mkQ (102701) 12500000, V1 := mkQ (1999) 1830, V2 := mkQ (1191) 778, W2 := mkQ (2740) 1783, lam0 := mkQ (-651) 1637, V_unis := [mkQ (1918) 1303, mkQ (135) 98] },
  { xL := mkQ (102701) 12500000, xR := mkQ (418237) 50000000, V1 := mkQ (1443) 1321, V2 := mkQ (2634) 1721, W2 := mkQ (295) 192, lam0 := mkQ (-137) 345, V_unis := [mkQ (253) 172, mkQ (2218) 1613] },
  { xL := mkQ (418237) 50000000, xR := mkQ (42567) 5000000, V1 := mkQ (1987) 1819, V2 := mkQ (811) 530, W2 := mkQ (2610) 1699, lam0 := mkQ (-776) 1957, V_unis := [mkQ (601) 409, mkQ (81) 59] },
  { xL := mkQ (42567) 5000000, xR := mkQ (433103) 50000000, V1 := mkQ (2117) 1938, V2 := mkQ (231) 151, W2 := mkQ (1453) 946, lam0 := mkQ (-215) 543, V_unis := [mkQ (2856) 1945, mkQ (2704) 1973] },
  { xL := mkQ (433103) 50000000, xR := mkQ (55067) 6250000, V1 := mkQ (1975) 1808, V2 := mkQ (1999) 1307, W2 := mkQ (3030) 1973, lam0 := mkQ (-393) 994, V_unis := [mkQ (1847) 1259, mkQ (197) 144] },
  { xL := mkQ (55067) 6250000, xR := mkQ (447969) 50000000, V1 := mkQ (1833) 1678, V2 := mkQ (2072) 1355, W2 := mkQ (2882) 1877, lam0 := mkQ (-471) 1193, V_unis := [mkQ (2681) 1829, mkQ (1419) 1039] },
  { xL := mkQ (447969) 50000000, xR := mkQ (227701) 25000000, V1 := mkQ (1963) 1797, V2 := mkQ (2177) 1424, W2 := mkQ (1331) 867, lam0 := mkQ (-41) 104, V_unis := [mkQ (905) 618, mkQ (1861) 1365] },
  { xL := mkQ (227701) 25000000, xR := mkQ (92567) 10000000, V1 := mkQ (1147) 1050, V2 := mkQ (188) 123, W2 := mkQ (2591) 1688, lam0 := mkQ (-385) 978, V_unis := [mkQ (2486) 1699, mkQ (2337) 1717] }
]

private theorem ok1A_2_2 : checkBoxes siv1A (mkQ (403371) 50000000) (mkQ (92567) 10000000) boxes1A_2_2 = true := rfl

private theorem cov1A_2_2 : ∀ x ∈ Set.Icc ((mkQ (403371) 50000000 : ℚ) : ℝ) ((mkQ (92567) 10000000 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_2_2]) (siv1A_eq ▸ ok1A_2_2)

private def boxes1A_2_3 : List BoxCert := [
  { xL := mkQ (92567) 10000000, xR := mkQ (117567) 12500000, V1 := mkQ (1951) 1786, V2 := mkQ (1169) 765, W2 := mkQ (597) 389, lam0 := mkQ (-660) 1679, V_unis := [mkQ (2531) 1731, mkQ (2048) 1507] },
  { xL := mkQ (117567) 12500000, xR := mkQ (242567) 25000000, V1 := mkQ (201) 184, V2 := mkQ (1691) 1107, W2 := mkQ (2662) 1735, lam0 := mkQ (-91) 232, V_unis := [mkQ (165) 113, mkQ (1132) 835] },
  { xL := mkQ (242567) 25000000, xR := mkQ (1) 100, V1 := mkQ (1265) 1158, V2 := mkQ (455) 298, W2 := mkQ (2974) 1939, lam0 := mkQ (-625) 1598, V_unis := [mkQ (2873) 1971, mkQ (2143) 1586] },
  { xL := mkQ (1) 100, xR := mkQ (33) 3200, V1 := mkQ (331) 303, V2 := mkQ (2886) 1891, W2 := mkQ (2142) 1397, lam0 := mkQ (-101) 259, V_unis := [mkQ (470) 323, mkQ (2625) 1949] },
  { xL := mkQ (33) 3200, xR := mkQ (17) 1600, V1 := mkQ (1513) 1385, V2 := mkQ (839) 550, W2 := mkQ (1171) 764, lam0 := mkQ (-659) 1695, V_unis := [mkQ (2487) 1712, mkQ (1894) 1411] },
  { xL := mkQ (17) 1600, xR := mkQ (7) 640, V1 := mkQ (2092) 1915, V2 := mkQ (1572) 1031, W2 := mkQ (2591) 1691, lam0 := mkQ (-645) 1664, V_unis := [mkQ (1382) 953, mkQ (1255) 938] },
  { xL := mkQ (7) 640, xR := mkQ (9) 800, V1 := mkQ (130) 119, V2 := mkQ (1620) 1063, W2 := mkQ (2878) 1879, lam0 := mkQ (-274) 709, V_unis := [mkQ (1562) 1079, mkQ (2367) 1775] },
  { xL := mkQ (9) 800, xR := mkQ (37) 3200, V1 := mkQ (1808) 1655, V2 := mkQ (719) 472, W2 := mkQ (3047) 1990, lam0 := mkQ (-603) 1565, V_unis := [mkQ (1409) 975, mkQ (1405) 1057] }
]

private theorem ok1A_2_3 : checkBoxes siv1A (mkQ (92567) 10000000) (mkQ (37) 3200) boxes1A_2_3 = true := rfl

private theorem cov1A_2_3 : ∀ x ∈ Set.Icc ((mkQ (92567) 10000000 : ℚ) : ℝ) ((mkQ (37) 3200 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_2_3]) (siv1A_eq ▸ ok1A_2_3)

private def boxes1A_2_4 : List BoxCert := [
  { xL := mkQ (37) 3200, xR := mkQ (19) 1600, V1 := mkQ (1926) 1763, V2 := mkQ (775) 509, W2 := mkQ (3049) 1992, lam0 := mkQ (-577) 1502, V_unis := [mkQ (2499) 1732, mkQ (2295) 1732] },
  { xL := mkQ (19) 1600, xR := mkQ (39) 3200, V1 := mkQ (319) 292, V2 := mkQ (2683) 1763, W2 := mkQ (2367) 1547, lam0 := mkQ (-735) 1919, V_unis := [mkQ (1897) 1317, mkQ (745) 564] },
  { xL := mkQ (39) 3200, xR := mkQ (1) 80, V1 := mkQ (1205) 1103, V2 := mkQ (2989) 1965, W2 := mkQ (621) 406, lam0 := mkQ (-257) 673, V_unis := [mkQ (2026) 1409, mkQ (1916) 1455] },
  { xL := mkQ (1) 80, xR := mkQ (41) 3200, V1 := mkQ (189) 173, V2 := mkQ (2489) 1637, W2 := mkQ (3003) 1964, lam0 := mkQ (-605) 1589, V_unis := [mkQ (2548) 1775, mkQ (1986) 1513] },
  { xL := mkQ (41) 3200, xR := mkQ (21) 1600, V1 := mkQ (1441) 1319, V2 := mkQ (1079) 710, W2 := mkQ (3057) 2000, lam0 := mkQ (-689) 1815, V_unis := [mkQ (2101) 1466, mkQ (2471) 1888] },
  { xL := mkQ (21) 1600, xR := mkQ (43) 3200, V1 := mkQ (1807) 1654, V2 := mkQ (439) 289, W2 := mkQ (2541) 1663, lam0 := mkQ (-609) 1609, V_unis := [mkQ (1963) 1372, mkQ (2449) 1877] },
  { xL := mkQ (43) 3200, xR := mkQ (11) 800, V1 := mkQ (2043) 1870, V2 := mkQ (2859) 1883, W2 := mkQ (3035) 1987, lam0 := mkQ (-614) 1627, V_unis := [mkQ (2201) 1541, mkQ (1357) 1043] },
  { xL := mkQ (11) 800, xR := mkQ (23) 1600, V1 := mkQ (307) 281, V2 := mkQ (44) 29, W2 := mkQ (2809) 1840, lam0 := mkQ (-718) 1911, V_unis := [mkQ (57) 40, mkQ (2347) 1812] }
]

private theorem ok1A_2_4 : checkBoxes siv1A (mkQ (37) 3200) (mkQ (23) 1600) boxes1A_2_4 = true := rfl

private theorem cov1A_2_4 : ∀ x ∈ Set.Icc ((mkQ (37) 3200 : ℚ) : ℝ) ((mkQ (23) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_2_4]) (siv1A_eq ▸ ok1A_2_4)

private def boxes1A_2_5 : List BoxCert := [
  { xL := mkQ (23) 1600, xR := mkQ (3) 200, V1 := mkQ (425) 389, V2 := mkQ (1290) 851, W2 := mkQ (2357) 1545, lam0 := mkQ (-285) 763, V_unis := [mkQ (2517) 1772, mkQ (2411) 1872] },
  { xL := mkQ (3) 200, xR := mkQ (1) 64, V1 := mkQ (720) 659, V2 := mkQ (1987) 1312, W2 := mkQ (1215) 797, lam0 := mkQ (-446) 1201, V_unis := [mkQ (2788) 1969, mkQ (1856) 1449] },
  { xL := mkQ (1) 64, xR := mkQ (13) 800, V1 := mkQ (2077) 1901, V2 := mkQ (2259) 1493, W2 := mkQ (2698) 1771, lam0 := mkQ (-199) 539, V_unis := [mkQ (2816) 1995, mkQ (521) 409] },
  { xL := mkQ (13) 800, xR := mkQ (27) 1600, V1 := mkQ (2171) 1987, V2 := mkQ (1489) 985, W2 := mkQ (1667) 1095, lam0 := mkQ (-301) 820, V_unis := [mkQ (2689) 1911, mkQ (1727) 1363] },
  { xL := mkQ (27) 1600, xR := mkQ (7) 400, V1 := mkQ (1451) 1328, V2 := mkQ (1755) 1162, W2 := mkQ (143) 94, lam0 := mkQ (-423) 1159, V_unis := [mkQ (2609) 1860, mkQ (208) 165] },
  { xL := mkQ (7) 400, xR := mkQ (29) 1600, V1 := mkQ (2182) 1997, V2 := mkQ (2790) 1849, W2 := mkQ (751) 494, lam0 := mkQ (-610) 1681, V_unis := [mkQ (1067) 763, mkQ (1476) 1177] },
  { xL := mkQ (29) 1600, xR := mkQ (3) 160, V1 := mkQ (2158) 1975, V2 := mkQ (1696) 1125, W2 := mkQ (2929) 1928, lam0 := mkQ (-302) 837, V_unis := [mkQ (2118) 1519, mkQ (1908) 1529] },
  { xL := mkQ (3) 160, xR := mkQ (31) 1600, V1 := mkQ (1686) 1543, V2 := mkQ (2895) 1922, W2 := mkQ (1301) 857, lam0 := mkQ (-550) 1533, V_unis := [mkQ (253) 182, mkQ (2183) 1758] }
]

private theorem ok1A_2_5 : checkBoxes siv1A (mkQ (23) 1600) (mkQ (31) 1600) boxes1A_2_5 = true := rfl

private theorem cov1A_2_5 : ∀ x ∈ Set.Icc ((mkQ (23) 1600 : ℚ) : ℝ) ((mkQ (31) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  checkBoxes_sound spec1A_valid spec1A_Kmax_lt qS1A_mem qN1A_mem (by simp [boxes1A_2_5]) (siv1A_eq ▸ ok1A_2_5)

theorem cert1A_chunk2_covers : ∀ x ∈ Set.Icc ((mkQ (168237) 25000000 : ℚ) : ℝ) ((mkQ (31) 1600 : ℚ) : ℝ),
    ∃ tr : TrialParams, TrialValid spec1A tr x ∧ psiTilted spec1A tr x ≤ -(1 / (dyadicScale : ℝ)) :=
  cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cover_Icc_trans (cov1A_2_1) cov1A_2_2) cov1A_2_3) cov1A_2_4) cov1A_2_5

end VPlusTetra
