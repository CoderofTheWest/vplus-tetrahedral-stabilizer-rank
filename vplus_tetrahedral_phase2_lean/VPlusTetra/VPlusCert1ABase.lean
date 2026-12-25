/-
VPlusTetra.VPlusCert1ABase
==========================
Certificate `combined_rs_primary` — base layout specification, power-of-3 brackets,
precomputed `SpecIv` literal, `LayoutValid` proof, and Region 1 / Region 3 checks.
Pure-kernel (`rfl` + `norm_num`): zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusInterval

namespace VPlusTetra

set_option maxRecDepth 8000

private theorem mkQ_eq_div_1A (n : Int) (d : Nat) (hd : d ≠ 0) (hr : n.natAbs.Coprime d) :
    mkQ n d hd hr = (n : ℚ) / (d : ℚ) := by
  simpa using (Rat.num_div_den (mkQ n d hd hr)).symm

private theorem rat_den_eq_one_of_eq_int_1A {q : ℚ} {k : ℤ} (h : q = (k : ℚ)) :
    q.den = 1 := by
  rw [h]; exact Rat.den_intCast k

def spec1A : LayoutSpec :=
  { p_N := mkQ (389886729) 1000000000
    b := mkQ (3993) 10000
    x_0 := mkQ (1) 5000
    K_max := 5000
    D := 210000
    rho1 := mkQ (19) 80
    use_rs := true
    unis := [(6, 2), (14, 2)]
    Si := [(12, mkQ (57) 10000), (30, mkQ (27) 5000), (80, mkQ (29) 1250), (110, mkQ (1) 1000)]
    N_pools := [(10, mkQ (4221) 5000), (30, mkQ (18221) 10000), (50, mkQ (5173) 10000)]
    M_N := 150
    rho_tN := mkQ (1631) 2000 }

def qS1A : Iv := ⟨11896116413881628284, 11896116413881628405⟩
def qN1A : Iv := ⟨18256959444221676652, 18256959444221676773⟩
def rN1A : ℚ := mkQ (-9413271) 1000000000
def xAna1A : ℚ := mkQ (1) 100000000
def xHi1A : ℚ := mkQ (99) 100

def siv1A : SpecIv :=
  { qS := ⟨11896116413881628284, 11896116413881628405⟩
    qN := ⟨18256959444221676652, 18256959444221676773⟩
    cS := ⟨6550627659827923211, 6550627659827923332⟩
    cN := ⟨189784629487874843, 189784629487874964⟩
    rho1 := ⟨4381101717506018508, 4381101717506018509⟩
    omRho1 := ⟨14065642356203533107, 14065642356203533108⟩
    use_rs := true
    unis := [(6, ⟨6148914691236517205, 6148914691236517206⟩), (14, ⟨2635249153387078802, 2635249153387078803⟩)]
    Si := [(12, ⟨105146441220144444, 105146441220144445⟩), (30, ⟨99612417998031578, 99612417998031579⟩), (80, ⟨427964462510061597, 427964462510061598⟩), (110, ⟨18446744073709551, 18446744073709552⟩)]
    N_pools := [(10, ⟨15572741347025603474, 15572741347025603475⟩), (30, ⟨33611812376706173999, 33611812376706174000⟩), (50, ⟨9542500709329951050, 9542500709329951051⟩)]
    M_N := 150
    tailCoeff := ⟨23060635436756928234, 23060635436756942939⟩ }

theorem siv1A_eq : mkSpecIv spec1A qS1A qN1A = siv1A := rfl

theorem rN1A_eq : rN1A = spec1A.p_N - spec1A.b := by
  simp only [rN1A, spec1A, mkQ_eq_div_1A]; norm_num

theorem xAna1A_le_x0 : xAna1A ≤ spec1A.x_0 := by
  simp only [xAna1A, spec1A, mkQ_eq_div_1A]; norm_num

theorem spec1A_Kmax_lt : spec1A.K_max < 8192 := by
  simp only [spec1A]; decide

theorem spec1A_valid : LayoutValid spec1A where
  hpN_pos := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hpN_lt_b := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hb_lt_one := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hx0_pos := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hx0_lt_one := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hD_pos := by simp only [spec1A]; decide
  hrho1_pos := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hrho1_lt_one := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hMN_ge := by simp only [spec1A]; decide
  hMN_lt_Kmax := by simp only [spec1A]; decide
  hrho_tN_pos := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hKmax_mono := by simp only [spec1A, mkQ_eq_div_1A]; norm_num
  hunis_valid := by
    intro kc hkc
    simp only [spec1A, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl <;> simp [spec1A]
  hSi_valid := by
    intro kd hkd
    simp only [spec1A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl <;>
      (simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hN_valid := by
    intro kd hkd
    simp only [spec1A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl <;>
      (simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hint_x0 := rat_den_eq_one_of_eq_int_1A (k := 42) (by
    simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hint_rho1 := rat_den_eq_one_of_eq_int_1A (k := 49875) (by
    simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hint_rs := by simp only [spec1A]; decide
  hint_unis := by
    intro kc hkc
    simp only [spec1A, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl
    · exact rat_den_eq_one_of_eq_int_1A (k := 70000) (by simp only [spec1A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1A (k := 30000) (by simp only [spec1A]; norm_num)
  hint_Si := by
    intro kd hkd
    simp only [spec1A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_1A (k := 1197) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1A (k := 1134) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1A (k := 4872) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1A (k := 210) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hint_N := by
    intro kd hkd
    simp only [spec1A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_1A (k := 177282) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1A (k := 382641) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1A (k := 108633) (by simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hint_tN := rat_den_eq_one_of_eq_int_1A (k := 171255) (by
    simp only [spec1A, mkQ_eq_div_1A]; norm_num)
  hslack_S := by
    simp only [spec1A, LayoutSpec.totS, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_1A]
    norm_num
  hslack_N := by
    simp only [spec1A, LayoutSpec.totN, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_1A]
    norm_num

theorem qS1A_ok : checkPow3Bracket (-spec1A.b) qS1A = true := rfl
theorem qN1A_ok : checkPow3Bracket rN1A qN1A = true := rfl
theorem r1_1A_ok : checkR1 spec1A qS1A qN1A xAna1A = true := rfl
theorem r3_1A_ok : checkR3 spec1A qS1A xHi1A = true := rfl

theorem qS1A_mem : qS1A.mem (qS spec1A) := by
  have := checkPow3Bracket_sound qS1A_ok
  unfold qS; simpa using this

theorem qN1A_mem : qN1A.mem (qN spec1A) := by
  have := checkPow3Bracket_sound qN1A_ok
  rw [rN1A_eq] at this
  unfold qN; simpa using this

end VPlusTetra
