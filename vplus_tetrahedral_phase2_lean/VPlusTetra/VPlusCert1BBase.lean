/-
VPlusTetra.VPlusCert1BBase
==========================
Certificate `standalone_rs_primary` — base layout specification, power-of-3 brackets,
precomputed `SpecIv` literal, `LayoutValid` proof, and Region 1 / Region 3 checks.
Pure-kernel (`rfl` + `norm_num`): zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusInterval

namespace VPlusTetra

set_option maxRecDepth 8000

private theorem mkQ_eq_div_1B (n : Int) (d : Nat) (hd : d ≠ 0) (hr : n.natAbs.Coprime d) :
    mkQ n d hd hr = (n : ℚ) / (d : ℚ) := by
  simpa using (Rat.num_div_den (mkQ n d hd hr)).symm

private theorem rat_den_eq_one_of_eq_int_1B {q : ℚ} {k : ℤ} (h : q = (k : ℚ)) :
    q.den = 1 := by
  rw [h]; exact Rat.den_intCast k

def spec1B : LayoutSpec :=
  { p_N := mkQ (401531) 1000000
    b := mkQ (4061) 10000
    x_0 := mkQ (1) 5000
    K_max := 5000
    D := 70000
    rho1 := mkQ (11) 50
    use_rs := true
    unis := [(7, 2), (16, 2)]
    Si := [(6, mkQ (427) 10000), (8, mkQ (53) 2000), (30, mkQ (153) 5000), (50, mkQ (3) 1250), (80, mkQ (1) 1250), (110, mkQ (153) 10000)]
    N_pools := [(50, mkQ (26043) 10000)]
    M_N := 180
    rho_tN := mkQ (3487) 2500 }

def qS1B : Iv := ⟨11807576852049151480, 11807576852049151601⟩
def qN1B : Iv := ⟨18354381546916527450, 18354381546916527571⟩
def rN1B : ℚ := mkQ (-4569) 1000000
def xAna1B : ℚ := mkQ (1) 100000000
def xHi1B : ℚ := mkQ (99) 100

def siv1B : SpecIv :=
  { qS := ⟨11807576852049151480, 11807576852049151601⟩
    qN := ⟨18354381546916527450, 18354381546916527571⟩
    cS := ⟨6639167221660400015, 6639167221660400136⟩
    cN := ⟨92362526793024045, 92362526793024166⟩
    rho1 := ⟨4058283696216101355, 4058283696216101356⟩
    omRho1 := ⟨14388460377493450260, 14388460377493450261⟩
    use_rs := true
    unis := [(7, ⟨5270498306774157604, 5270498306774157605⟩), (16, ⟨2305843009213693952, 2305843009213693952⟩)]
    Si := [(6, ⟨787675971947397854, 787675971947397855⟩), (8, ⟨488838717953303117, 488838717953303118⟩), (30, ⟨564470368655512279, 564470368655512280⟩), (50, ⟨44272185776902923, 44272185776902924⟩), (80, ⟨14757395258967641, 14757395258967642⟩), (110, ⟨282235184327756139, 282235184327756140⟩)]
    N_pools := [(50, ⟨48040855591161785273, 48040855591161785274⟩)]
    M_N := 180
    tailCoeff := ⟨23060078174392878895, 23060078174392909106⟩ }

theorem siv1B_eq : mkSpecIv spec1B qS1B qN1B = siv1B := rfl

theorem rN1B_eq : rN1B = spec1B.p_N - spec1B.b := by
  simp only [rN1B, spec1B, mkQ_eq_div_1B]; norm_num

theorem xAna1B_le_x0 : xAna1B ≤ spec1B.x_0 := by
  simp only [xAna1B, spec1B, mkQ_eq_div_1B]; norm_num

theorem spec1B_Kmax_lt : spec1B.K_max < 8192 := by
  simp only [spec1B]; decide

theorem spec1B_valid : LayoutValid spec1B where
  hpN_pos := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hpN_lt_b := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hb_lt_one := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hx0_pos := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hx0_lt_one := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hD_pos := by simp only [spec1B]; decide
  hrho1_pos := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hrho1_lt_one := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hMN_ge := by simp only [spec1B]; decide
  hMN_lt_Kmax := by simp only [spec1B]; decide
  hrho_tN_pos := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hKmax_mono := by simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hunis_valid := by
    intro kc hkc
    simp only [spec1B, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl <;> simp [spec1B]
  hSi_valid := by
    intro kd hkd
    simp only [spec1B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [spec1B, mkQ_eq_div_1B]; norm_num)
  hN_valid := by
    intro kd hkd
    simp only [spec1B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl
    simp only [spec1B, mkQ_eq_div_1B]; norm_num
  hint_x0 := rat_den_eq_one_of_eq_int_1B (k := 14) (by
    simp only [spec1B, mkQ_eq_div_1B]; norm_num)
  hint_rho1 := rat_den_eq_one_of_eq_int_1B (k := 15400) (by
    simp only [spec1B, mkQ_eq_div_1B]; norm_num)
  hint_rs := by simp only [spec1B]; decide
  hint_unis := by
    intro kc hkc
    simp only [spec1B, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl
    · exact rat_den_eq_one_of_eq_int_1B (k := 20000) (by simp only [spec1B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1B (k := 8750) (by simp only [spec1B]; norm_num)
  hint_Si := by
    intro kd hkd
    simp only [spec1B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_1B (k := 2989) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1B (k := 1855) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1B (k := 2142) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1B (k := 168) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1B (k := 56) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_1B (k := 1071) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
  hint_N := by
    intro kd hkd
    simp only [spec1B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl
    · exact rat_den_eq_one_of_eq_int_1B (k := 182301) (by simp only [spec1B, mkQ_eq_div_1B]; norm_num)
  hint_tN := rat_den_eq_one_of_eq_int_1B (k := 97636) (by
    simp only [spec1B, mkQ_eq_div_1B]; norm_num)
  hslack_S := by
    simp only [spec1B, LayoutSpec.totS, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_1B]
    norm_num
  hslack_N := by
    simp only [spec1B, LayoutSpec.totN, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_1B]
    norm_num

theorem qS1B_ok : checkPow3Bracket (-spec1B.b) qS1B = true := rfl
theorem qN1B_ok : checkPow3Bracket rN1B qN1B = true := rfl
theorem r1_1B_ok : checkR1 spec1B qS1B qN1B xAna1B = true := rfl
theorem r3_1B_ok : checkR3 spec1B qS1B xHi1B = true := rfl

theorem qS1B_mem : qS1B.mem (qS spec1B) := by
  have := checkPow3Bracket_sound qS1B_ok
  unfold qS; simpa using this

theorem qN1B_mem : qN1B.mem (qN spec1B) := by
  have := checkPow3Bracket_sound qN1B_ok
  rw [rN1B_eq] at this
  unfold qN; simpa using this

end VPlusTetra
