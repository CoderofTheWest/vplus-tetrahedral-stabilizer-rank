/-
VPlusTetra.VPlusCert2ABase
==========================
Certificate `combined_pure1pool` — base layout specification, power-of-3 brackets,
precomputed `SpecIv` literal, `LayoutValid` proof, and Region 1 / Region 3 checks.
Pure-kernel (`rfl` + `norm_num`): zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusInterval

namespace VPlusTetra

set_option maxRecDepth 8000

private theorem mkQ_eq_div_2A (n : Int) (d : Nat) (hd : d ≠ 0) (hr : n.natAbs.Coprime d) :
    mkQ n d hd hr = (n : ℚ) / (d : ℚ) := by
  simpa using (Rat.num_div_den (mkQ n d hd hr)).symm

private theorem rat_den_eq_one_of_eq_int_2A {q : ℚ} {k : ℤ} (h : q = (k : ℚ)) :
    q.den = 1 := by
  rw [h]; exact Rat.den_intCast k

def spec2A : LayoutSpec :=
  { p_N := mkQ (389886729) 1000000000
    b := mkQ (1999) 5000
    x_0 := mkQ (1) 5000
    K_max := 5000
    D := 210000
    rho1 := mkQ (1) 4
    use_rs := false
    unis := [(2, 6), (6, 2), (14, 2)]
    Si := [(1, mkQ (11) 2000), (2, mkQ (2137) 10000), (6, mkQ (143) 5000), (50, mkQ (1) 1250), (80, mkQ (241) 10000)]
    N_pools := [(8, mkQ (7269) 10000), (30, mkQ (4207) 2000), (50, mkQ (3631) 10000)]
    M_N := 150
    rho_tN := mkQ (1611) 2000 }

def qS2A : Iv := ⟨11889583598463860434, 11889583598463860555⟩
def qN2A : Iv := ⟨18246933538120119187, 18246933538120119308⟩
def rN2A : ℚ := mkQ (-9913271) 1000000000
def xAna2A : ℚ := mkQ (1) 10000000
def xHi2A : ℚ := mkQ (99) 100

def siv2A : SpecIv :=
  { qS := ⟨11889583598463860434, 11889583598463860555⟩
    qN := ⟨18246933538120119187, 18246933538120119308⟩
    cS := ⟨6557160475245691061, 6557160475245691182⟩
    cN := ⟨199810535589432308, 199810535589432429⟩
    rho1 := ⟨4611686018427387904, 4611686018427387904⟩
    omRho1 := ⟨13835058055282163712, 13835058055282163712⟩
    use_rs := false
    unis := [(2, ⟨55340232221128654848, 55340232221128654848⟩), (6, ⟨6148914691236517205, 6148914691236517206⟩), (14, ⟨2635249153387078802, 2635249153387078803⟩)]
    Si := [(1, ⟨101457092405402533, 101457092405402534⟩), (2, ⟨3942069208551731180, 3942069208551731181⟩), (6, ⟨527576880508093176, 527576880508093177⟩), (50, ⟨14757395258967641, 14757395258967642⟩), (80, ⟨444566532176400193, 444566532176400194⟩)]
    N_pools := [(8, ⟨13408938267179473069, 13408938267179473070⟩), (30, ⟨38802726159048041824, 38802726159048041825⟩), (50, ⟨6698012773163938191, 6698012773163938192⟩)]
    M_N := 150
    tailCoeff := ⟨23981160576175870888, 23981160576175885413⟩ }

theorem siv2A_eq : mkSpecIv spec2A qS2A qN2A = siv2A := rfl

theorem rN2A_eq : rN2A = spec2A.p_N - spec2A.b := by
  simp only [rN2A, spec2A, mkQ_eq_div_2A]; norm_num

theorem xAna2A_le_x0 : xAna2A ≤ spec2A.x_0 := by
  simp only [xAna2A, spec2A, mkQ_eq_div_2A]; norm_num

theorem spec2A_Kmax_lt : spec2A.K_max < 8192 := by
  simp only [spec2A]; decide

theorem spec2A_valid : LayoutValid spec2A where
  hpN_pos := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hpN_lt_b := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hb_lt_one := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hx0_pos := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hx0_lt_one := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hD_pos := by simp only [spec2A]; decide
  hrho1_pos := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hrho1_lt_one := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hMN_ge := by simp only [spec2A]; decide
  hMN_lt_Kmax := by simp only [spec2A]; decide
  hrho_tN_pos := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hKmax_mono := by simp only [spec2A, mkQ_eq_div_2A]; norm_num
  hunis_valid := by
    intro kc hkc
    simp only [spec2A, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl | rfl <;> simp [spec2A]
  hSi_valid := by
    intro kd hkd
    simp only [spec2A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hN_valid := by
    intro kd hkd
    simp only [spec2A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl <;>
      (simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hint_x0 := rat_den_eq_one_of_eq_int_2A (k := 42) (by
    simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hint_rho1 := rat_den_eq_one_of_eq_int_2A (k := 52500) (by
    simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hint_rs := by simp only [spec2A]; decide
  hint_unis := by
    intro kc hkc
    simp only [spec2A, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_2A (k := 630000) (by simp only [spec2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 70000) (by simp only [spec2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 30000) (by simp only [spec2A]; norm_num)
  hint_Si := by
    intro kd hkd
    simp only [spec2A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_2A (k := 1155) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 44877) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 6006) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 168) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 5061) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hint_N := by
    intro kd hkd
    simp only [spec2A, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_2A (k := 152649) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 441735) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2A (k := 76251) (by simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hint_tN := rat_den_eq_one_of_eq_int_2A (k := 169155) (by
    simp only [spec2A, mkQ_eq_div_2A]; norm_num)
  hslack_S := by
    simp only [spec2A, LayoutSpec.totS, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_2A]
    norm_num
  hslack_N := by
    simp only [spec2A, LayoutSpec.totN, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_2A]
    norm_num

theorem qS2A_ok : checkPow3Bracket (-spec2A.b) qS2A = true := rfl
theorem qN2A_ok : checkPow3Bracket rN2A qN2A = true := rfl
theorem r1_2A_ok : checkR1 spec2A qS2A qN2A xAna2A = true := rfl
theorem r3_2A_ok : checkR3 spec2A qS2A xHi2A = true := rfl

theorem qS2A_mem : qS2A.mem (qS spec2A) := by
  have := checkPow3Bracket_sound qS2A_ok
  unfold qS; simpa using this

theorem qN2A_mem : qN2A.mem (qN spec2A) := by
  have := checkPow3Bracket_sound qN2A_ok
  rw [rN2A_eq] at this
  unfold qN; simpa using this

end VPlusTetra
