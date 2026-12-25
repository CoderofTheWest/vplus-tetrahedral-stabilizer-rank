/-
VPlusTetra.VPlusCert2BBase
==========================
Certificate `standalone_pure1pool` — base layout specification, power-of-3 brackets,
precomputed `SpecIv` literal, `LayoutValid` proof, and Region 1 / Region 3 checks.
Pure-kernel (`rfl` + `norm_num`): zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.VPlusInterval

namespace VPlusTetra

set_option maxRecDepth 8000

private theorem mkQ_eq_div_2B (n : Int) (d : Nat) (hd : d ≠ 0) (hr : n.natAbs.Coprime d) :
    mkQ n d hd hr = (n : ℚ) / (d : ℚ) := by
  simpa using (Rat.num_div_den (mkQ n d hd hr)).symm

private theorem rat_den_eq_one_of_eq_int_2B {q : ℚ} {k : ℤ} (h : q = (k : ℚ)) :
    q.den = 1 := by
  rw [h]; exact Rat.den_intCast k

def spec2B : LayoutSpec :=
  { p_N := mkQ (401531) 1000000
    b := mkQ (2031) 5000
    x_0 := mkQ (1) 5000
    K_max := 5000
    D := 210000
    rho1 := mkQ (1) 4
    use_rs := false
    unis := [(2, 6), (6, 2), (14, 2)]
    Si := [(2, mkQ (341) 2000), (6, mkQ (67) 2000), (8, mkQ (7) 10000), (30, mkQ (1) 25), (80, mkQ (23) 1250), (110, mkQ (49) 5000)]
    N_pools := [(10, mkQ (3269) 10000), (30, mkQ (16419) 10000), (50, mkQ (6107) 10000)]
    M_N := 180
    rho_tN := mkQ (2839) 2000 }

def qS2B : Iv := ⟨11806279728399349763, 11806279728399349884⟩
def qN2B : Iv := ⟨18352365222764645442, 18352365222764645563⟩
def rN2B : ℚ := mkQ (-4669) 1000000
def xAna2B : ℚ := mkQ (1) 10000000
def xHi2B : ℚ := mkQ (99) 100

def siv2B : SpecIv :=
  { qS := ⟨11806279728399349763, 11806279728399349884⟩
    qN := ⟨18352365222764645442, 18352365222764645563⟩
    cS := ⟨6640464345310201732, 6640464345310201853⟩
    cN := ⟨94378850944906053, 94378850944906174⟩
    rho1 := ⟨4611686018427387904, 4611686018427387904⟩
    omRho1 := ⟨13835058055282163712, 13835058055282163712⟩
    use_rs := false
    unis := [(2, ⟨55340232221128654848, 55340232221128654848⟩), (6, ⟨6148914691236517205, 6148914691236517206⟩), (14, ⟨2635249153387078802, 2635249153387078803⟩)]
    Si := [(2, ⟨3145169864567478550, 3145169864567478551⟩), (6, ⟨617965926469269979, 617965926469269980⟩), (8, ⟨12912720851596686, 12912720851596687⟩), (30, ⟨737869762948382064, 737869762948382065⟩), (80, ⟨339420090956255749, 339420090956255750⟩), (110, ⟨180778091922353605, 180778091922353606⟩)]
    N_pools := [(10, ⟨6030240637695652423, 6030240637695652424⟩), (30, ⟨30287709094623712798, 30287709094623712799⟩), (50, ⟨11265426605814423171, 11265426605814423172⟩)]
    M_N := 180
    tailCoeff := ⟨23980769426016651458, 23980769426016682205⟩ }

theorem siv2B_eq : mkSpecIv spec2B qS2B qN2B = siv2B := rfl

theorem rN2B_eq : rN2B = spec2B.p_N - spec2B.b := by
  simp only [rN2B, spec2B, mkQ_eq_div_2B]; norm_num

theorem xAna2B_le_x0 : xAna2B ≤ spec2B.x_0 := by
  simp only [xAna2B, spec2B, mkQ_eq_div_2B]; norm_num

theorem spec2B_Kmax_lt : spec2B.K_max < 8192 := by
  simp only [spec2B]; decide

theorem spec2B_valid : LayoutValid spec2B where
  hpN_pos := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hpN_lt_b := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hb_lt_one := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hx0_pos := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hx0_lt_one := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hD_pos := by simp only [spec2B]; decide
  hrho1_pos := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hrho1_lt_one := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hMN_ge := by simp only [spec2B]; decide
  hMN_lt_Kmax := by simp only [spec2B]; decide
  hrho_tN_pos := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hKmax_mono := by simp only [spec2B, mkQ_eq_div_2B]; norm_num
  hunis_valid := by
    intro kc hkc
    simp only [spec2B, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl | rfl <;> simp [spec2B]
  hSi_valid := by
    intro kd hkd
    simp only [spec2B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hN_valid := by
    intro kd hkd
    simp only [spec2B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl <;>
      (simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hint_x0 := rat_den_eq_one_of_eq_int_2B (k := 42) (by
    simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hint_rho1 := rat_den_eq_one_of_eq_int_2B (k := 52500) (by
    simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hint_rs := by simp only [spec2B]; decide
  hint_unis := by
    intro kc hkc
    simp only [spec2B, List.mem_cons, List.not_mem_nil, or_false] at hkc
    rcases hkc with rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_2B (k := 630000) (by simp only [spec2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 70000) (by simp only [spec2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 30000) (by simp only [spec2B]; norm_num)
  hint_Si := by
    intro kd hkd
    simp only [spec2B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_2B (k := 35805) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 7035) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 147) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 8400) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 3864) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 2058) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hint_N := by
    intro kd hkd
    simp only [spec2B, List.mem_cons, List.not_mem_nil, or_false] at hkd
    rcases hkd with rfl | rfl | rfl
    · exact rat_den_eq_one_of_eq_int_2B (k := 68649) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 344799) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
    · exact rat_den_eq_one_of_eq_int_2B (k := 128247) (by simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hint_tN := rat_den_eq_one_of_eq_int_2B (k := 298095) (by
    simp only [spec2B, mkQ_eq_div_2B]; norm_num)
  hslack_S := by
    simp only [spec2B, LayoutSpec.totS, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_2B]
    norm_num
  hslack_N := by
    simp only [spec2B, LayoutSpec.totN, List.map, List.sum_cons, List.sum_nil, mkQ_eq_div_2B]
    norm_num

theorem qS2B_ok : checkPow3Bracket (-spec2B.b) qS2B = true := rfl
theorem qN2B_ok : checkPow3Bracket rN2B qN2B = true := rfl
theorem r1_2B_ok : checkR1 spec2B qS2B qN2B xAna2B = true := rfl
theorem r3_2B_ok : checkR3 spec2B qS2B xHi2B = true := rfl

theorem qS2B_mem : qS2B.mem (qS spec2B) := by
  have := checkPow3Bracket_sound qS2B_ok
  unfold qS; simpa using this

theorem qN2B_mem : qN2B.mem (qN spec2B) := by
  have := checkPow3Bracket_sound qN2B_ok
  rw [rN2B_eq] at this
  unfold qN; simpa using this

end VPlusTetra
