/-
VPlusTetra.VPlusInterval
========================
Tier 1A Pure-Kernel 64-Bit Dyadic Fixed-Point `Int` Interval Engine & Soundness Bridge:
- Strictly computable top half (pure `Int`/`Nat`/`Bool`/`ℚ`/`Option`/`List`, structural recursion
  only, zero `termination_by`, zero `Classical`):
  - Scale `S = 2^64 = 18446744073709551616`
  - Exact floor/ceil integer division `divFloor`, `divCeil`
  - `Iv` & `IvDual` interval arithmetic, structural binary exponentiation `powBinAux`
  - Pure-integer `artanhLo` / `artanhHi`, `ln2Iv` / `ln3Iv`, non-recursive 7-step `natLog2Fast`,
    range-reduced `logPt` / `ivLog`
  - Fast 2-product nonnegative Horner `tailSPt`
  - Separate value-only `evalPsiVal` (for box midpoint) and derivative-tracking `evalPsiDual`
    (for full box `X`), plus precomputed `SpecIv` / `BoxIv`
  - Pure-`Bool` checkers: `checkLayoutValid`, `checkPow3Bracket`, `checkR1`, `checkR3`,
    `checkBox`, `checkBoxes`
- Soundness bottom half over `ℝ` backed by `VPlusTetra.LogBounds` and `VPlusTetra.VPlusAnalytic`:
  - `ln2Iv_mem`, `ln3Iv_mem` (proved directly from `LogBounds.log_bounds_of_ge_one` + `rfl`)
  - `logPt_mem`, `checkPow3Bracket_sound`
  - `evalPsiVal_mem`, `evalPsiDual_mem` (with exact `HasDerivAt`)
  - `centered_mvt_bound` via `exists_hasDerivAt_eq_slope`
  - `checkBox_sound`, `checkBoxes_sound`, `checkR1_sound`, `checkR3_sound`, `checkLayoutValid_sound`
  - Master certificate bridge `cert_covers_Icc` ready for pure-`rfl` split certificate modules.

Pure-kernel: zero `sorry`, zero custom axioms, zero `native_decide`.
-/
import VPlusTetra.LogBounds
import VPlusTetra.VPlusAnalytic

namespace VPlusTetra

open scoped BigOperators

/-! ============================================================================
    PART I: STRICTLY COMPUTABLE 64-BIT DYADIC FIXED-POINT INTERVAL ENGINE
    (Pure `Int`/`Nat`/`Bool`/`ℚ`/`Option`/`List`, structural recursion ONLY)
============================================================================ -/

/-- Fixed-point scale `S = 2^64`. -/
def dyadicScale : Int := 18446744073709551616

/-- Exact floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` rounds toward `-∞`). -/
def divFloor (a b : Int) : Int := Int.ediv a b

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`. -/
def divCeil (a b : Int) : Int := -Int.ediv (-a) b

/-- Dyadic fixed-point interval `[lo / S, hi / S]`. -/
structure Iv where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- Interval dual number `(v, d)` tracking value and derivative simultaneously. -/
structure IvDual where
  v : Iv
  d : Iv
  deriving Repr, DecidableEq

def Iv.zero : Iv := ⟨0, 0⟩
def Iv.one : Iv := ⟨dyadicScale, dyadicScale⟩
def Iv.half : Iv := ⟨9223372036854775808, 9223372036854775808⟩
def Iv.quarter : Iv := ⟨4611686018427387904, 4611686018427387904⟩
def Iv.eighth : Iv := ⟨2305843009213693952, 2305843009213693952⟩

/-- Pure-kernel rational constructor reducing `.num` and `.den` by `rfl` without `Rat.div`/`Nat.gcd`. -/
abbrev mkQ (n : Int) (d : Nat) (hd : d ≠ 0 := by decide) (hr : n.natAbs.Coprime d := by decide) : ℚ :=
  { num := n, den := d, den_nz := hd, reduced := hr }

def Iv.ofInt (n : Int) : Iv := ⟨n * dyadicScale, n * dyadicScale⟩

def Iv.ofFrac (num : Int) (den : Nat) : Iv :=
  ⟨divFloor (num * dyadicScale) (den : Int),
   divCeil (num * dyadicScale) (den : Int)⟩

def Iv.ofRat (q : ℚ) : Iv :=
  Iv.ofFrac q.num q.den

def Iv.ofRatBounds (xL xR : ℚ) : Iv :=
  ⟨divFloor (xL.num * dyadicScale) (xL.den : Int),
   divCeil (xR.num * dyadicScale) (xR.den : Int)⟩

def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Iv.sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def Iv.neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

def Iv.mul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨divFloor (min (min p1 p2) (min p3 p4)) dyadicScale,
   divCeil (max (max p1 p2) (max p3 p4)) dyadicScale⟩

def Iv.invPos (a : Iv) : Option Iv :=
  if decide (0 < a.lo) && decide (a.lo ≤ a.hi) then
    some ⟨divFloor (dyadicScale * dyadicScale) a.hi,
          divCeil (dyadicScale * dyadicScale) a.lo⟩
  else none

def Iv.divPos (a b : Iv) : Option Iv :=
  match Iv.invPos b with
  | some inv => some (Iv.mul a inv)
  | none => none

/-- Structural binary exponentiation with fuel `13` (covers all `n < 8192`, well above `K_max = 5000`). -/
def Iv.powBinAux : Nat → Iv → Nat → Iv
  | 0, _, _ => Iv.one
  | fuel + 1, base, n =>
    if n == 0 then Iv.one
    else if n == 1 then base
    else
      let half := Iv.powBinAux fuel (Iv.mul base base) (n / 2)
      if n % 2 == 0 then half else Iv.mul half base

def Iv.powNat (base : Iv) (n : Nat) : Iv :=
  Iv.powBinAux 13 base n

def Iv.maxAbs (a : Iv) : Int := max (-a.lo) a.hi

def Iv.maxSelfInv (a : Iv) : Option Iv :=
  if decide (dyadicScale ≤ a.lo) then some a
  else if decide (a.hi ≤ dyadicScale) then Iv.invPos a
  else match Iv.invPos a with
    | some inv => some ⟨dyadicScale, max a.hi inv.hi⟩
    | none => none

/-- Pure-integer lower bound on `artanhSum N (tLo / S)` via structural loop on `N`. -/
def artanhLoAux (t2 : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, acc => acc
  | rem + 1, j, pw, acc =>
    let acc' := acc + divFloor (2 * pw) ((2 * j + 1 : Nat) : Int)
    let pw' := divFloor (pw * t2) dyadicScale
    artanhLoAux t2 rem (j + 1) pw' acc'

def artanhLo (tLo : Int) (N : Nat) : Int :=
  let t2 := divFloor (tLo * tLo) dyadicScale
  artanhLoAux t2 N 0 tLo 0

/-- Pure-integer upper bound on `artanhSum N (tHi / S) + 2*(tHi/S)^(2N+1)/((2N+1)*(1-(tHi/S)^2))`. -/
def artanhHiAux (t2 : Int) : Nat → Nat → Int → Int → Int × Int
  | 0, _, pw, acc => (pw, acc)
  | rem + 1, j, pw, acc =>
    let acc' := acc + divCeil (2 * pw) ((2 * j + 1 : Nat) : Int)
    let pw' := divCeil (pw * t2) dyadicScale
    artanhHiAux t2 rem (j + 1) pw' acc'

def artanhHi (tHi : Int) (N : Nat) : Option Int :=
  let t2 := divCeil (tHi * tHi) dyadicScale
  if decide (t2 < dyadicScale) then
    let (pw, acc) := artanhHiAux t2 N 0 tHi 0
    let rem := divCeil (2 * pw * dyadicScale) (((2 * N + 1 : Nat) : Int) * (dyadicScale - t2))
    some (acc + rem)
  else none

/-- Precomputed 64-bit dyadic brackets for `ln 2` and `ln 3`, proved sound via `VPlusTetra.LogBounds`. -/
def ln2Iv : Iv := ⟨12786308645202655650, 12786308645202655677⟩
def ln3Iv : Iv := ⟨20265819725292939622, 20265819725292939668⟩

/-- Non-recursive 7-step binary search for `⌊log₂ n⌋` (exact for `1 ≤ n < 2^128`; pure GMP `Nat`). -/
def natLog2Fast (n0 : Nat) : Nat :=
  let (n1, r1) := if n0 ≥ 18446744073709551616 then (n0 / 18446744073709551616, 64) else (n0, 0)
  let (n2, r2) := if n1 ≥ 4294967296 then (n1 / 4294967296, r1 + 32) else (n1, r1)
  let (n3, r3) := if n2 ≥ 65536 then (n2 / 65536, r2 + 16) else (n2, r2)
  let (n4, r4) := if n3 ≥ 256 then (n3 / 256, r3 + 8) else (n3, r3)
  let (n5, r5) := if n4 ≥ 16 then (n4 / 16, r4 + 4) else (n4, r4)
  let (n6, r6) := if n5 ≥ 4 then (n5 / 4, r5 + 2) else (n5, r5)
  if n6 ≥ 2 then r6 + 1 else r6

/-- Shift integer `2 ^ k_nat` via `Nat.pow` (pure primitive GMP). -/
def pow2Int (k : Nat) : Int := ((2 ^ k : Nat) : Int)

/-- Pure-kernel range-reduced natural logarithm of positive fixed-point `n / S`. -/
def logPt (n : Int) (N : Nat := 10) : Option Iv :=
  if decide (0 < n) then
    let b := natLog2Fast n.toNat
    let kNat := if decide (3 * n ≥ pow2Int (b + 2)) then b + 1 else b
    let d := pow2Int kNat
    let k : Int := (kNat : Int) - 64
    let sh : Iv := if decide (0 ≤ k) then ⟨k * ln2Iv.lo, k * ln2Iv.hi⟩ else ⟨k * ln2Iv.hi, k * ln2Iv.lo⟩
    if decide (d ≤ n) then
      let p := n - d
      let q := n + d
      let tLo := divFloor (p * dyadicScale) q
      let tHi := divCeil (p * dyadicScale) q
      if decide (0 ≤ tLo) && decide (tHi < dyadicScale) then
        match artanhHi tHi N with
        | some uHi => some ⟨artanhLo tLo N + sh.lo, uHi + sh.hi⟩
        | none => none
      else none
    else
      let p := d - n
      let q := d + n
      let tLo := divFloor (p * dyadicScale) q
      let tHi := divCeil (p * dyadicScale) q
      if decide (0 ≤ tLo) && decide (tHi < dyadicScale) then
        match artanhHi tHi N with
        | some aHi => some ⟨-aHi + sh.lo, -artanhLo tLo N + sh.hi⟩
        | none => none
      else none
  else none

/-- Interval natural logarithm using monotonicity of `Real.log`. -/
def ivLog (a : Iv) (N : Nat := 10) : Option Iv :=
  if decide (0 < a.lo) && decide (a.lo ≤ a.hi) then
    match logPt a.lo N with
    | none => none
    | some l =>
      if a.lo == a.hi then some l
      else match logPt a.hi N with
        | none => none
        | some r => some ⟨l.lo, r.hi⟩
  else none

/-- Fast 2-product nonnegative Horner loop for `∑_{j=1}^{K} (y_int/S)^j / j`. -/
def tailSumHornerAux (yInt : Int) : Nat → Int → Int → Int × Int
  | 0, sLo, sHi => (sLo, sHi)
  | k + 1, sLo, sHi =>
    let j : Int := ((k + 1 : Nat) : Int)
    let sLo' := divFloor ((sLo + divFloor dyadicScale j) * yInt) dyadicScale
    let sHi' := divCeil ((sHi + divCeil dyadicScale j) * yInt) dyadicScale
    tailSumHornerAux yInt k sLo' sHi'

/-- Point enclosure of `tailS M_N (xInt / S)` for `0 < xInt < S`. -/
def tailSPt (xInt : Int) (M_N : Nat) (N : Nat := 10) : Option Iv :=
  if decide (0 < xInt) && decide (xInt < dyadicScale) then
    let yInt := dyadicScale - xInt
    let (sLo, sHi) := tailSumHornerAux yInt (M_N - 2) 0 0
    match logPt xInt N with
    | some lx => some ⟨-lx.hi - sHi, -lx.lo - sLo⟩
    | none => none
  else none

/-- Enclosure of `tailS M_N` on an interval `xIv ⊂ (0, 1)` using antitonicity of `tailS`. -/
def tailSIv (xIv : Iv) (M_N : Nat) : Option Iv :=
  if decide (0 < xIv.lo) && decide (xIv.lo ≤ xIv.hi) && decide (xIv.hi < dyadicScale) then
    match tailSPt xIv.lo M_N with
    | none => none
    | some sHi =>
      if xIv.lo == xIv.hi then some sHi
      else match tailSPt xIv.hi M_N with
        | none => none
        | some sLo => some ⟨sLo.lo, sHi.hi⟩
  else none

/-- Structural harmonic number enclosure for `∑_{j=1}^{K} 1 / j`. -/
def harmIvAux : Nat → Int → Int → Iv
  | 0, lo, hi => ⟨lo, hi⟩
  | k + 1, lo, hi =>
    let j : Int := ((k + 1 : Nat) : Int)
    harmIvAux k (lo + divFloor dyadicScale j) (hi + divCeil dyadicScale j)

def harmIv (K : Nat) : Iv := harmIvAux K 0 0

/-! ### `IvDual` Operations -/

def IvDual.const (c : Iv) : IvDual := ⟨c, Iv.zero⟩
def IvDual.add (a b : IvDual) : IvDual := ⟨Iv.add a.v b.v, Iv.add a.d b.d⟩
def IvDual.sub (a b : IvDual) : IvDual := ⟨Iv.sub a.v b.v, Iv.sub a.d b.d⟩
def IvDual.neg (a : IvDual) : IvDual := ⟨Iv.neg a.v, Iv.neg a.d⟩
def IvDual.scale (c : Iv) (a : IvDual) : IvDual := ⟨Iv.mul c a.v, Iv.mul c a.d⟩
def IvDual.mul (a b : IvDual) : IvDual :=
  ⟨Iv.mul a.v b.v, Iv.add (Iv.mul a.d b.v) (Iv.mul a.v b.d)⟩

def IvDual.divPos (a b : IvDual) : Option IvDual :=
  match Iv.invPos b.v with
  | none => none
  | some inv =>
    let v := Iv.mul a.v inv
    let inv2 := Iv.mul inv inv
    let d := Iv.mul (Iv.sub (Iv.mul a.d b.v) (Iv.mul a.v b.d)) inv2
    some ⟨v, d⟩

def IvDual.log (a : IvDual) : Option IvDual :=
  match ivLog a.v, Iv.invPos a.v with
  | some lv, some inv => some ⟨lv, Iv.mul a.d inv⟩
  | _, _ => none

def IvDual.powNat (a : IvDual) (n : Nat) : IvDual :=
  if n == 0 then ⟨Iv.one, Iv.zero⟩
  else if n == 1 then a
  else
    let vnm1 := Iv.powNat a.v (n - 1)
    ⟨Iv.mul vnm1 a.v, Iv.mul (Iv.mul (Iv.ofInt (n : Int)) vnm1) a.d⟩

def IvDual.entropy (z : IvDual) : Option IvDual :=
  let oz := Iv.sub Iv.one z.v
  match ivLog z.v, ivLog oz with
  | some lz, some loz =>
    some ⟨Iv.sub (Iv.neg (Iv.mul z.v lz)) (Iv.mul oz loz), Iv.mul z.d (Iv.sub loz lz)⟩
  | _, _ => none

/-! ### Certificate Data Structures & Precomputed `SpecIv` / `BoxIv` -/

/-- Pure-data Region 2 box certificate (exact rationals matching `vplus_compact_certificate.json`). -/
structure BoxCert where
  xL : ℚ
  xR : ℚ
  V1 : ℚ
  V2 : ℚ
  W2 : ℚ
  lam0 : ℚ
  V_unis : List ℚ
  deriving Repr, DecidableEq

/-- Precomputed dyadic intervals for a `LayoutSpec`, computed once per certificate (not per box). -/
structure SpecIv where
  qS : Iv
  qN : Iv
  cS : Iv
  cN : Iv
  rho1 : Iv
  omRho1 : Iv
  use_rs : Bool
  unis : List (Nat × Iv)
  Si : List (Nat × Iv)
  N_pools : List (Nat × Iv)
  M_N : Nat
  tailCoeff : Iv
  deriving Repr, DecidableEq

def mkSpecIv (spec : LayoutSpec) (qSIv qNIv : Iv) : SpecIv :=
  let cS := Iv.sub Iv.one qSIv
  let cN := Iv.sub Iv.one qNIv
  let rho1 := Iv.ofRat spec.rho1
  let rhoTN := Iv.ofRat spec.rho_tN
  { qS := qSIv
    qN := qNIv
    cS := cS
    cN := cN
    rho1 := rho1
    omRho1 := Iv.sub Iv.one rho1
    use_rs := spec.use_rs
    unis := spec.unis.map fun kc => (kc.1, Iv.ofFrac (kc.2 : Int) kc.1)
    Si := spec.Si.map fun kd => (kd.1, Iv.ofRat kd.2)
    N_pools := spec.N_pools.map fun kd => (kd.1, Iv.ofRat kd.2)
    M_N := spec.M_N
    tailCoeff := Iv.mul cN (Iv.mul rhoTN (Iv.ofInt ((spec.M_N - 1 : Nat) : Int))) }

/-- Precomputed box-constant intervals so `logPt` on `V1, V2, W2, V_unis` runs ONCE per box. -/
structure BoxIv where
  V1 : Iv
  lV1 : Iv
  V2 : Iv
  W2 : Iv
  lam0 : Iv
  lV2 : Iv
  lW2 : Iv
  inv4cAA : Iv
  qSV2 : Iv
  qSW2 : Iv
  V2W2 : Iv
  V2sq : Iv
  V_unis : List (Iv × Iv)

def mkUniIvList : List ℚ → Option (List (Iv × Iv))
  | [] => some []
  | v :: vs =>
    let vIv := Iv.ofRat v
    match ivLog vIv, mkUniIvList vs with
    | some lv, some rest => some ((vIv, lv) :: rest)
    | _, _ => none

def mkBoxIv (siv : SpecIv) (box : BoxCert) : Option BoxIv :=
  let V1 := Iv.ofRat box.V1
  match ivLog V1, mkUniIvList box.V_unis with
  | some lV1, some vUnis =>
    if !siv.use_rs then
      some { V1 := V1, lV1 := lV1, V2 := Iv.one, W2 := Iv.one, lam0 := Iv.zero,
             lV2 := Iv.zero, lW2 := Iv.zero, inv4cAA := Iv.one,
             qSV2 := Iv.one, qSW2 := Iv.one, V2W2 := Iv.one, V2sq := Iv.one,
             V_unis := vUnis }
    else
      let V2 := Iv.ofRat box.V2
      let W2 := Iv.ofRat box.W2
      let lam0 := Iv.ofRat box.lam0
      if decide (siv.qS.hi ≤ V2.lo) && decide (siv.qS.hi ≤ W2.lo) then
        match Iv.maxSelfInv V2, ivLog V2, ivLog W2 with
        | some maxV, some lV2, some lW2 =>
          match Iv.divPos siv.cS (Iv.mul (Iv.ofInt 4) (Iv.add Iv.one siv.qS)) with
          | none => none
          | some fracC =>
            let cAAIv := Iv.sub Iv.eighth (Iv.mul fracC maxV)
            match Iv.invPos (Iv.mul (Iv.ofInt 4) cAAIv) with
            | none => none
            | some inv4cAA =>
              if decide (0 < cAAIv.lo) then
                some { V1 := V1, lV1 := lV1, V2 := V2, W2 := W2, lam0 := lam0,
                       lV2 := lV2, lW2 := lW2, inv4cAA := inv4cAA,
                       qSV2 := Iv.mul siv.qS V2, qSW2 := Iv.mul siv.qS W2,
                       V2W2 := Iv.mul V2 W2, V2sq := Iv.mul V2 V2,
                       V_unis := vUnis }
              else none
        | _, _, _ => none
      else none
  | _, _ => none

/-! ### Value-Only `evalPsiVal` (Midpoint) & Derivative-Tracking `evalPsiDual` (Box) -/

def evalUnisVal (cS xIv yIv : Iv) : List (Nat × Iv) → List (Iv × Iv) → Option Iv
  | [], [] => some Iv.zero
  | (kU, densU) :: us, (vIv, lvIv) :: vs =>
    let h := Iv.add yIv (Iv.mul xIv vIv)
    let arg := Iv.sub (Iv.powNat h kU)
      (Iv.mul (Iv.mul xIv (Iv.powNat yIv (kU - 1))) (Iv.mul (Iv.ofInt (kU : Int)) (Iv.mul cS vIv)))
    match ivLog arg, evalUnisVal cS xIv yIv us vs with
    | some larg, some rest =>
      let term := Iv.mul (Iv.sub larg (Iv.mul xIv (Iv.mul (Iv.ofInt (kU : Int)) lvIv))) densU
      some (Iv.add term rest)
    | _, _ => none
  | _, _ => none

def evalPool4Val (cQ xIv yIv : Iv) : List (Nat × Iv) → Option Iv
  | [] => some Iv.zero
  | (k, dens) :: ks =>
    let arg := if k == 1 then Iv.sub Iv.one (Iv.mul xIv cQ)
      else Iv.sub Iv.one (Iv.mul (Iv.mul xIv (Iv.powNat yIv (k - 1))) (Iv.mul (Iv.ofInt (k : Int)) cQ))
    match ivLog arg, evalPool4Val cQ xIv yIv ks with
    | some larg, some rest => some (Iv.add (Iv.mul larg dens) rest)
    | _, _ => none

def evalPsiVal (siv : SpecIv) (biv : BoxIv) (xIv : Iv) : Option Iv :=
  let yIv := Iv.sub Iv.one xIv
  if decide (0 < xIv.lo) && decide (0 < yIv.lo) then
    let baseOpt : Option Iv :=
      if siv.use_rs then some Iv.zero
      else match ivLog xIv, ivLog yIv with
        | some lx, some ly => some (Iv.sub (Iv.neg (Iv.mul xIv lx)) (Iv.mul yIv ly))
        | _, _ => none
    let p1Opt : Option Iv :=
      match ivLog (Iv.add yIv (Iv.mul xIv (Iv.mul siv.qS biv.V1))),
            ivLog (Iv.add yIv (Iv.mul xIv biv.V1)) with
      | some la1, some la2 =>
        some (Iv.sub (Iv.add (Iv.mul siv.rho1 la1) (Iv.mul siv.omRho1 la2)) (Iv.mul xIv biv.lV1))
      | _, _ => none
    let p2Opt : Option Iv :=
      if !siv.use_rs then some Iv.zero
      else
        let halfT0 := Iv.mul (Iv.mul (Iv.mul xIv biv.lam0) yIv) Iv.half
        let u0 := Iv.add xIv halfT0
        let v0 := Iv.sub xIv halfT0
        let ou0 := Iv.sub Iv.one u0
        let ov0 := Iv.sub Iv.one v0
        if decide (0 < u0.lo) && decide (0 < ou0.lo) && decide (0 < v0.lo) && decide (0 < ov0.lo) then
          let Pab := Iv.add (Iv.add (Iv.mul ou0 ov0) (Iv.mul (Iv.mul u0 ov0) biv.qSV2))
            (Iv.add (Iv.mul (Iv.mul ou0 v0) biv.qSW2) (Iv.mul (Iv.mul u0 v0) biv.V2W2))
          let dPab := Iv.mul (Iv.sub
            (Iv.add (Iv.mul ov0 (Iv.sub biv.qSV2 Iv.one)) (Iv.mul v0 (Iv.sub biv.V2W2 biv.qSW2)))
            (Iv.add (Iv.mul ou0 (Iv.sub biv.qSW2 Iv.one)) (Iv.mul u0 (Iv.sub biv.V2W2 biv.qSV2)))) Iv.half
          let twoQSV2 := Iv.mul (Iv.ofInt 2) biv.qSV2
          let Paa := Iv.add (Iv.add (Iv.mul ou0 ou0) (Iv.mul (Iv.mul u0 ou0) twoQSV2))
            (Iv.mul (Iv.mul u0 u0) biv.V2sq)
          let dPaa := Iv.add (Iv.mul ou0 (Iv.sub biv.qSV2 Iv.one))
            (Iv.mul u0 (Iv.sub biv.V2sq biv.qSV2))
          match ivLog Pab, ivLog Paa, ivLog u0, ivLog ou0, ivLog v0, ivLog ov0,
                Iv.divPos dPab Pab, Iv.divPos dPaa Paa with
          | some lPab, some lPaa, some lu0, some lou0, some lv0, some lov0, some qAB, some qAA =>
            let HeU := Iv.sub (Iv.neg (Iv.mul u0 lu0)) (Iv.mul ou0 lou0)
            let HeV := Iv.sub (Iv.neg (Iv.mul v0 lv0)) (Iv.mul ov0 lov0)
            let c72 := Iv.ofFrac 7 2
            let c74 := Iv.ofFrac 7 4
            let c32 := Iv.ofFrac 3 2
            let G2He := Iv.add (Iv.sub (Iv.sub
              (Iv.add (Iv.mul (Iv.ofInt 3) lPab) (Iv.mul Iv.quarter lPaa))
              (Iv.mul u0 (Iv.mul c72 biv.lV2)))
              (Iv.mul v0 (Iv.mul (Iv.ofInt 3) biv.lW2)))
              (Iv.mul (Iv.add HeU HeV) Iv.half)
            let G2p := Iv.sub (Iv.add (Iv.sub
              (Iv.add (Iv.mul (Iv.ofInt 3) qAB) (Iv.mul Iv.quarter qAA))
              (Iv.mul c74 biv.lV2))
              (Iv.mul c32 biv.lW2))
              (Iv.mul (Iv.sub (Iv.sub (Iv.add lu0 lov0) lou0) lv0) Iv.quarter)
            some (Iv.add G2He (Iv.mul (Iv.mul (Iv.mul G2p G2p) (Iv.mul xIv yIv)) biv.inv4cAA))
          | _, _, _, _, _, _, _, _ => none
        else none
    match baseOpt, p1Opt, p2Opt,
          evalUnisVal siv.cS xIv yIv siv.unis biv.V_unis,
          evalPool4Val siv.cS xIv yIv siv.Si,
          evalPool4Val siv.cN xIv yIv siv.N_pools,
          tailSIv xIv siv.M_N with
    | some b, some p1, some p2, some p3, some p4S, some p4N, some sIv =>
      let p5 := Iv.neg (Iv.mul (Iv.mul xIv sIv) siv.tailCoeff)
      some (Iv.add (Iv.add (Iv.add (Iv.add (Iv.add (Iv.add b p1) p2) p3) p4S) p4N) p5)
    | _, _, _, _, _, _, _ => none
  else none

def evalUnisDual (cS : Iv) (xd yd : IvDual) : List (Nat × Iv) → List (Iv × Iv) → Option IvDual
  | [], [] => some ⟨Iv.zero, Iv.zero⟩
  | (kU, densU) :: us, (vIv, lvIv) :: vs =>
    let h := IvDual.add yd (IvDual.scale vIv xd)
    let arg := IvDual.sub (IvDual.powNat h kU)
      (IvDual.scale (Iv.mul (Iv.ofInt (kU : Int)) (Iv.mul cS vIv))
        (IvDual.mul xd (IvDual.powNat yd (kU - 1))))
    match IvDual.log arg, evalUnisDual cS xd yd us vs with
    | some larg, some rest =>
      let term := IvDual.scale densU (IvDual.sub larg (IvDual.scale (Iv.mul (Iv.ofInt (kU : Int)) lvIv) xd))
      some (IvDual.add term rest)
    | _, _ => none
  | _, _ => none

def evalPool4Dual (cQ : Iv) (xd yd : IvDual) : List (Nat × Iv) → Option IvDual
  | [] => some ⟨Iv.zero, Iv.zero⟩
  | (k, dens) :: ks =>
    let arg := if k == 1 then IvDual.sub (IvDual.const Iv.one) (IvDual.scale cQ xd)
      else IvDual.sub (IvDual.const Iv.one)
        (IvDual.scale (Iv.mul (Iv.ofInt (k : Int)) cQ) (IvDual.mul xd (IvDual.powNat yd (k - 1))))
    match IvDual.log arg, evalPool4Dual cQ xd yd ks with
    | some larg, some rest => some (IvDual.add (IvDual.scale dens larg) rest)
    | _, _ => none

def evalPsiDual (siv : SpecIv) (biv : BoxIv) (xIv : Iv) : Option IvDual :=
  let xd : IvDual := ⟨xIv, Iv.one⟩
  let yd : IvDual := ⟨Iv.sub Iv.one xIv, Iv.neg Iv.one⟩
  if decide (0 < xIv.lo) && decide (0 < yd.v.lo) then
    let baseOpt : Option IvDual :=
      if siv.use_rs then some ⟨Iv.zero, Iv.zero⟩ else IvDual.entropy xd
    let p1Opt : Option IvDual :=
      match IvDual.log (IvDual.add yd (IvDual.scale (Iv.mul siv.qS biv.V1) xd)),
            IvDual.log (IvDual.add yd (IvDual.scale biv.V1 xd)) with
      | some la1, some la2 =>
        some (IvDual.sub (IvDual.add (IvDual.scale siv.rho1 la1) (IvDual.scale siv.omRho1 la2))
          (IvDual.scale biv.lV1 xd))
      | _, _ => none
    let p2Opt : Option IvDual :=
      if !siv.use_rs then some ⟨Iv.zero, Iv.zero⟩
      else
        let halfT0 := IvDual.scale (Iv.mul biv.lam0 Iv.half) (IvDual.mul xd yd)
        let u0 := IvDual.add xd halfT0
        let v0 := IvDual.sub xd halfT0
        let ou0 := IvDual.sub (IvDual.const Iv.one) u0
        let ov0 := IvDual.sub (IvDual.const Iv.one) v0
        if decide (0 < u0.v.lo) && decide (0 < ou0.v.lo) && decide (0 < v0.v.lo) && decide (0 < ov0.v.lo) then
          let Pab := IvDual.add (IvDual.add (IvDual.mul ou0 ov0) (IvDual.scale biv.qSV2 (IvDual.mul u0 ov0)))
            (IvDual.add (IvDual.scale biv.qSW2 (IvDual.mul ou0 v0)) (IvDual.scale biv.V2W2 (IvDual.mul u0 v0)))
          let dPab := IvDual.scale Iv.half (IvDual.sub
            (IvDual.add (IvDual.scale (Iv.sub biv.qSV2 Iv.one) ov0) (IvDual.scale (Iv.sub biv.V2W2 biv.qSW2) v0))
            (IvDual.add (IvDual.scale (Iv.sub biv.qSW2 Iv.one) ou0) (IvDual.scale (Iv.sub biv.V2W2 biv.qSV2) u0)))
          let twoQSV2 := Iv.mul (Iv.ofInt 2) biv.qSV2
          let Paa := IvDual.add (IvDual.add (IvDual.mul ou0 ou0) (IvDual.scale twoQSV2 (IvDual.mul u0 ou0)))
            (IvDual.scale biv.V2sq (IvDual.mul u0 u0))
          let dPaa := IvDual.add (IvDual.scale (Iv.sub biv.qSV2 Iv.one) ou0)
            (IvDual.scale (Iv.sub biv.V2sq biv.qSV2) u0)
          match IvDual.log Pab, IvDual.log Paa,
                IvDual.log u0, IvDual.log ou0, IvDual.log v0, IvDual.log ov0,
                IvDual.entropy u0, IvDual.entropy v0,
                IvDual.divPos dPab Pab, IvDual.divPos dPaa Paa with
          | some lPab, some lPaa, some lu0, some lou0, some lv0, some lov0,
            some eu0, some ev0, some qAB, some qAA =>
            let c72 := Iv.ofFrac 7 2
            let c74 := Iv.ofFrac 7 4
            let c32 := Iv.ofFrac 3 2
            let G2He := IvDual.add (IvDual.sub (IvDual.sub
              (IvDual.add (IvDual.scale (Iv.ofInt 3) lPab) (IvDual.scale Iv.quarter lPaa))
              (IvDual.scale (Iv.mul c72 biv.lV2) u0))
              (IvDual.scale (Iv.mul (Iv.ofInt 3) biv.lW2) v0))
              (IvDual.scale Iv.half (IvDual.add eu0 ev0))
            let G2p := IvDual.sub (IvDual.add (IvDual.sub
              (IvDual.add (IvDual.scale (Iv.ofInt 3) qAB) (IvDual.scale Iv.quarter qAA))
              (IvDual.const (Iv.mul c74 biv.lV2)))
              (IvDual.const (Iv.mul c32 biv.lW2)))
              (IvDual.scale Iv.quarter (IvDual.sub (IvDual.sub (IvDual.add lu0 lov0) lou0) lv0))
            some (IvDual.add G2He (IvDual.scale biv.inv4cAA
              (IvDual.mul (IvDual.mul G2p G2p) (IvDual.mul xd yd))))
          | _, _, _, _, _, _, _, _, _, _ => none
        else none
    match baseOpt, p1Opt, p2Opt,
          evalUnisDual siv.cS xd yd siv.unis biv.V_unis,
          evalPool4Dual siv.cS xd yd siv.Si,
          evalPool4Dual siv.cN xd yd siv.N_pools,
          tailSIv xIv siv.M_N with
    | some b, some p1, some p2, some p3, some p4S, some p4N, some sIv =>
      let xSd : IvDual := ⟨Iv.mul xIv sIv, Iv.sub sIv (Iv.powNat yd.v (siv.M_N - 2))⟩
      let p5 := IvDual.neg (IvDual.scale siv.tailCoeff xSd)
      some (IvDual.add (IvDual.add (IvDual.add (IvDual.add (IvDual.add (IvDual.add b p1) p2) p3) p4S) p4N) p5)
    | _, _, _, _, _, _, _ => none
  else none

/-! ### Pure-`Bool` Certificate Checkers (Evaluated by Kernel `rfl`) -/

/-- Pure-`Bool` checker for `LayoutValid spec`. -/
def checkLayoutValid (spec : LayoutSpec) : Bool :=
  decide (0 < spec.p_N) &&
  decide (spec.p_N < spec.b) &&
  decide (spec.b < 1) &&
  decide (0 < spec.x_0) &&
  decide (spec.x_0 < 1) &&
  decide (1 ≤ spec.D) &&
  decide (0 < spec.rho1) &&
  decide (spec.rho1 < 1) &&
  decide (3 ≤ spec.M_N) &&
  decide (spec.M_N < spec.K_max) &&
  decide (spec.M_N < 8192) &&
  decide (spec.K_max < 8192) &&
  decide (0 < spec.rho_tN) &&
  decide ((1 : ℚ) ≤ (spec.K_max : ℚ) * spec.x_0) &&
  spec.unis.all (fun kc => decide (2 ≤ kc.1) && decide (1 ≤ kc.2) && decide (kc.1 ≤ spec.K_max)) &&
  spec.Si.all (fun kd => decide (1 ≤ kd.1) && decide (kd.1 ≤ spec.K_max) && decide (0 < kd.2)) &&
  spec.N_pools.all (fun kd => decide (1 ≤ kd.1) && decide (kd.1 ≤ spec.K_max) && decide (0 < kd.2)) &&
  decide ((spec.x_0 * (spec.D : ℚ)).den = 1) &&
  decide ((spec.rho1 * (spec.D : ℚ)).den = 1) &&
  (!spec.use_rs || decide (spec.D % 4 = 0)) &&
  spec.unis.all (fun kc => decide (((kc.2 : ℚ) / (kc.1 : ℚ) * (spec.D : ℚ)).den = 1)) &&
  spec.Si.all (fun kd => decide ((kd.2 * (spec.D : ℚ)).den = 1)) &&
  spec.N_pools.all (fun kd => decide ((kd.2 * (spec.D : ℚ)).den = 1)) &&
  decide ((spec.rho_tN * (spec.D : ℚ)).den = 1) &&
  decide ((4 : ℚ) ≤ (4 * (1 - spec.x_0) - spec.totS) * (spec.D : ℚ)) &&
  decide ((4 : ℚ) ≤ (4 * (1 - spec.x_0) - spec.totN) * (spec.D : ℚ))

/-- Pure-`Bool` bracket check for `3 ^ r ∈ qIv` via `log(qIv.lo/S) ≤ r * ln 3 ≤ log(qIv.hi/S)`. -/
def checkPow3Bracket (r : ℚ) (qIv : Iv) : Bool :=
  if decide (0 < qIv.lo) && decide (qIv.lo ≤ qIv.hi) then
    match logPt qIv.lo 14, logPt qIv.hi 14 with
    | some lLo, some lHi =>
      let rLn3 := Iv.mul (Iv.ofRat r) ln3Iv
      decide (lLo.hi ≤ rLn3.lo) && decide (rLn3.hi ≤ lHi.lo)
    | _, _ => false
  else false

/-- Pure-`Bool` check for Region 1 `(0, x_ana]`: `alphaTail > 1` and `r1Bracket < 0`. -/
def checkR1 (spec : LayoutSpec) (qSIv qNIv : Iv) (x_ana : ℚ) : Bool :=
  if decide (0 < x_ana) && decide (x_ana < 1) then
    let cS := Iv.sub Iv.one qSIv
    let cN := Iv.sub Iv.one qNIv
    let alphaIv := Iv.mul (Iv.mul (Iv.ofRat spec.rho_tN) (Iv.ofInt ((spec.M_N - 1 : Nat) : Int))) cN
    let xaIv := Iv.ofRat x_ana
    let omx := Iv.sub Iv.one xaIv
    let uSum := spec.unis.foldl
      (fun acc kc => Iv.add acc (Iv.mul (Iv.ofInt (kc.2 : Int)) (Iv.powNat omx (kc.1 - 1)))) Iv.zero
    let rsTerm := if spec.use_rs then Iv.mul (Iv.ofInt 6) omx else Iv.zero
    let betaIv := Iv.mul cS (Iv.add (Iv.add (Iv.ofRat spec.rho1) rsTerm) uSum)
    let hmIv := harmIv (spec.M_N - 2)
    match ivLog xaIv with
    | none => false
    | some lxa =>
      let r1Iv := Iv.add
        (Iv.sub (Iv.add (Iv.neg (Iv.mul (Iv.sub alphaIv Iv.one) (Iv.neg lxa))) Iv.one) betaIv)
        (Iv.mul alphaIv hmIv)
      decide (dyadicScale < alphaIv.lo) && decide (r1Iv.hi < 0)
  else false

/-- Pure-`Bool` check for Region 3 `[x_hi, 1]`: `1/2 ≤ x_hi < 1` and `psiRegion3(x_hi) ≤ -1/S`. -/
def checkR3 (spec : LayoutSpec) (qSIv : Iv) (x_hi : ℚ) : Bool :=
  if decide ((x_hi.den : Int) ≤ 2 * x_hi.num) && decide (x_hi < 1) then
    let xh := Iv.ofRat x_hi
    let omx := Iv.sub Iv.one xh
    let cS := Iv.sub Iv.one qSIv
    let arg := Iv.sub Iv.one (Iv.mul cS xh)
    match ivLog xh, ivLog omx, ivLog arg with
    | some lxh, some lomx, some larg =>
      let he := Iv.sub (Iv.neg (Iv.mul xh lxh)) (Iv.mul omx lomx)
      let r3 := Iv.add he (Iv.mul (Iv.ofRat spec.rho1) larg)
      decide (r3.hi < 0)
    | _, _, _ => false
  else false

/-- Pure-`Bool` centered-MVT check on one Region 2 box `[xL, xR]`. -/
def checkBox (siv : SpecIv) (box : BoxCert) : Bool :=
  if decide (0 < box.xL) && decide (box.xL < box.xR) && decide (box.xR < 1) &&
     decide (box.V_unis.length = siv.unis.length) then
    let X := Iv.ofRatBounds box.xL box.xR
    let XM := Iv.ofFrac (box.xL.num * (box.xR.den : Int) + box.xR.num * (box.xL.den : Int))
      (2 * box.xL.den * box.xR.den)
    let HW := Iv.ofFrac (box.xR.num * (box.xL.den : Int) - box.xL.num * (box.xR.den : Int))
      (2 * box.xL.den * box.xR.den)
    if decide (0 < X.lo) && decide (X.hi < dyadicScale) &&
       decide (0 < XM.lo) && decide (XM.hi < dyadicScale) && decide (0 ≤ HW.hi) then
      match mkBoxIv siv box with
      | none => false
      | some biv =>
        match evalPsiVal siv biv XM, evalPsiDual siv biv X with
        | some vMid, some dBox =>
          let ub := vMid.hi + divCeil (HW.hi * Iv.maxAbs dBox.d) dyadicScale
          decide (ub < 0)
        | _, _ => false
    else false
  else false

/-- Pure-`Bool` gapless tiling check across a list of boxes from `xStart` to `xEnd`. -/
def checkBoxesAux (siv : SpecIv) (xEnd : ℚ) : ℚ → List BoxCert → Bool
  | prev, [] => decide (prev = xEnd)
  | prev, b :: bs =>
    decide (b.xL = prev) && checkBox siv b && checkBoxesAux siv xEnd b.xR bs

def checkBoxes (siv : SpecIv) (xStart xEnd : ℚ) (boxes : List BoxCert) : Bool :=
  checkBoxesAux siv xEnd xStart boxes

/-! ============================================================================
    PART II: SOUNDNESS PROOFS OVER `ℝ` (BACKED BY `LogBounds` & `VPlusAnalytic`)
============================================================================ -/

private theorem dyadicScale_pos_int : (0 : Int) < dyadicScale := by decide
private theorem dyadicScale_pos : (0 : ℝ) < (dyadicScale : ℝ) := by
  unfold dyadicScale; norm_num

/-- Real membership semantics of a dyadic fixed-point interval `I`. -/
def Iv.mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (dyadicScale : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (dyadicScale : ℝ)

theorem divFloor_le {a b : Int} (hb : 0 < b) :
    ((divFloor a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hb_r]
  have hmul : divFloor a b * b ≤ a := by
    unfold divFloor
    have hmod : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast hmul

theorem le_divCeil {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : Int) : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hb_r]
  have hmul : a ≤ divCeil a b * b := by
    unfold divCeil
    have hmod : 0 ≤ (-a).emod b := Int.emod_nonneg (-a) (ne_of_gt hb)
    have hdiv : b * (-a).ediv b + (-a).emod b = -a := Int.mul_ediv_add_emod (-a) b
    linarith
  exact_mod_cast hmul

theorem divFloor_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ divFloor a b :=
  Int.ediv_nonneg ha hb.le

theorem divCeil_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ divCeil a b := by
  have ha_r : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h1 : (0 : ℝ) ≤ (divCeil a b : ℝ) := le_trans (div_nonneg ha_r (Int.cast_pos.mpr hb).le) (le_divCeil hb)
  exact_mod_cast h1

theorem Iv.mem_zero : Iv.zero.mem 0 := by
  unfold Iv.mem Iv.zero; simp

theorem Iv.mem_one : Iv.one.mem 1 := by
  unfold Iv.mem Iv.one; rw [div_self dyadicScale_pos.ne']; exact ⟨le_rfl, le_rfl⟩

theorem Iv.mem_half : Iv.half.mem (1 / 2) := by
  unfold Iv.mem Iv.half dyadicScale; constructor <;> norm_num

theorem Iv.mem_quarter : Iv.quarter.mem (1 / 4) := by
  unfold Iv.mem Iv.quarter dyadicScale; constructor <;> norm_num

theorem Iv.mem_eighth : Iv.eighth.mem (1 / 8) := by
  unfold Iv.mem Iv.eighth dyadicScale; constructor <;> norm_num

theorem Iv.mem_ofInt (n : Int) : (Iv.ofInt n).mem (n : ℝ) := by
  unfold Iv.mem Iv.ofInt
  have h : ((n * dyadicScale : Int) : ℝ) / (dyadicScale : ℝ) = (n : ℝ) := by
    push_cast; field_simp [dyadicScale_pos.ne']
  rw [h]; exact ⟨le_rfl, le_rfl⟩

theorem Iv.mem_ofNat (n : Nat) : (Iv.ofInt (n : Int)).mem (n : ℝ) := by
  simpa using Iv.mem_ofInt (n : Int)

theorem Iv.mem_ofFrac {num : Int} {den : Nat} (hden : 0 < den) :
    (Iv.ofFrac num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hd : (0 : Int) < (den : Int) := Int.natCast_pos.mpr hden
  unfold Iv.mem Iv.ofFrac
  constructor
  · rw [div_le_iff₀ dyadicScale_pos]
    have h1 := divFloor_le (a := num * dyadicScale) (b := (den : Int)) hd
    push_cast at h1 ⊢
    calc (divFloor (num * dyadicScale) (den : Int) : ℝ)
        ≤ (num : ℝ) * (dyadicScale : ℝ) / (den : ℝ) := h1
      _ = (num : ℝ) / (den : ℝ) * (dyadicScale : ℝ) := by ring
  · rw [le_div_iff₀ dyadicScale_pos]
    have h2 := le_divCeil (a := num * dyadicScale) (b := (den : Int)) hd
    push_cast at h2 ⊢
    calc (num : ℝ) / (den : ℝ) * (dyadicScale : ℝ)
        = (num : ℝ) * (dyadicScale : ℝ) / (den : ℝ) := by ring
      _ ≤ (divCeil (num * dyadicScale) (den : Int) : ℝ) := h2

theorem Iv.mem_ofRat (q : ℚ) : (Iv.ofRat q).mem (q : ℝ) := by
  rw [Rat.cast_def]
  exact Iv.mem_ofFrac q.pos

theorem Iv.mem_ofRatBounds {xL xR : ℚ} {x : ℝ} (hL : (xL : ℝ) ≤ x) (hR : x ≤ (xR : ℝ)) :
    (Iv.ofRatBounds xL xR).mem x := by
  have h1 := (Iv.mem_ofRat xL).1
  have h2 := (Iv.mem_ofRat xR).2
  exact ⟨le_trans h1 hL, le_trans hR h2⟩

theorem Iv.mem_add {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (Iv.add a b).mem (x + y) := by
  unfold Iv.mem Iv.add; push_cast; rw [add_div, add_div]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Iv.mem_sub {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (Iv.sub a b).mem (x - y) := by
  unfold Iv.mem Iv.sub; push_cast; rw [sub_div, sub_div]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

theorem Iv.mem_neg {a : Iv} {x : ℝ} (ha : a.mem x) : (Iv.neg a).mem (-x) := by
  unfold Iv.mem Iv.neg; push_cast; rw [neg_div, neg_div]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

private theorem min_div_of_pos {x y c : ℝ} (hc : 0 < c) :
    min x y / c = min (x / c) (y / c) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

private theorem max_div_of_pos {x y c : ℝ} (hc : 0 < c) :
    max x y / c = max (x / c) (y / c) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

theorem Iv.mem_mul {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) :
    (Iv.mul a b).mem (x * y) := by
  unfold Iv.mem Iv.mul
  set al := (a.lo : ℝ) / (dyadicScale : ℝ)
  set ah := (a.hi : ℝ) / (dyadicScale : ℝ)
  set bl := (b.lo : ℝ) / (dyadicScale : ℝ)
  set bh := (b.hi : ℝ) / (dyadicScale : ℝ)
  have ha1 : al ≤ x := ha.1
  have ha2 : x ≤ ah := ha.2
  have hb1 : bl ≤ y := hb.1
  have hb2 : y ≤ bh := hb.2
  have hS := dyadicScale_pos
  have hcorner_lo : min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ x * y := by
    have h1 : al * bl ≤ x * y ∨ al * bh ≤ x * y ∨ ah * bl ≤ x * y ∨ ah * bh ≤ x * y := by
      rcases le_total 0 y with hy | hy
      · rcases le_total 0 al with hal | hal
        · left; nlinarith
        · rcases le_total 0 ah with hah | hah
          · right; left; nlinarith
          · right; left; nlinarith
      · rcases le_total 0 ah with hah | hah
        · right; right; left; nlinarith
        · right; right; right; nlinarith
    rcases h1 with h | h | h | h
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) h
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) h
    · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) h
    · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) h
  have hcorner_hi : x * y ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
    have h1 : x * y ≤ al * bl ∨ x * y ≤ al * bh ∨ x * y ≤ ah * bl ∨ x * y ≤ ah * bh := by
      rcases le_total 0 y with hy | hy
      · rcases le_total 0 ah with hah | hah
        · right; right; right; nlinarith
        · right; right; left; nlinarith
      · rcases le_total 0 al with hal | hal
        · right; left; nlinarith
        · left; nlinarith
    rcases h1 with h | h | h | h
    · exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans h (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))
  have hS2 : (0 : ℝ) < (dyadicScale : ℝ) * (dyadicScale : ℝ) := mul_pos hS hS
  constructor
  · have hfl := divFloor_le (a := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) dyadicScale_pos_int
    have hdiv := div_le_div_of_nonneg_right hfl hS.le
    refine le_trans hdiv (le_trans ?_ hcorner_lo)
    rw [div_div]
    have hmin_eq : ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) /
        ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
        min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) := by
      simp only [Int.cast_min, Int.cast_mul, min_div_of_pos hS2, al, ah, bl, bh]
      congr 1 <;> congr 1 <;> ring
    exact le_of_eq hmin_eq
  · have hcl := le_divCeil (a := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) dyadicScale_pos_int
    have hdiv := div_le_div_of_nonneg_right hcl hS.le
    refine le_trans hcorner_hi (le_trans ?_ hdiv)
    rw [div_div]
    have hmax_eq : max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) =
        ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) /
        ((dyadicScale : ℝ) * (dyadicScale : ℝ)) := by
      simp only [Int.cast_max, Int.cast_mul, max_div_of_pos hS2, al, ah, bl, bh]
      congr 1 <;> congr 1 <;> ring
    exact le_of_eq hmax_eq

theorem Iv.mem_invPos {a inv : Iv} {x : ℝ} (ha : a.mem x) (hinv : Iv.invPos a = some inv) :
    0 < x ∧ inv.mem x⁻¹ := by
  unfold Iv.invPos at hinv
  split at hinv
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    injection hinv with hinv; subst hinv
    have hS := dyadicScale_pos
    have halo : (0 : ℝ) < (a.lo : ℝ) := Int.cast_pos.mpr hcond.1
    have hahi : (0 : ℝ) < (a.hi : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le hcond.1 hcond.2)
    have hx_pos : 0 < x := lt_of_lt_of_le (div_pos halo hS) ha.1
    refine ⟨hx_pos, ?_, ?_⟩
    · have hfl := divFloor_le (a := dyadicScale * dyadicScale) (b := a.hi) (lt_of_lt_of_le hcond.1 hcond.2)
      have hdiv := div_le_div_of_nonneg_right hfl hS.le
      refine le_trans hdiv ?_
      rw [div_div]
      have heq : ((dyadicScale * dyadicScale : Int) : ℝ) / ((a.hi : ℝ) * (dyadicScale : ℝ)) =
          ((a.hi : ℝ) / (dyadicScale : ℝ))⁻¹ := by
        push_cast; field_simp [hS.ne', hahi.ne']
      rw [heq]
      exact inv_anti₀ hx_pos ha.2
    · have hcl := le_divCeil (a := dyadicScale * dyadicScale) (b := a.lo) hcond.1
      have hdiv := div_le_div_of_nonneg_right hcl hS.le
      refine le_trans ?_ hdiv
      rw [div_div]
      have heq : ((a.lo : ℝ) / (dyadicScale : ℝ))⁻¹ =
          ((dyadicScale * dyadicScale : Int) : ℝ) / ((a.lo : ℝ) * (dyadicScale : ℝ)) := by
        push_cast; field_simp [hS.ne', halo.ne']
      rw [← heq]
      exact inv_anti₀ (div_pos halo hS) ha.1
  · cases hinv

theorem Iv.mem_divPos {a b qIv : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y)
    (hdiv : Iv.divPos a b = some qIv) : 0 < y ∧ qIv.mem (x / y) := by
  unfold Iv.divPos at hdiv
  cases hinv : Iv.invPos b with
  | none => rw [hinv] at hdiv; cases hdiv
  | some inv =>
    rw [hinv] at hdiv; injection hdiv with hq; subst hq
    obtain ⟨hy, hinv_mem⟩ := Iv.mem_invPos hb hinv
    exact ⟨hy, by rw [div_eq_mul_inv]; exact Iv.mem_mul ha hinv_mem⟩

theorem Iv.mem_powBinAux : ∀ (fuel : Nat) (base : Iv) (n : Nat) (x : ℝ),
    n < 2 ^ fuel → base.mem x → (Iv.powBinAux fuel base n).mem (x ^ n)
  | 0, _, n, x, hn, _ => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simpa [Iv.powBinAux] using Iv.mem_one
  | fuel + 1, base, n, x, hn, hb => by
    unfold Iv.powBinAux
    by_cases h0 : n = 0
    · subst h0; simp [Iv.mem_one]
    · by_cases h1 : n = 1
      · subst h1; simpa using hb
      · have hb0 : (n == 0) = false := beq_false_of_ne h0
        have hb1 : (n == 1) = false := beq_false_of_ne h1
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        have hlt : n / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have ih := Iv.mem_powBinAux fuel (Iv.mul base base) (n / 2) (x * x) hlt (Iv.mem_mul hb hb)
        by_cases hev : n % 2 = 0
        · simp only [hev, beq_self_eq_true, ↓reduceIte]
          have hpow : x ^ n = (x * x) ^ (n / 2) := by
            rw [← sq, ← pow_mul]; congr 1; omega
          rwa [hpow]
        · have hbe : (n % 2 == 0) = false := beq_false_of_ne hev
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          have hpow : x ^ n = (x * x) ^ (n / 2) * x := by
            rw [← sq, ← pow_mul, ← pow_succ]; congr 1; omega
          rw [hpow]
          exact Iv.mem_mul ih hb

theorem Iv.mem_powNat {base : Iv} {n : Nat} {x : ℝ} (hn : n < 8192) (hb : base.mem x) :
    (Iv.powNat base n).mem (x ^ n) :=
  Iv.mem_powBinAux 13 base n x (by omega) hb

theorem Iv.abs_le_maxAbs {a : Iv} {x : ℝ} (ha : a.mem x) :
    |x| ≤ (Iv.maxAbs a : ℝ) / (dyadicScale : ℝ) := by
  unfold Iv.maxAbs
  rw [abs_le]
  have hS := dyadicScale_pos
  constructor
  · have h1 : (-a.lo : Int) ≤ max (-a.lo) a.hi := le_max_left _ _
    have h1r : (-(a.lo : ℝ)) ≤ ((max (-a.lo) a.hi : Int) : ℝ) := by exact_mod_cast h1
    have h2 : (-(a.lo : ℝ)) / (dyadicScale : ℝ) ≤ ((max (-a.lo) a.hi : Int) : ℝ) / (dyadicScale : ℝ) :=
      div_le_div_of_nonneg_right h1r hS.le
    rw [neg_div] at h2; linarith [ha.1]
  · have h1 : a.hi ≤ max (-a.lo) a.hi := le_max_right _ _
    have h1r : (a.hi : ℝ) ≤ ((max (-a.lo) a.hi : Int) : ℝ) := by exact_mod_cast h1
    have h2 : (a.hi : ℝ) / (dyadicScale : ℝ) ≤ ((max (-a.lo) a.hi : Int) : ℝ) / (dyadicScale : ℝ) :=
      div_le_div_of_nonneg_right h1r hS.le
    exact le_trans ha.2 h2

theorem Iv.maxAbs_nonneg {a : Iv} {x : ℝ} (ha : a.mem x) : 0 ≤ Iv.maxAbs a := by
  have h1 : (0 : ℝ) ≤ (Iv.maxAbs a : ℝ) / (dyadicScale : ℝ) :=
    le_trans (abs_nonneg x) (Iv.abs_le_maxAbs ha)
  have h2 : (0 : ℝ) ≤ (Iv.maxAbs a : ℝ) := (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith [dyadicScale_pos])
  exact_mod_cast h2

theorem Iv.mem_maxSelfInv {a res : Iv} {x : ℝ} (ha : a.mem x)
    (hres : Iv.maxSelfInv a = some res) : 0 < x ∧ res.mem (max x x⁻¹) := by
  unfold Iv.maxSelfInv at hres
  by_cases h1 : dyadicScale ≤ a.lo
  · simp only [decide_eq_true h1, ↓reduceIte] at hres
    injection hres with hres; subst hres
    have hx1 : 1 ≤ x := by
      have : (1 : ℝ) ≤ (a.lo : ℝ) / (dyadicScale : ℝ) := by
        rw [le_div_iff₀ dyadicScale_pos, one_mul]; exact_mod_cast h1
      exact le_trans this ha.1
    have hinv_le : x⁻¹ ≤ x := le_trans (inv_le_one_of_one_le₀ hx1) hx1
    rw [max_eq_left hinv_le]
    exact ⟨lt_of_lt_of_le one_pos hx1, ha⟩
  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases h2 : a.hi ≤ dyadicScale
    · simp only [decide_eq_true h2, ↓reduceIte] at hres
      obtain ⟨hx0, hinv⟩ := Iv.mem_invPos ha hres
      have hx1 : x ≤ 1 := by
        have : (a.hi : ℝ) / (dyadicScale : ℝ) ≤ 1 := by
          rw [div_le_iff₀ dyadicScale_pos, one_mul]; exact_mod_cast h2
        exact le_trans ha.2 this
      have hle_inv : x ≤ x⁻¹ := le_trans hx1 ((one_le_inv₀ hx0).mpr hx1)
      rw [max_eq_right hle_inv]
      exact ⟨hx0, hinv⟩
    · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at hres
      cases hinv : Iv.invPos a with
      | none => rw [hinv] at hres; cases hres
      | some inv =>
        rw [hinv] at hres; injection hres with hres; subst hres
        obtain ⟨hx0, hinv_m⟩ := Iv.mem_invPos ha hinv
        refine ⟨hx0, ?_, ?_⟩
        · simp only [div_self dyadicScale_pos.ne']
          rcases le_total 1 x with hx1 | hx1
          · exact le_trans hx1 (le_max_left _ _)
          · exact le_trans ((one_le_inv₀ hx0).mpr hx1) (le_max_right _ _)
        · have hS := dyadicScale_pos
          apply max_le
          · exact le_trans ha.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le)
          · exact le_trans hinv_m.2 (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) hS.le)

/-! ### Soundness of `artanhLo`, `artanhHi`, `ln2Iv`, `ln3Iv`, `logPt`, `ivLog` -/

private theorem artanhLoAux_le {t2 : Int} {t : ℝ} (ht0 : 0 ≤ t)
    (ht2_nn : 0 ≤ t2) (ht2 : (t2 : ℝ) / (dyadicScale : ℝ) ≤ t ^ 2) :
    ∀ (rem j : Nat) (pw acc : Int),
      0 ≤ pw → (pw : ℝ) / (dyadicScale : ℝ) ≤ t ^ (2 * j + 1) →
      (artanhLoAux t2 rem j pw acc : ℝ) / (dyadicScale : ℝ) ≤
        (acc : ℝ) / (dyadicScale : ℝ) +
          2 * ∑ k ∈ Finset.Ico j (j + rem), t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  | 0, j, _, acc, _, _ => by simp [artanhLoAux]
  | rem + 1, j, pw, acc, hpw0, hpw => by
    unfold artanhLoAux
    have hS := dyadicScale_pos
    have hden_pos : (0 : Int) < ((2 * j + 1 : Nat) : Int) := by positivity
    have hden_r : (0 : ℝ) < (2 * (j : ℝ) + 1) := by positivity
    have hterm : ((divFloor (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) / (dyadicScale : ℝ) ≤
        2 * (t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      have hfl := divFloor_le (a := 2 * pw) hden_pos
      have h1 : ((divFloor (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) / (dyadicScale : ℝ) ≤
          (2 * (pw : ℝ) / (2 * (j : ℝ) + 1)) / (dyadicScale : ℝ) := by
        have hfl' : ((divFloor (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) ≤
            2 * (pw : ℝ) / (2 * (j : ℝ) + 1) := by push_cast at hfl; exact hfl
        exact div_le_div_of_nonneg_right hfl' hS.le
      refine le_trans h1 ?_
      rw [show (2 * (pw : ℝ) / (2 * (j : ℝ) + 1)) / (dyadicScale : ℝ) =
          2 * (((pw : ℝ) / (dyadicScale : ℝ)) / (2 * (j : ℝ) + 1)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpw hden_r.le) (by norm_num)
    have hpw'_nn : 0 ≤ divFloor (pw * t2) dyadicScale :=
      divFloor_nonneg (mul_nonneg hpw0 ht2_nn) dyadicScale_pos_int
    have hpw' : (divFloor (pw * t2) dyadicScale : ℝ) / (dyadicScale : ℝ) ≤ t ^ (2 * (j + 1) + 1) := by
      have hfl := divFloor_le (a := pw * t2) dyadicScale_pos_int
      have h1 := div_le_div_of_nonneg_right hfl hS.le
      refine le_trans h1 ?_
      rw [div_div]
      push_cast
      rw [show (pw : ℝ) * (t2 : ℝ) / ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
          ((pw : ℝ) / (dyadicScale : ℝ)) * ((t2 : ℝ) / (dyadicScale : ℝ)) by ring]
      have hpow : t ^ (2 * (j + 1) + 1) = t ^ (2 * j + 1) * t ^ 2 := by rw [← pow_add]; congr 1
      rw [hpow]
      have ht2_r : (0 : ℝ) ≤ (t2 : ℝ) := by exact_mod_cast ht2_nn
      exact mul_le_mul hpw ht2 (div_nonneg ht2_r hS.le) (pow_nonneg ht0 _)
    have ih := artanhLoAux_le ht0 ht2_nn ht2 rem (j + 1) (divFloor (pw * t2) dyadicScale)
      (acc + divFloor (2 * pw) ((2 * j + 1 : Nat) : Int)) hpw'_nn hpw'
    refine le_trans ih ?_
    have hsplit : ∑ k ∈ Finset.Ico j (j + (rem + 1)), t ^ (2 * k + 1) / (2 * (k : ℝ) + 1) =
        t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
          ∑ k ∈ Finset.Ico (j + 1) (j + 1 + rem), t ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
      rw [show j + 1 + rem = j + (rem + 1) by omega]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + (rem + 1))]
    rw [hsplit, mul_add]
    have hacc_div : ((acc + divFloor (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) / (dyadicScale : ℝ) =
        (acc : ℝ) / (dyadicScale : ℝ) +
          ((divFloor (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) / (dyadicScale : ℝ) := by
      rw [Int.cast_add, add_div]
    rw [hacc_div]
    linarith

theorem artanhLo_le {tLo : Int} {t : ℝ} (N : Nat) (htLo0 : 0 ≤ tLo)
    (htLo : (tLo : ℝ) / (dyadicScale : ℝ) ≤ t) :
    (artanhLo tLo N : ℝ) / (dyadicScale : ℝ) ≤ artanhSum N t := by
  unfold artanhLo artanhSum
  have hS := dyadicScale_pos
  have htLo0_r : (0 : ℝ) ≤ (tLo : ℝ) := by exact_mod_cast htLo0
  have ht0 : 0 ≤ t := le_trans (div_nonneg htLo0_r hS.le) htLo
  have ht2_nn : 0 ≤ divFloor (tLo * tLo) dyadicScale :=
    divFloor_nonneg (mul_nonneg htLo0 htLo0) dyadicScale_pos_int
  have ht2 : (divFloor (tLo * tLo) dyadicScale : ℝ) / (dyadicScale : ℝ) ≤ t ^ 2 := by
    have hfl := divFloor_le (a := tLo * tLo) dyadicScale_pos_int
    refine le_trans (div_le_div_of_nonneg_right hfl hS.le) ?_
    rw [div_div]; push_cast
    rw [show (tLo : ℝ) * (tLo : ℝ) / ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
        ((tLo : ℝ) / (dyadicScale : ℝ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (div_nonneg htLo0_r hS.le) htLo 2
  have h := artanhLoAux_le ht0 ht2_nn ht2 N 0 tLo 0 htLo0 (by simpa using htLo)
  simpa [Nat.Ico_zero_eq_range] using h

private theorem artanhHiAux_ge {t2 : Int} {t : ℝ} (ht0 : 0 ≤ t)
    (ht2 : t ^ 2 ≤ (t2 : ℝ) / (dyadicScale : ℝ)) :
    ∀ (rem j : Nat) (pw acc : Int),
      t ^ (2 * j + 1) ≤ (pw : ℝ) / (dyadicScale : ℝ) →
      t ^ (2 * (j + rem) + 1) ≤ ((artanhHiAux t2 rem j pw acc).1 : ℝ) / (dyadicScale : ℝ) ∧
      (acc : ℝ) / (dyadicScale : ℝ) +
        2 * ∑ k ∈ Finset.Ico j (j + rem), t ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ≤
          ((artanhHiAux t2 rem j pw acc).2 : ℝ) / (dyadicScale : ℝ)
  | 0, j, pw, acc, hpw => by simp [artanhHiAux, hpw]
  | rem + 1, j, pw, acc, hpw => by
    unfold artanhHiAux
    have hS := dyadicScale_pos
    have hden_pos : (0 : Int) < ((2 * j + 1 : Nat) : Int) := by positivity
    have hden_r : (0 : ℝ) < (2 * (j : ℝ) + 1) := by positivity
    have hterm : 2 * (t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
        ((divCeil (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) / (dyadicScale : ℝ) := by
      have hcl := le_divCeil (a := 2 * pw) hden_pos
      have hcl' : 2 * (pw : ℝ) / (2 * (j : ℝ) + 1) ≤
          ((divCeil (2 * pw) ((2 * j + 1 : Nat) : Int) : Int) : ℝ) := by push_cast at hcl; exact hcl
      refine le_trans ?_ (div_le_div_of_nonneg_right hcl' hS.le)
      rw [show (2 * (pw : ℝ) / (2 * (j : ℝ) + 1)) / (dyadicScale : ℝ) =
          2 * (((pw : ℝ) / (dyadicScale : ℝ)) / (2 * (j : ℝ) + 1)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpw hden_r.le) (by norm_num)
    have hpw' : t ^ (2 * (j + 1) + 1) ≤ (divCeil (pw * t2) dyadicScale : ℝ) / (dyadicScale : ℝ) := by
      have hcl := le_divCeil (a := pw * t2) dyadicScale_pos_int
      refine le_trans ?_ (div_le_div_of_nonneg_right hcl hS.le)
      rw [div_div]; push_cast
      rw [show (pw : ℝ) * (t2 : ℝ) / ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
          ((pw : ℝ) / (dyadicScale : ℝ)) * ((t2 : ℝ) / (dyadicScale : ℝ)) by ring]
      have hpow : t ^ (2 * (j + 1) + 1) = t ^ (2 * j + 1) * t ^ 2 := by rw [← pow_add]; congr 1
      rw [hpow]
      exact mul_le_mul hpw ht2 (sq_nonneg t) (le_trans (pow_nonneg ht0 _) hpw)
    have ih := artanhHiAux_ge ht0 ht2 rem (j + 1) (divCeil (pw * t2) dyadicScale)
      (acc + divCeil (2 * pw) ((2 * j + 1 : Nat) : Int)) hpw'
    constructor
    · convert ih.1 using 2; omega
    · have hsplit : ∑ k ∈ Finset.Ico j (j + (rem + 1)), t ^ (2 * k + 1) / (2 * (k : ℝ) + 1) =
          t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
            ∑ k ∈ Finset.Ico (j + 1) (j + 1 + rem), t ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
        rw [show j + 1 + rem = j + (rem + 1) by omega]
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + (rem + 1))]
      rw [hsplit, mul_add]
      have h2 := ih.2
      rw [Int.cast_add, add_div] at h2
      linarith

theorem le_artanhHi {tHi uHi : Int} {t : ℝ} (N : Nat) (ht0 : 0 ≤ t)
    (htHi : t ≤ (tHi : ℝ) / (dyadicScale : ℝ)) (hres : artanhHi tHi N = some uHi) :
    t < 1 ∧ artanhSum N t + 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) ≤
      (uHi : ℝ) / (dyadicScale : ℝ) := by
  unfold artanhHi at hres
  dsimp only at hres
  set t2 := divCeil (tHi * tHi) dyadicScale
  split at hres
  · rename_i ht2_lt
    simp only [decide_eq_true_eq] at ht2_lt
    injection hres with huHi; subst huHi
    have hS := dyadicScale_pos
    have ht2_ge : t ^ 2 ≤ (t2 : ℝ) / (dyadicScale : ℝ) := by
      have hcl := le_divCeil (a := tHi * tHi) dyadicScale_pos_int
      refine le_trans ?_ (div_le_div_of_nonneg_right hcl hS.le)
      rw [div_div]; push_cast
      rw [show (tHi : ℝ) * (tHi : ℝ) / ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
          ((tHi : ℝ) / (dyadicScale : ℝ)) ^ 2 by ring]
      exact pow_le_pow_left₀ ht0 htHi 2
    have ht2_lt1 : (t2 : ℝ) / (dyadicScale : ℝ) < 1 := by
      rw [div_lt_one hS]; exact_mod_cast ht2_lt
    have ht_lt1 : t < 1 := by nlinarith [ht2_ge, ht2_lt1]
    have haux := artanhHiAux_ge ht0 ht2_ge N 0 tHi 0 (by simpa using htHi)
    have hpw := haux.1
    have hacc := haux.2
    simp only [zero_add, Int.cast_zero, zero_div, Nat.Ico_zero_eq_range] at hpw hacc
    set pw := (artanhHiAux t2 N 0 tHi 0).1
    set acc := (artanhHiAux t2 N 0 tHi 0).2
    have hden_int : (0 : Int) < ((2 * N + 1 : Nat) : Int) * (dyadicScale - t2) :=
      mul_pos (by positivity) (by omega)
    have hrem_ge : 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) ≤
        ((divCeil (2 * pw * dyadicScale) (((2 * N + 1 : Nat) : Int) * (dyadicScale - t2)) : Int) : ℝ) /
          (dyadicScale : ℝ) := by
      have hcl := le_divCeil (a := 2 * pw * dyadicScale) hden_int
      refine le_trans ?_ (div_le_div_of_nonneg_right hcl hS.le)
      have h1mt2_pos : 0 < 1 - (t2 : ℝ) / (dyadicScale : ℝ) := by linarith
      have h1mt2_le : 1 - (t2 : ℝ) / (dyadicScale : ℝ) ≤ 1 - t ^ 2 := by linarith
      have hNpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      have hpw_nn : 0 ≤ (pw : ℝ) / (dyadicScale : ℝ) := le_trans (pow_nonneg ht0 _) hpw
      have hnum : 2 * t ^ (2 * N + 1) ≤ 2 * ((pw : ℝ) / (dyadicScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hpw (by norm_num)
      have hden_le : (2 * (N : ℝ) + 1) * (1 - (t2 : ℝ) / (dyadicScale : ℝ)) ≤
          (2 * (N : ℝ) + 1) * (1 - t ^ 2) := mul_le_mul_of_nonneg_left h1mt2_le hNpos.le
      have hden_pos' : 0 < (2 * (N : ℝ) + 1) * (1 - (t2 : ℝ) / (dyadicScale : ℝ)) :=
        mul_pos hNpos h1mt2_pos
      have hstep1 : 2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) ≤
          2 * ((pw : ℝ) / (dyadicScale : ℝ)) / ((2 * (N : ℝ) + 1) * (1 - (t2 : ℝ) / (dyadicScale : ℝ))) :=
        le_trans (div_le_div_of_nonneg_right hnum (mul_pos hNpos (by linarith)).le)
          (div_le_div_of_nonneg_left (by positivity) hden_pos' hden_le)
      refine le_trans hstep1 (le_of_eq ?_)
      have hSmt2 : (dyadicScale : ℝ) - (t2 : ℝ) ≠ 0 := by
        have : (t2 : ℝ) < (dyadicScale : ℝ) := by exact_mod_cast ht2_lt
        linarith
      push_cast; field_simp [hS.ne', hNpos.ne', hSmt2]
    refine ⟨ht_lt1, ?_⟩
    unfold artanhSum
    rw [Int.cast_add, add_div]
    linarith
  · cases hres

/-- Pure-kernel proof that `ln2Iv` brackets `Real.log 2` (via `u = 2`, `t = 1/3`, `N = 22`). -/
theorem ln2Iv_mem : ln2Iv.mem (Real.log 2) := by
  have hb := log_bounds_of_ge_one 22 (u := (2 : ℝ)) (by norm_num)
  dsimp only at hb
  have ht_eq : ((2 : ℝ) - 1) / ((2 : ℝ) + 1) = 1 / 3 := by norm_num
  rw [ht_eq] at hb
  have htLo_le : ((divFloor dyadicScale 3 : Int) : ℝ) / (dyadicScale : ℝ) ≤ 1 / 3 := by
    have hfl := divFloor_le (a := dyadicScale) (b := 3) (by decide)
    have h1 := div_le_div_of_nonneg_right hfl dyadicScale_pos.le
    refine le_trans h1 (le_of_eq ?_)
    push_cast; field_simp [dyadicScale_pos.ne']
  have htHi_ge : (1 : ℝ) / 3 ≤ ((divCeil dyadicScale 3 : Int) : ℝ) / (dyadicScale : ℝ) := by
    have hcl := le_divCeil (a := dyadicScale) (b := 3) (by decide)
    have h1 := div_le_div_of_nonneg_right hcl dyadicScale_pos.le
    refine le_trans (le_of_eq ?_) h1
    push_cast; field_simp [dyadicScale_pos.ne']
  have hlo_eq : artanhLo (divFloor dyadicScale 3) 22 = ln2Iv.lo := by decide
  have hhi_eq : artanhHi (divCeil dyadicScale 3) 22 = some ln2Iv.hi := by decide
  have hlo := artanhLo_le 22 (by decide) htLo_le
  have hhi := (le_artanhHi 22 (by norm_num) htHi_ge hhi_eq).2
  rw [hlo_eq] at hlo
  exact ⟨le_trans hlo hb.1, le_trans hb.2 hhi⟩

/-- Pure-kernel proof that `ln3Iv` brackets `Real.log 3 = Real.log 2 + Real.log (3/2)` (`N = 16`). -/
theorem ln3Iv_mem : ln3Iv.mem (Real.log 3) := by
  have hb := log_bounds_of_ge_one 16 (u := (3 / 2 : ℝ)) (by norm_num)
  dsimp only at hb
  have ht_eq : ((3 / 2 : ℝ) - 1) / ((3 / 2 : ℝ) + 1) = 1 / 5 := by norm_num
  rw [ht_eq] at hb
  have htLo_le : ((divFloor dyadicScale 5 : Int) : ℝ) / (dyadicScale : ℝ) ≤ 1 / 5 := by
    have hfl := divFloor_le (a := dyadicScale) (b := 5) (by decide)
    have h1 := div_le_div_of_nonneg_right hfl dyadicScale_pos.le
    refine le_trans h1 (le_of_eq ?_)
    push_cast; field_simp [dyadicScale_pos.ne']
  have htHi_ge : (1 : ℝ) / 5 ≤ ((divCeil dyadicScale 5 : Int) : ℝ) / (dyadicScale : ℝ) := by
    have hcl := le_divCeil (a := dyadicScale) (b := 5) (by decide)
    have h1 := div_le_div_of_nonneg_right hcl dyadicScale_pos.le
    refine le_trans (le_of_eq ?_) h1
    push_cast; field_simp [dyadicScale_pos.ne']
  let l32 : Iv := ⟨artanhLo (divFloor dyadicScale 5) 16, 7479511080090283991⟩
  have hhi_eq : artanhHi (divCeil dyadicScale 5) 16 = some l32.hi := by decide
  have hadd_eq : Iv.add ln2Iv l32 = ln3Iv := by decide
  have hl32_mem : l32.mem (Real.log (3 / 2)) :=
    ⟨le_trans (artanhLo_le 16 (by decide) htLo_le) hb.1,
     le_trans hb.2 (le_artanhHi 16 (by norm_num) htHi_ge hhi_eq).2⟩
  have hlog3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hlog3, ← hadd_eq]
  exact Iv.mem_add ln2Iv_mem hl32_mem

/-- Soundness of `logPt` for ANY `n > 0` and ANY `N` (needs ZERO correctness lemma on `natLog2Fast`!). -/
theorem logPt_mem {n : Int} {N : Nat} {res : Iv} (h : logPt n N = some res) :
    0 < n ∧ res.mem (Real.log ((n : ℝ) / (dyadicScale : ℝ))) := by
  unfold logPt at h
  split at h
  · rename_i hn_pos
    simp only [decide_eq_true_eq] at hn_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    have hS := dyadicScale_pos
    set b := natLog2Fast n.toNat
    set kNat := if decide (3 * n ≥ pow2Int (b + 2)) then b + 1 else b
    set d := pow2Int kNat
    set k : Int := (kNat : Int) - 64
    have hd_pos_int : (0 : Int) < d := by
      dsimp only [d, pow2Int]; exact Int.natCast_pos.mpr (Nat.two_pow_pos kNat)
    have hd_r : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd_pos_int
    have hS_pow : (dyadicScale : ℝ) = (2 : ℝ) ^ (64 : Int) := by unfold dyadicScale; norm_num
    have hd_pow : (d : ℝ) = (2 : ℝ) ^ (kNat : Int) := by
      dsimp only [d, pow2Int]; norm_cast
    have hlog_split : Real.log ((n : ℝ) / (dyadicScale : ℝ)) =
        Real.log ((n : ℝ) / (d : ℝ)) + (k : ℝ) * Real.log 2 := by
      have hdecomp : (n : ℝ) / (dyadicScale : ℝ) = ((n : ℝ) / (d : ℝ)) * (2 : ℝ) ^ k := by
        rw [hS_pow, hd_pow]
        have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (kNat : Int) / (2 : ℝ) ^ (64 : Int) := by
          dsimp only [k]; rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [h2k]
        have hd_ne : (2 : ℝ) ^ (kNat : Int) ≠ 0 := by positivity
        field_simp [hd_ne]
      rw [hdecomp, Real.log_mul (div_pos hn_r hd_r).ne' (zpow_pos (by norm_num) k).ne', Real.log_zpow]
    set sh : Iv := if decide (0 ≤ k) then ⟨k * ln2Iv.lo, k * ln2Iv.hi⟩ else ⟨k * ln2Iv.hi, k * ln2Iv.lo⟩
    have hsh_mem : sh.mem ((k : ℝ) * Real.log 2) := by
      dsimp only [sh]
      by_cases hk0 : 0 ≤ k
      · simp only [decide_eq_true hk0, ↓reduceIte, Iv.mem]
        have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        push_cast; rw [mul_div_assoc, mul_div_assoc]
        exact ⟨mul_le_mul_of_nonneg_left ln2Iv_mem.1 hk_r, mul_le_mul_of_nonneg_left ln2Iv_mem.2 hk_r⟩
      · simp only [decide_eq_false hk0, Bool.false_eq_true, ↓reduceIte, Iv.mem]
        have hk_r : (k : ℝ) ≤ 0 := by
          have : k < 0 := lt_of_not_ge hk0
          exact_mod_cast this.le
        push_cast; rw [mul_div_assoc, mul_div_assoc]
        exact ⟨mul_le_mul_of_nonpos_left ln2Iv_mem.2 hk_r, mul_le_mul_of_nonpos_left ln2Iv_mem.1 hk_r⟩
    refine ⟨hn_pos, ?_⟩
    rw [hlog_split]
    have h' : (if decide (d ≤ n) then
        let p := n - d; let q := n + d
        let tLo := divFloor (p * dyadicScale) q; let tHi := divCeil (p * dyadicScale) q
        if decide (0 ≤ tLo) && decide (tHi < dyadicScale) then
          match artanhHi tHi N with
          | some uHi => some ⟨artanhLo tLo N + sh.lo, uHi + sh.hi⟩
          | none => none
        else none
      else
        let p := d - n; let q := d + n
        let tLo := divFloor (p * dyadicScale) q; let tHi := divCeil (p * dyadicScale) q
        if decide (0 ≤ tLo) && decide (tHi < dyadicScale) then
          match artanhHi tHi N with
          | some aHi => some ⟨-aHi + sh.lo, -artanhLo tLo N + sh.hi⟩
          | none => none
        else none) = some res := h
    by_cases hdn : d ≤ n
    · simp only [decide_eq_true hdn, ↓reduceIte] at h'
      by_cases htcond : 0 ≤ divFloor ((n - d) * dyadicScale) (n + d) ∧
          divCeil ((n - d) * dyadicScale) (n + d) < dyadicScale
      · have htb : (decide (0 ≤ divFloor ((n - d) * dyadicScale) (n + d)) &&
            decide (divCeil ((n - d) * dyadicScale) (n + d) < dyadicScale)) = true := by
          simp [htcond]
        simp only [htb, ↓reduceIte] at h'
        cases hhi : artanhHi (divCeil ((n - d) * dyadicScale) (n + d)) N with
        | none => rw [hhi] at h'; cases h'
        | some uHi =>
          rw [hhi] at h'; injection h' with hres; subst hres
          have hu_ge1 : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_r).mpr (Int.cast_le.mpr hdn)
          have hb_log := log_bounds_of_ge_one N hu_ge1
          dsimp only at hb_log
          have hq_pos : (0 : Int) < n + d := by linarith
          have hq_r : (0 : ℝ) < (n : ℝ) + (d : ℝ) := by exact_mod_cast hq_pos
          have ht_eq : ((n : ℝ) / (d : ℝ) - 1) / ((n : ℝ) / (d : ℝ) + 1) =
              ((n - d : Int) : ℝ) / ((n + d : Int) : ℝ) := by
            push_cast; field_simp [hd_r.ne', hq_r.ne']
          rw [ht_eq] at hb_log
          set t := ((n - d : Int) : ℝ) / ((n + d : Int) : ℝ)
          have ht0 : 0 ≤ t := div_nonneg (by push_cast; linarith [Int.cast_le (R := ℝ).mpr hdn]) (by push_cast; linarith)
          have htLo_le : (divFloor ((n - d) * dyadicScale) (n + d) : ℝ) / (dyadicScale : ℝ) ≤ t := by
            have hfl := divFloor_le (a := (n - d) * dyadicScale) hq_pos
            refine le_trans (div_le_div_of_nonneg_right hfl hS.le) (le_of_eq ?_)
            dsimp only [t]; push_cast; field_simp [hS.ne', hq_r.ne']
          have htHi_ge : t ≤ (divCeil ((n - d) * dyadicScale) (n + d) : ℝ) / (dyadicScale : ℝ) := by
            have hcl := le_divCeil (a := (n - d) * dyadicScale) hq_pos
            refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hcl hS.le)
            dsimp only [t]; push_cast; field_simp [hS.ne', hq_r.ne']
          have hu_mem : (Iv.mk (artanhLo (divFloor ((n - d) * dyadicScale) (n + d)) N) uHi).mem
              (Real.log ((n : ℝ) / (d : ℝ))) :=
            ⟨le_trans (artanhLo_le N htcond.1 htLo_le) hb_log.1,
             le_trans hb_log.2 (le_artanhHi N ht0 htHi_ge hhi).2⟩
          exact Iv.mem_add hu_mem hsh_mem
      · have htb : (decide (0 ≤ divFloor ((n - d) * dyadicScale) (n + d)) &&
            decide (divCeil ((n - d) * dyadicScale) (n + d) < dyadicScale)) = false := by
          by_contra hne; rw [Bool.not_eq_false] at hne
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hne; exact htcond hne
        simp only [htb, Bool.false_eq_true, ↓reduceIte] at h'; cases h'
    · simp only [decide_eq_false hdn, Bool.false_eq_true, ↓reduceIte] at h'
      have hdn_not : n < d := lt_of_not_ge hdn
      by_cases htcond : 0 ≤ divFloor ((d - n) * dyadicScale) (d + n) ∧
          divCeil ((d - n) * dyadicScale) (d + n) < dyadicScale
      · have htb : (decide (0 ≤ divFloor ((d - n) * dyadicScale) (d + n)) &&
            decide (divCeil ((d - n) * dyadicScale) (d + n) < dyadicScale)) = true := by
          simp [htcond]
        simp only [htb, ↓reduceIte] at h'
        cases hhi : artanhHi (divCeil ((d - n) * dyadicScale) (d + n)) N with
        | none => rw [hhi] at h'; cases h'
        | some aHi =>
          rw [hhi] at h'; injection h' with hres; subst hres
          have hu_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_r hd_r
          have hu_le1 : (n : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_r).mpr (Int.cast_le.mpr hdn_not.le)
          have hb_log := log_bounds_of_le_one N hu_pos hu_le1
          dsimp only at hb_log
          have hq_pos : (0 : Int) < d + n := by linarith
          have hq_r : (0 : ℝ) < (d : ℝ) + (n : ℝ) := by exact_mod_cast hq_pos
          have ht_eq : (1 - (n : ℝ) / (d : ℝ)) / (1 + (n : ℝ) / (d : ℝ)) =
              ((d - n : Int) : ℝ) / ((d + n : Int) : ℝ) := by
            push_cast; field_simp [hd_r.ne', hq_r.ne']
          rw [ht_eq] at hb_log
          set t := ((d - n : Int) : ℝ) / ((d + n : Int) : ℝ)
          have ht0 : 0 ≤ t := div_nonneg (by push_cast; linarith [Int.cast_le (R := ℝ).mpr hdn_not.le]) (by push_cast; linarith)
          have htLo_le : (divFloor ((d - n) * dyadicScale) (d + n) : ℝ) / (dyadicScale : ℝ) ≤ t := by
            have hfl := divFloor_le (a := (d - n) * dyadicScale) hq_pos
            refine le_trans (div_le_div_of_nonneg_right hfl hS.le) (le_of_eq ?_)
            dsimp only [t]; push_cast; field_simp [hS.ne', hq_r.ne']
          have htHi_ge : t ≤ (divCeil ((d - n) * dyadicScale) (d + n) : ℝ) / (dyadicScale : ℝ) := by
            have hcl := le_divCeil (a := (d - n) * dyadicScale) hq_pos
            refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hcl hS.le)
            dsimp only [t]; push_cast; field_simp [hS.ne', hq_r.ne']
          have haLo := artanhLo_le N htcond.1 htLo_le
          have haHi := (le_artanhHi N ht0 htHi_ge hhi).2
          have hu_mem : (Iv.mk (-aHi) (-artanhLo (divFloor ((d - n) * dyadicScale) (d + n)) N)).mem
              (Real.log ((n : ℝ) / (d : ℝ))) := by
            unfold Iv.mem; push_cast; rw [neg_div, neg_div]
            exact ⟨le_trans (neg_le_neg haHi) hb_log.1, le_trans hb_log.2 (neg_le_neg haLo)⟩
          exact Iv.mem_add hu_mem hsh_mem
      · have htb : (decide (0 ≤ divFloor ((d - n) * dyadicScale) (d + n)) &&
            decide (divCeil ((d - n) * dyadicScale) (d + n) < dyadicScale)) = false := by
          by_contra hne; rw [Bool.not_eq_false] at hne
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hne; exact htcond hne
        simp only [htb, Bool.false_eq_true, ↓reduceIte] at h'; cases h'
  · cases h

theorem ivLog_mem {a res : Iv} {N : Nat} {x : ℝ} (ha : a.mem x) (h : ivLog a N = some res) :
    0 < x ∧ res.mem (Real.log x) := by
  unfold ivLog at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hS := dyadicScale_pos
    have hlo_pos : 0 < (a.lo : ℝ) / (dyadicScale : ℝ) := div_pos (Int.cast_pos.mpr hcond.1) hS
    have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos ha.1
    cases hl : logPt a.lo N with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      have hlm := (logPt_mem hl).2
      by_cases heq : a.lo = a.hi
      · simp only [heq, beq_self_eq_true, ↓reduceIte] at h
        injection h with hres; subst hres
        have hx_eq : x = (a.hi : ℝ) / (dyadicScale : ℝ) := by
          have h1 := ha.1; rw [heq] at h1; exact le_antisymm ha.2 h1
        refine ⟨hx_pos, ?_⟩
        rw [hx_eq]; rw [heq] at hlm; exact hlm
      · have hbeq : (a.lo == a.hi) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : logPt a.hi N with
        | none => rw [hr] at h; cases h
        | some r =>
          rw [hr] at h; injection h with hres; subst hres
          have hrm := (logPt_mem hr).2
          refine ⟨hx_pos, ?_, ?_⟩
          · exact le_trans hlm.1 (Real.log_le_log hlo_pos ha.1)
          · exact le_trans (Real.log_le_log hx_pos ha.2) hrm.2
  · cases h

theorem checkPow3Bracket_sound {r : ℚ} {qIv : Iv}
    (h : checkPow3Bracket r qIv = true) : qIv.mem ((3 : ℝ) ^ (r : ℝ)) := by
  unfold checkPow3Bracket at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hLo : logPt qIv.lo 14 with
    | none => rw [hLo] at h; cases h
    | some lLo =>
      rw [hLo] at h
      cases hHi : logPt qIv.hi 14 with
      | none => rw [hHi] at h; cases h
      | some lHi =>
        rw [hHi] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hS := dyadicScale_pos
        have hlo_m := (logPt_mem hLo).2
        have hhi_m := (logPt_mem hHi).2
        have hr_m := Iv.mem_mul (Iv.mem_ofRat r) ln3Iv_mem
        have hlog3r : Real.log ((3 : ℝ) ^ (r : ℝ)) = (r : ℝ) * Real.log 3 :=
          Real.log_rpow (by norm_num : (0 : ℝ) < 3) (r : ℝ)
        have hlo_pos : 0 < (qIv.lo : ℝ) / (dyadicScale : ℝ) := div_pos (Int.cast_pos.mpr hcond.1) hS
        have hhi_pos : 0 < (qIv.hi : ℝ) / (dyadicScale : ℝ) :=
          div_pos (Int.cast_pos.mpr (lt_of_lt_of_le hcond.1 hcond.2)) hS
        have h3_pos : 0 < (3 : ℝ) ^ (r : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
        have hle1 : Real.log ((qIv.lo : ℝ) / (dyadicScale : ℝ)) ≤ Real.log ((3 : ℝ) ^ (r : ℝ)) := by
          rw [hlog3r]
          exact le_trans hlo_m.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.1) hS.le) hr_m.1)
        have hle2 : Real.log ((3 : ℝ) ^ (r : ℝ)) ≤ Real.log ((qIv.hi : ℝ) / (dyadicScale : ℝ)) := by
          rw [hlog3r]
          exact le_trans hr_m.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h.2) hS.le) hhi_m.1)
        exact ⟨(Real.log_le_log_iff hlo_pos h3_pos).mp hle1,
               (Real.log_le_log_iff h3_pos hhi_pos).mp hle2⟩
  · cases h

/-! ### Soundness of `tailSPt`, `tailSIv`, `harmIv` -/

private theorem tailSumHornerAux_mem {yInt : Int} (hy0 : 0 < yInt) :
    ∀ (K : Nat) (sLo sHi : Int) (A : ℝ),
      (sLo : ℝ) / (dyadicScale : ℝ) ≤ A → A ≤ (sHi : ℝ) / (dyadicScale : ℝ) →
      let y := (yInt : ℝ) / (dyadicScale : ℝ)
      ((tailSumHornerAux yInt K sLo sHi).1 : ℝ) / (dyadicScale : ℝ) ≤
        A * y ^ K + ∑ j ∈ Finset.Ico 1 (K + 1), y ^ j / (j : ℝ) ∧
      A * y ^ K + ∑ j ∈ Finset.Ico 1 (K + 1), y ^ j / (j : ℝ) ≤
        ((tailSumHornerAux yInt K sLo sHi).2 : ℝ) / (dyadicScale : ℝ)
  | 0, sLo, sHi, A, hL, hR => by simp [tailSumHornerAux, hL, hR]
  | k + 1, sLo, sHi, A, hL, hR => by
    intro y
    unfold tailSumHornerAux
    have hS := dyadicScale_pos
    have hy_pos : 0 < y := div_pos (Int.cast_pos.mpr hy0) hS
    have hj_pos : (0 : Int) < ((k + 1 : Nat) : Int) := by positivity
    have hj_r : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := by positivity
    have h1j_lo : (divFloor dyadicScale ((k + 1 : Nat) : Int) : ℝ) / (dyadicScale : ℝ) ≤ 1 / ((k + 1 : Nat) : ℝ) := by
      have hfl := divFloor_le (a := dyadicScale) hj_pos
      refine le_trans (div_le_div_of_nonneg_right hfl hS.le) (le_of_eq ?_)
      push_cast; field_simp [hS.ne', hj_r.ne']
    have h1j_hi : 1 / ((k + 1 : Nat) : ℝ) ≤ (divCeil dyadicScale ((k + 1 : Nat) : Int) : ℝ) / (dyadicScale : ℝ) := by
      have hcl := le_divCeil (a := dyadicScale) hj_pos
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hcl hS.le)
      push_cast; field_simp [hS.ne', hj_r.ne']
    set A' := (A + 1 / ((k + 1 : Nat) : ℝ)) * y
    have hL' : (divFloor ((sLo + divFloor dyadicScale ((k + 1 : Nat) : Int)) * yInt) dyadicScale : ℝ) / (dyadicScale : ℝ) ≤ A' := by
      have hfl := divFloor_le (a := (sLo + divFloor dyadicScale ((k + 1 : Nat) : Int)) * yInt) dyadicScale_pos_int
      refine le_trans (div_le_div_of_nonneg_right hfl hS.le) ?_
      rw [div_div, Int.cast_mul, Int.cast_add]
      rw [show ((sLo : ℝ) + (divFloor dyadicScale ((k + 1 : Nat) : Int) : ℝ)) * (yInt : ℝ) /
          ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
          ((sLo : ℝ) / (dyadicScale : ℝ) + (divFloor dyadicScale ((k + 1 : Nat) : Int) : ℝ) / (dyadicScale : ℝ)) * y by
        dsimp only [y]; ring]
      exact mul_le_mul_of_nonneg_right (add_le_add hL h1j_lo) hy_pos.le
    have hR' : A' ≤ (divCeil ((sHi + divCeil dyadicScale ((k + 1 : Nat) : Int)) * yInt) dyadicScale : ℝ) / (dyadicScale : ℝ) := by
      have hcl := le_divCeil (a := (sHi + divCeil dyadicScale ((k + 1 : Nat) : Int)) * yInt) dyadicScale_pos_int
      refine le_trans ?_ (div_le_div_of_nonneg_right hcl hS.le)
      rw [div_div, Int.cast_mul, Int.cast_add]
      rw [show ((sHi : ℝ) + (divCeil dyadicScale ((k + 1 : Nat) : Int) : ℝ)) * (yInt : ℝ) /
          ((dyadicScale : ℝ) * (dyadicScale : ℝ)) =
          ((sHi : ℝ) / (dyadicScale : ℝ) + (divCeil dyadicScale ((k + 1 : Nat) : Int) : ℝ) / (dyadicScale : ℝ)) * y by
        dsimp only [y]; ring]
      exact mul_le_mul_of_nonneg_right (add_le_add hR h1j_hi) hy_pos.le
    have ih := tailSumHornerAux_mem hy0 k _ _ A' hL' hR'
    dsimp only at ih
    have hsum_eq : A' * y ^ k + ∑ j ∈ Finset.Ico 1 (k + 1), y ^ j / (j : ℝ) =
        A * y ^ (k + 1) + ∑ j ∈ Finset.Ico 1 (k + 2), y ^ j / (j : ℝ) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      dsimp only [A']
      rw [pow_succ]; push_cast; ring
    rw [hsum_eq] at ih
    exact ih

theorem tailSPt_mem {xInt : Int} {M_N N : Nat} {res : Iv} (hMN : 2 ≤ M_N)
    (h : tailSPt xInt M_N N = some res) :
    0 < xInt ∧ xInt < dyadicScale ∧ res.mem (tailS M_N ((xInt : ℝ) / (dyadicScale : ℝ))) := by
  unfold tailSPt at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases hlx : logPt xInt N with
    | none => rw [hlx] at h; cases h
    | some lx =>
      rw [hlx] at h; injection h with hres; subst hres
      have hS := dyadicScale_pos
      have hy0 : 0 < dyadicScale - xInt := by omega
      have hy_eq : ((dyadicScale - xInt : Int) : ℝ) / (dyadicScale : ℝ) =
          1 - (xInt : ℝ) / (dyadicScale : ℝ) := by
        push_cast; field_simp [hS.ne']
      have hsum := tailSumHornerAux_mem hy0 (M_N - 2) 0 0 0 (by simp) (by simp)
      dsimp only at hsum
      rw [zero_mul, zero_add, hy_eq, show M_N - 2 + 1 = M_N - 1 by omega] at hsum
      have hlx_m := (logPt_mem hlx).2
      refine ⟨hcond.1, hcond.2, ?_⟩
      unfold tailS Iv.mem
      push_cast; rw [sub_div, sub_div, neg_div, neg_div]
      exact ⟨by linarith [hlx_m.2, hsum.2], by linarith [hlx_m.1, hsum.1]⟩
  · cases h

private theorem tailS_antitone {M_N : Nat} (hMN : 2 ≤ M_N) :
    AntitoneOn (tailS M_N) (Set.Ioc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
  · exact fun x hx => (hasDerivAt_tailS hMN hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (hasDerivAt_tailS hMN (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hasDerivAt_tailS hMN hx'.1).deriv]
    have h1mx : 0 ≤ 1 - x := by linarith [hx'.2]
    exact neg_nonpos.mpr (div_nonneg (pow_nonneg h1mx _) hx'.1.le)

theorem tailSIv_mem {xIv res : Iv} {M_N : Nat} {x : ℝ} (hMN : 2 ≤ M_N)
    (hx : xIv.mem x) (h : tailSIv xIv M_N = some res) :
    0 < x ∧ x < 1 ∧ res.mem (tailS M_N x) := by
  unfold tailSIv at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hS := dyadicScale_pos
    have hlo_pos : 0 < (xIv.lo : ℝ) / (dyadicScale : ℝ) := div_pos (Int.cast_pos.mpr hcond.1.1) hS
    have hhi_lt1 : (xIv.hi : ℝ) / (dyadicScale : ℝ) < 1 := (div_lt_one hS).mpr (Int.cast_lt.mpr hcond.2)
    have hx0 : 0 < x := lt_of_lt_of_le hlo_pos hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hhi_lt1
    cases hsHi : tailSPt xIv.lo M_N with
    | none => rw [hsHi] at h; cases h
    | some sHi =>
      rw [hsHi] at h
      have hsHi_m := (tailSPt_mem hMN hsHi).2.2
      by_cases heq : xIv.lo = xIv.hi
      · simp only [heq, beq_self_eq_true, ↓reduceIte] at h
        injection h with hres; subst hres
        have hx_eq : x = (xIv.lo : ℝ) / (dyadicScale : ℝ) := by
          have h2 := hx.2; rw [← heq] at h2; exact le_antisymm h2 hx.1
        refine ⟨hx0, hx1, ?_⟩
        rw [hx_eq]; exact hsHi_m
      · have hbeq : (xIv.lo == xIv.hi) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        cases hsLo : tailSPt xIv.hi M_N with
        | none => rw [hsLo] at h; cases h
        | some sLo =>
          rw [hsLo] at h; injection h with hres; subst hres
          have hsLo_m := (tailSPt_mem hMN hsLo).2.2
          have hanti := tailS_antitone hMN
          have hhi_pos : 0 < (xIv.hi : ℝ) / (dyadicScale : ℝ) := lt_of_lt_of_le hx0 hx.2
          have hlo_lt1 : (xIv.lo : ℝ) / (dyadicScale : ℝ) ≤ 1 := le_trans hx.1 hx1.le
          refine ⟨hx0, hx1, ?_, ?_⟩
          · exact le_trans hsLo_m.1 (hanti ⟨hx0, hx1.le⟩ ⟨hhi_pos, hhi_lt1.le⟩ hx.2)
          · exact le_trans (hanti ⟨hlo_pos, hlo_lt1⟩ ⟨hx0, hx1.le⟩ hx.1) hsHi_m.2
  · cases h

private theorem harmIvAux_mem : ∀ (K : Nat) (lo hi : Int) (A : ℝ),
    (lo : ℝ) / (dyadicScale : ℝ) ≤ A → A ≤ (hi : ℝ) / (dyadicScale : ℝ) →
    (harmIvAux K lo hi).mem (A + ∑ j ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / (j : ℝ))
  | 0, lo, hi, A, hL, hR => by simpa [harmIvAux, Iv.mem] using And.intro hL hR
  | k + 1, lo, hi, A, hL, hR => by
    unfold harmIvAux
    have hS := dyadicScale_pos
    have hj_pos : (0 : Int) < ((k + 1 : Nat) : Int) := by positivity
    have hj_r : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := by positivity
    have h1j_lo : (divFloor dyadicScale ((k + 1 : Nat) : Int) : ℝ) / (dyadicScale : ℝ) ≤ 1 / ((k + 1 : Nat) : ℝ) := by
      refine le_trans (div_le_div_of_nonneg_right (divFloor_le (a := dyadicScale) hj_pos) hS.le) (le_of_eq ?_)
      push_cast; field_simp [hS.ne', hj_r.ne']
    have h1j_hi : 1 / ((k + 1 : Nat) : ℝ) ≤ (divCeil dyadicScale ((k + 1 : Nat) : Int) : ℝ) / (dyadicScale : ℝ) := by
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_divCeil (a := dyadicScale) hj_pos) hS.le)
      push_cast; field_simp [hS.ne', hj_r.ne']
    have ih := harmIvAux_mem k (lo + divFloor dyadicScale ((k + 1 : Nat) : Int))
      (hi + divCeil dyadicScale ((k + 1 : Nat) : Int)) (A + 1 / ((k + 1 : Nat) : ℝ))
      (by rw [Int.cast_add, add_div]; exact add_le_add hL h1j_lo)
      (by rw [Int.cast_add, add_div]; exact add_le_add hR h1j_hi)
    have hsum : A + 1 / ((k + 1 : Nat) : ℝ) + ∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (j : ℝ) =
        A + ∑ j ∈ Finset.Ico 1 (k + 2), (1 : ℝ) / (j : ℝ) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]; push_cast; ring
    rw [hsum] at ih
    exact ih

theorem harmIv_mem (K : Nat) : (harmIv K).mem (harmNum K) := by
  unfold harmIv harmNum
  simpa using harmIvAux_mem K 0 0 0 (by simp) (by simp)

/-! ### `IvDual` Soundness with Exact `HasDerivAt` -/

/-- An `IvDual` `D` soundly encloses `(f, f')` at `x` if `f` has derivative `f'` at `x`
    with `f x ∈ D.v` and `f' ∈ D.d`. -/
def IvDual.encloses (D : IvDual) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ f' : ℝ, HasDerivAt f f' x ∧ D.v.mem (f x) ∧ D.d.mem f'

theorem IvDual.encloses_const {c : Iv} {v x : ℝ} (hc : c.mem v) :
    (IvDual.const c).encloses (fun _ => v) x :=
  ⟨0, hasDerivAt_const x v, hc, Iv.mem_zero⟩

theorem IvDual.encloses_id {xIv : Iv} {x : ℝ} (hx : xIv.mem x) :
    (IvDual.mk xIv Iv.one).encloses (fun t => t) x :=
  ⟨1, hasDerivAt_id x, hx, Iv.mem_one⟩

theorem IvDual.encloses_one_sub_id {xIv : Iv} {x : ℝ} (hx : xIv.mem x) :
    (IvDual.mk (Iv.sub Iv.one xIv) (Iv.neg Iv.one)).encloses (fun t => 1 - t) x :=
  ⟨-1, by simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x),
   Iv.mem_sub Iv.mem_one hx, Iv.mem_neg Iv.mem_one⟩

theorem IvDual.encloses_add {A B : IvDual} {f g : ℝ → ℝ} {x : ℝ}
    (hA : A.encloses f x) (hB : B.encloses g x) :
    (IvDual.add A B).encloses (fun t => f t + g t) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  obtain ⟨g', hg, hgv, hgd⟩ := hB
  exact ⟨f' + g', hf.add hg, Iv.mem_add hfv hgv, Iv.mem_add hfd hgd⟩

theorem IvDual.encloses_sub {A B : IvDual} {f g : ℝ → ℝ} {x : ℝ}
    (hA : A.encloses f x) (hB : B.encloses g x) :
    (IvDual.sub A B).encloses (fun t => f t - g t) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  obtain ⟨g', hg, hgv, hgd⟩ := hB
  exact ⟨f' - g', hf.sub hg, Iv.mem_sub hfv hgv, Iv.mem_sub hfd hgd⟩

theorem IvDual.encloses_neg {A : IvDual} {f : ℝ → ℝ} {x : ℝ} (hA : A.encloses f x) :
    (IvDual.neg A).encloses (fun t => -f t) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  exact ⟨-f', hf.neg, Iv.mem_neg hfv, Iv.mem_neg hfd⟩

theorem IvDual.encloses_scale {c : Iv} {A : IvDual} {k : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hc : c.mem k) (hA : A.encloses f x) :
    (IvDual.scale c A).encloses (fun t => k * f t) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  exact ⟨k * f', hf.const_mul k, Iv.mem_mul hc hfv, Iv.mem_mul hc hfd⟩

theorem IvDual.encloses_mul {A B : IvDual} {f g : ℝ → ℝ} {x : ℝ}
    (hA : A.encloses f x) (hB : B.encloses g x) :
    (IvDual.mul A B).encloses (fun t => f t * g t) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  obtain ⟨g', hg, hgv, hgd⟩ := hB
  exact ⟨f' * g x + f x * g', hf.mul hg, Iv.mem_mul hfv hgv,
    Iv.mem_add (Iv.mem_mul hfd hgv) (Iv.mem_mul hfv hgd)⟩

theorem IvDual.encloses_divPos {A B res : IvDual} {f g : ℝ → ℝ} {x : ℝ}
    (hA : A.encloses f x) (hB : B.encloses g x) (hdiv : IvDual.divPos A B = some res) :
    (0 < g x) ∧ res.encloses (fun t => f t / g t) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  obtain ⟨g', hg, hgv, hgd⟩ := hB
  unfold IvDual.divPos at hdiv
  cases hinv : Iv.invPos B.v with
  | none => rw [hinv] at hdiv; cases hdiv
  | some inv =>
    rw [hinv] at hdiv; injection hdiv with hres; subst hres
    obtain ⟨hg_pos, hinv_m⟩ := Iv.mem_invPos hgv hinv
    refine ⟨hg_pos, (f' * g x - f x * g') / g x ^ 2, hf.div hg hg_pos.ne', ?_, ?_⟩
    · dsimp only; rw [div_eq_mul_inv]; exact Iv.mem_mul hfv hinv_m
    · dsimp only; rw [div_eq_mul_inv, ← inv_pow, sq]
      exact Iv.mem_mul (Iv.mem_sub (Iv.mem_mul hfd hgv) (Iv.mem_mul hfv hgd)) (Iv.mem_mul hinv_m hinv_m)

theorem IvDual.encloses_log {A res : IvDual} {f : ℝ → ℝ} {x : ℝ}
    (hA : A.encloses f x) (hlog : IvDual.log A = some res) :
    0 < f x ∧ res.encloses (fun t => Real.log (f t)) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  unfold IvDual.log at hlog
  cases hl : ivLog A.v with
  | none => rw [hl] at hlog; cases hlog
  | some lv =>
    cases hinv : Iv.invPos A.v with
    | none => rw [hl, hinv] at hlog; cases hlog
    | some inv =>
      rw [hl, hinv] at hlog; injection hlog with hres; subst hres
      obtain ⟨hf_pos, hlv_m⟩ := ivLog_mem hfv hl
      obtain ⟨_, hinv_m⟩ := Iv.mem_invPos hfv hinv
      exact ⟨hf_pos, f' / f x, hf.log hf_pos.ne', hlv_m,
        by rw [div_eq_mul_inv]; exact Iv.mem_mul hfd hinv_m⟩

theorem IvDual.encloses_powNat {A : IvDual} {f : ℝ → ℝ} {n : Nat} {x : ℝ}
    (hn : n < 8192) (hA : A.encloses f x) :
    (IvDual.powNat A n).encloses (fun t => (f t) ^ n) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hA
  unfold IvDual.powNat
  by_cases h0 : n = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pow_zero]
    exact ⟨0, hasDerivAt_const x 1, Iv.mem_one, Iv.mem_zero⟩
  · by_cases h1 : n = 1
    · subst h1; simpa using ⟨f', hf, hfv, hfd⟩
    · have hb0 : (n == 0) = false := beq_false_of_ne h0
      have hb1 : (n == 1) = false := beq_false_of_ne h1
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      have hnm1 := Iv.mem_powNat (n := n - 1) (by omega) hfv
      refine ⟨(n : ℝ) * (f x) ^ (n - 1) * f', hf.pow n, ?_, ?_⟩
      · dsimp only; rw [show (f x) ^ n = (f x) ^ (n - 1) * f x by rw [← pow_succ]; congr 1; omega]
        exact Iv.mem_mul hnm1 hfv
      · exact Iv.mem_mul (Iv.mem_mul (Iv.mem_ofNat n) hnm1) hfd

theorem IvDual.encloses_entropy {Z res : IvDual} {f : ℝ → ℝ} {x : ℝ}
    (hZ : Z.encloses f x) (hent : IvDual.entropy Z = some res) :
    0 < f x ∧ f x < 1 ∧ res.encloses (fun t => binEntropy (f t)) x := by
  obtain ⟨f', hf, hfv, hfd⟩ := hZ
  unfold IvDual.entropy at hent
  dsimp only at hent
  cases hlz : ivLog Z.v with
  | none => rw [hlz] at hent; cases hent
  | some lz =>
    cases hloz : ivLog (Iv.sub Iv.one Z.v) with
    | none => rw [hlz, hloz] at hent; cases hent
    | some loz =>
      rw [hlz, hloz] at hent; injection hent with hres; subst hres
      obtain ⟨hf0, hlz_m⟩ := ivLog_mem hfv hlz
      obtain ⟨h1mf0, hloz_m⟩ := ivLog_mem (Iv.mem_sub Iv.mem_one hfv) hloz
      have hf1 : f x < 1 := by linarith
      refine ⟨hf0, hf1, f' * (Real.log (1 - f x) - Real.log (f x)), ?_, ?_, ?_⟩
      · have hd := (hasDerivAt_binEntropy hf0 hf1).comp x hf
        convert hd using 1; ring
      · unfold binEntropy
        exact Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hfv hlz_m)) (Iv.mem_mul (Iv.mem_sub Iv.mem_one hfv) hloz_m)
      · exact Iv.mem_mul hfd (Iv.mem_sub hloz_m hlz_m)

/-! ### Soundness of `mkBoxIv`, `evalPsiVal`, `evalPsiDual`, and Centered MVT -/

/-- Exact real `TrialParams` associated with a rational `BoxCert`. -/
def BoxCert.toTrial (box : BoxCert) : TrialParams where
  V1 := (box.V1 : ℝ)
  V2 := (box.V2 : ℝ)
  W2 := (box.W2 : ℝ)
  lam0 := (box.lam0 : ℝ)
  V_unis := box.V_unis.map fun q => (q : ℝ)

private theorem mkUniIvList_sound : ∀ (vs : List ℚ) (res : List (Iv × Iv)),
    mkUniIvList vs = some res →
    res.length = vs.length ∧
    ∀ p ∈ vs.zip res, 0 < (p.1 : ℝ) ∧ p.2.1.mem (p.1 : ℝ) ∧ p.2.2.mem (Real.log (p.1 : ℝ))
  | [], res, h => by unfold mkUniIvList at h; injection h with hr; subst hr; simp
  | v :: vs, res, h => by
    unfold mkUniIvList at h
    dsimp only at h
    cases hlv : ivLog (Iv.ofRat v) with
    | none => rw [hlv] at h; cases h
    | some lv =>
      cases hrest : mkUniIvList vs with
      | none => rw [hlv, hrest] at h; cases h
      | some rest =>
        rw [hlv, hrest] at h; injection h with hr; subst hr
        obtain ⟨hv0, hlv_m⟩ := ivLog_mem (Iv.mem_ofRat v) hlv
        obtain ⟨hlen, hall⟩ := mkUniIvList_sound vs rest hrest
        refine ⟨by simp [hlen], fun p hp => ?_⟩
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | htail
        · exact ⟨hv0, Iv.mem_ofRat v, hlv_m⟩
        · exact hall p htail

/-- Invariant satisfied by `mkBoxIv siv box = some biv`. -/
private structure BoxIvValid (spec : LayoutSpec) (box : BoxCert) (biv : BoxIv) : Prop where
  hV1_pos : 0 < (box.V1 : ℝ)
  hV1_m : biv.V1.mem (box.V1 : ℝ)
  hlV1_m : biv.lV1.mem (Real.log (box.V1 : ℝ))
  hVunis_len : biv.V_unis.length = box.V_unis.length
  hVunis_m : ∀ p ∈ box.V_unis.zip biv.V_unis,
    0 < (p.1 : ℝ) ∧ p.2.1.mem (p.1 : ℝ) ∧ p.2.2.mem (Real.log (p.1 : ℝ))
  hrs : spec.use_rs = true →
    qS spec ≤ (box.V2 : ℝ) ∧ qS spec ≤ (box.W2 : ℝ) ∧ 0 < cAA (qS spec) (box.V2 : ℝ) ∧
    biv.V2.mem (box.V2 : ℝ) ∧ biv.W2.mem (box.W2 : ℝ) ∧ biv.lam0.mem (box.lam0 : ℝ) ∧
    biv.lV2.mem (Real.log (box.V2 : ℝ)) ∧ biv.lW2.mem (Real.log (box.W2 : ℝ)) ∧
    biv.inv4cAA.mem (1 / (4 * cAA (qS spec) (box.V2 : ℝ))) ∧
    biv.qSV2.mem (qS spec * (box.V2 : ℝ)) ∧ biv.qSW2.mem (qS spec * (box.W2 : ℝ)) ∧
    biv.V2W2.mem ((box.V2 : ℝ) * (box.W2 : ℝ)) ∧ biv.V2sq.mem ((box.V2 : ℝ) ^ 2)

private theorem mkBoxIv_sound {spec : LayoutSpec} {qSIv qNIv : Iv} {box : BoxCert} {biv : BoxIv}
    (hqS : qSIv.mem (qS spec))
    (h : mkBoxIv (mkSpecIv spec qSIv qNIv) box = some biv) :
    BoxIvValid spec box biv := by
  unfold mkBoxIv at h
  dsimp only at h
  cases hlV1 : ivLog (Iv.ofRat box.V1) with
  | none => rw [hlV1] at h; cases h
  | some lV1 =>
    cases hVu : mkUniIvList box.V_unis with
    | none => rw [hlV1, hVu] at h; cases h
    | some vUnis =>
      rw [hlV1, hVu] at h
      dsimp only at h
      obtain ⟨hV1_pos, hlV1_m⟩ := ivLog_mem (Iv.mem_ofRat box.V1) hlV1
      obtain ⟨hVlen, hVm⟩ := mkUniIvList_sound box.V_unis vUnis hVu
      by_cases hrs : spec.use_rs = true
      · have hnot : (!(mkSpecIv spec qSIv qNIv).use_rs) = false := by simp [mkSpecIv, hrs]
        rw [hnot] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hge
          simp only [Bool.and_eq_true, decide_eq_true_eq, mkSpecIv] at hge
          cases hmax : Iv.maxSelfInv (Iv.ofRat box.V2) with
          | none => rw [hmax] at h; cases h
          | some maxV =>
            cases hlV2 : ivLog (Iv.ofRat box.V2) with
            | none => rw [hmax, hlV2] at h; cases h
            | some lV2 =>
              cases hlW2 : ivLog (Iv.ofRat box.W2) with
              | none => rw [hmax, hlV2, hlW2] at h; cases h
              | some lW2 =>
                rw [hmax, hlV2, hlW2] at h; dsimp only at h
                cases hfrac : Iv.divPos (mkSpecIv spec qSIv qNIv).cS
                    (Iv.mul (Iv.ofInt 4) (Iv.add Iv.one (mkSpecIv spec qSIv qNIv).qS)) with
                | none => rw [hfrac] at h; cases h
                | some fracC =>
                  rw [hfrac] at h; dsimp only at h
                  set cAAIv := Iv.sub Iv.eighth (Iv.mul fracC maxV)
                  cases hinv4 : Iv.invPos (Iv.mul (Iv.ofInt 4) cAAIv) with
                  | none => rw [hinv4] at h; cases h
                  | some inv4cAA =>
                    rw [hinv4] at h; dsimp only at h
                    split at h
                    · rename_i hcAA_lo
                      simp only [decide_eq_true_eq] at hcAA_lo
                      injection h with hbiv; subst hbiv
                      have hS := dyadicScale_pos
                      have hV2_ge : qS spec ≤ (box.V2 : ℝ) :=
                        le_trans hqS.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hge.1) hS.le) (Iv.mem_ofRat box.V2).1)
                      have hW2_ge : qS spec ≤ (box.W2 : ℝ) :=
                        le_trans hqS.2 (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hge.2) hS.le) (Iv.mem_ofRat box.W2).1)
                      obtain ⟨_, hmax_m⟩ := Iv.mem_maxSelfInv (Iv.mem_ofRat box.V2) hmax
                      obtain ⟨_, hlV2_m⟩ := ivLog_mem (Iv.mem_ofRat box.V2) hlV2
                      obtain ⟨_, hlW2_m⟩ := ivLog_mem (Iv.mem_ofRat box.W2) hlW2
                      have hcS_m : (mkSpecIv spec qSIv qNIv).cS.mem (1 - qS spec) :=
                        Iv.mem_sub Iv.mem_one hqS
                      have hden_m : (Iv.mul (Iv.ofInt 4) (Iv.add Iv.one (mkSpecIv spec qSIv qNIv).qS)).mem
                          (4 * (1 + qS spec)) :=
                        Iv.mem_mul (by simpa using Iv.mem_ofInt 4) (Iv.mem_add Iv.mem_one hqS)
                      obtain ⟨_, hfrac_m⟩ := Iv.mem_divPos hcS_m hden_m hfrac
                      have hcAA_m : cAAIv.mem (cAA (qS spec) (box.V2 : ℝ)) := by
                        unfold cAA
                        exact Iv.mem_sub Iv.mem_eighth (Iv.mem_mul hfrac_m hmax_m)
                      have hcAA_pos : 0 < cAA (qS spec) (box.V2 : ℝ) :=
                        lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hcAA_lo) hS) hcAA_m.1
                      obtain ⟨_, hinv4_m⟩ := Iv.mem_invPos
                        (Iv.mem_mul (by simpa using Iv.mem_ofInt 4) hcAA_m) hinv4
                      refine ⟨hV1_pos, Iv.mem_ofRat _, hlV1_m, hVlen, hVm, fun _ => ?_⟩
                      refine ⟨hV2_ge, hW2_ge, hcAA_pos, Iv.mem_ofRat _, Iv.mem_ofRat _, Iv.mem_ofRat _,
                        hlV2_m, hlW2_m, by rwa [one_div], Iv.mem_mul hqS (Iv.mem_ofRat _),
                        Iv.mem_mul hqS (Iv.mem_ofRat _),
                        Iv.mem_mul (Iv.mem_ofRat _) (Iv.mem_ofRat _),
                        by rw [sq]; exact Iv.mem_mul (Iv.mem_ofRat _) (Iv.mem_ofRat _)⟩
                    · cases h
        · cases h
      · have hnot : (!(mkSpecIv spec qSIv qNIv).use_rs) = true := by simp [mkSpecIv, hrs]
        rw [hnot] at h; simp only [↓reduceIte] at h
        injection h with hbiv; subst hbiv
        exact ⟨hV1_pos, Iv.mem_ofRat _, hlV1_m, hVlen, hVm, fun hcontra => absurd hcontra hrs⟩

private theorem evalUnisVal_sound {qS_val : ℝ} {cS xIv yIv : Iv} {x : ℝ}
    (hcS : cS.mem (1 - qS_val)) (hx : xIv.mem x) (hy : yIv.mem (1 - x)) :
    ∀ (us : List (Nat × Nat)) (vs : List ℚ) (vIvs : List (Iv × Iv)) (res : Iv),
      (∀ kc ∈ us, 0 < kc.1 ∧ kc.1 < 8192) →
      vIvs.length = vs.length →
      (∀ p ∈ vs.zip vIvs, p.2.1.mem (p.1 : ℝ) ∧ p.2.2.mem (Real.log (p.1 : ℝ))) →
      evalUnisVal cS xIv yIv (us.map fun kc => (kc.1, Iv.ofFrac (kc.2 : Int) kc.1)) vIvs = some res →
      res.mem (((us.zip (vs.map fun q => (q : ℝ))).map fun p => pool3Term qS_val p.1.1 p.1.2 p.2 x).sum)
  | [], [], [], res, _, _, _, h => by
    unfold evalUnisVal at h; injection h with hr; subst hr; simpa using Iv.mem_zero
  | [], _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | [], [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _ :: _, _, _, _, _, h => by unfold evalUnisVal at h; cases h
  | _ :: _, [], [], _, _, _, _, h => by unfold evalUnisVal at h; cases h
  | _ :: _, [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | (kU, cU) :: us, v :: vs, (vIv, lvIv) :: vIvs, res, hbd, hlen, hvm, h => by
    simp only [List.map_cons] at h
    unfold evalUnisVal at h
    dsimp only at h
    have hk_pos : 0 < kU := (hbd (kU, cU) (List.mem_cons_self ..)).1
    have hk_lt : kU < 8192 := (hbd (kU, cU) (List.mem_cons_self ..)).2
    have hvh := hvm (v, (vIv, lvIv)) (List.mem_cons_self ..)
    set hIv := Iv.add yIv (Iv.mul xIv vIv)
    set arg := Iv.sub (Iv.powNat hIv kU)
      (Iv.mul (Iv.mul xIv (Iv.powNat yIv (kU - 1))) (Iv.mul (Iv.ofInt (kU : Int)) (Iv.mul cS vIv)))
    cases hlarg : ivLog arg with
    | none => rw [hlarg] at h; cases h
    | some larg =>
      cases hrest : evalUnisVal cS xIv yIv
          (us.map fun kc => (kc.1, Iv.ofFrac (kc.2 : Int) kc.1)) vIvs with
      | none => rw [hlarg, hrest] at h; cases h
      | some rest =>
        rw [hlarg, hrest] at h; injection h with hr; subst hr
        have hh_m : hIv.mem (1 - x + (v : ℝ) * x) := by
          rw [mul_comm (v : ℝ) x]; exact Iv.mem_add hy (Iv.mem_mul hx hvh.1)
        have harg_m : arg.mem ((1 - x + (v : ℝ) * x) ^ kU - (kU : ℝ) * (1 - qS_val) * (v : ℝ) * x * (1 - x) ^ (kU - 1)) := by
          have h2 : (Iv.mul (Iv.mul xIv (Iv.powNat yIv (kU - 1)))
              (Iv.mul (Iv.ofInt (kU : Int)) (Iv.mul cS vIv))).mem
              ((kU : ℝ) * (1 - qS_val) * (v : ℝ) * x * (1 - x) ^ (kU - 1)) := by
            have := Iv.mem_mul (Iv.mem_mul hx (Iv.mem_powNat (n := kU - 1) (by omega) hy))
              (Iv.mem_mul (Iv.mem_ofNat kU) (Iv.mem_mul hcS hvh.1))
            convert this using 1; ring
          exact Iv.mem_sub (Iv.mem_powNat hk_lt hh_m) h2
        obtain ⟨_, hlarg_m⟩ := ivLog_mem harg_m hlarg
        have hterm_m : (Iv.mul (Iv.sub larg (Iv.mul xIv (Iv.mul (Iv.ofInt (kU : Int)) lvIv)))
            (Iv.ofFrac (cU : Int) kU)).mem (pool3Term qS_val kU cU (v : ℝ) x) := by
          unfold pool3Term
          have hdens : (Iv.ofFrac (cU : Int) kU).mem ((cU : ℝ) / (kU : ℝ)) := by
            simpa using Iv.mem_ofFrac (num := (cU : Int)) hk_pos
          have hsub : (Iv.sub larg (Iv.mul xIv (Iv.mul (Iv.ofInt (kU : Int)) lvIv))).mem
              (Real.log ((1 - x + (v : ℝ) * x) ^ kU - (kU : ℝ) * (1 - qS_val) * (v : ℝ) * x * (1 - x) ^ (kU - 1)) -
                (kU : ℝ) * x * Real.log (v : ℝ)) := by
            have := Iv.mem_sub hlarg_m (Iv.mem_mul hx (Iv.mem_mul (Iv.mem_ofNat kU) hvh.2))
            convert this using 1; ring
          rw [mul_comm]; exact Iv.mem_mul hsub hdens
        have ih := evalUnisVal_sound hcS hx hy us vs vIvs rest
          (fun kc hkc => hbd kc (List.mem_cons_of_mem _ hkc))
          (by simp at hlen; exact hlen)
          (fun p hp => hvm p (List.mem_cons_of_mem _ hp)) hrest
        exact Iv.mem_add hterm_m ih

private theorem evalPool4Val_sound {q_val : ℝ} {cQ xIv yIv : Iv} {x : ℝ}
    (hcQ : cQ.mem (1 - q_val)) (hx : xIv.mem x) (hy : yIv.mem (1 - x)) :
    ∀ (ps : List (Nat × ℚ)) (res : Iv),
      (∀ kd ∈ ps, kd.1 < 8192) →
      evalPool4Val cQ xIv yIv (ps.map fun kd => (kd.1, Iv.ofRat kd.2)) = some res →
      res.mem ((ps.map fun kd => pool4Term q_val kd.1 (kd.2 : ℝ) x).sum)
  | [], res, _, h => by unfold evalPool4Val at h; injection h with hr; subst hr; simpa using Iv.mem_zero
  | (k, d) :: ps, res, hbd, h => by
    simp only [List.map_cons] at h
    unfold evalPool4Val at h
    dsimp only at h
    have hk_lt : k < 8192 := hbd (k, d) (List.mem_cons_self ..)
    set arg := if k == 1 then Iv.sub Iv.one (Iv.mul xIv cQ)
      else Iv.sub Iv.one (Iv.mul (Iv.mul xIv (Iv.powNat yIv (k - 1))) (Iv.mul (Iv.ofInt (k : Int)) cQ))
    cases hlarg : ivLog arg with
    | none => rw [hlarg] at h; cases h
    | some larg =>
      cases hrest : evalPool4Val cQ xIv yIv (ps.map fun kd => (kd.1, Iv.ofRat kd.2)) with
      | none => rw [hlarg, hrest] at h; cases h
      | some rest =>
        rw [hlarg, hrest] at h; injection h with hr; subst hr
        have harg_m : arg.mem (1 - (1 - q_val) * (k : ℝ) * x * (1 - x) ^ (k - 1)) := by
          dsimp only [arg]
          by_cases hk1 : k = 1
          · subst hk1; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
            have := Iv.mem_sub Iv.mem_one (Iv.mem_mul hx hcQ)
            convert this using 1; ring
          · have hbf : (k == 1) = false := beq_false_of_ne hk1
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have := Iv.mem_sub Iv.mem_one
              (Iv.mem_mul (Iv.mem_mul hx (Iv.mem_powNat (n := k - 1) (by omega) hy)) (Iv.mem_mul (Iv.mem_ofNat k) hcQ))
            convert this using 1; ring
        obtain ⟨_, hlarg_m⟩ := ivLog_mem harg_m hlarg
        have hterm_m : (Iv.mul larg (Iv.ofRat d)).mem (pool4Term q_val k (d : ℝ) x) := by
          unfold pool4Term; rw [mul_comm]; exact Iv.mem_mul hlarg_m (Iv.mem_ofRat d)
        have ih := evalPool4Val_sound hcQ hx hy ps rest
          (fun kd hkd => hbd kd (List.mem_cons_of_mem _ hkd)) hrest
        simp only [List.map_cons, List.sum_cons]
        exact Iv.mem_add hterm_m ih

private theorem evalPsiVal_sound {spec : LayoutSpec} {qSIv qNIv xIv res : Iv}
    {box : BoxCert} {biv : BoxIv} {x : ℝ}
    (hv : LayoutValid spec) (hKmax_lt : spec.K_max < 8192)
    (hqS : qSIv.mem (qS spec)) (hqN : qNIv.mem (qN spec))
    (hbiv : BoxIvValid spec box biv) (hx : xIv.mem x)
    (h : evalPsiVal (mkSpecIv spec qSIv qNIv) biv xIv = some res) :
    res.mem (psiTilted spec box.toTrial x) := by
  unfold evalPsiVal at h
  dsimp only at h
  split at h
  · rename_i hxy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
    set siv := mkSpecIv spec qSIv qNIv
    set yIv := Iv.sub Iv.one xIv
    have hy : yIv.mem (1 - x) := Iv.mem_sub Iv.mem_one hx
    have hcS : siv.cS.mem (1 - qS spec) := Iv.mem_sub Iv.mem_one hqS
    have hcN : siv.cN.mem (1 - qN spec) := Iv.mem_sub Iv.mem_one hqN
    cases hbase : (if siv.use_rs then some Iv.zero
      else match ivLog xIv, ivLog yIv with
        | some lx, some ly => some (Iv.sub (Iv.neg (Iv.mul xIv lx)) (Iv.mul yIv ly))
        | _, _ => none) with
    | none => rw [hbase] at h; cases h
    | some base =>
      cases hp1 : (match ivLog (Iv.add yIv (Iv.mul xIv (Iv.mul siv.qS biv.V1))),
            ivLog (Iv.add yIv (Iv.mul xIv biv.V1)) with
        | some la1, some la2 =>
          some (Iv.sub (Iv.add (Iv.mul siv.rho1 la1) (Iv.mul siv.omRho1 la2)) (Iv.mul xIv biv.lV1))
        | _, _ => none) with
      | none => rw [hbase, hp1] at h; cases h
      | some p1 =>
        cases hp2 : (if !siv.use_rs then some Iv.zero
          else
            let halfT0 := Iv.mul (Iv.mul (Iv.mul xIv biv.lam0) yIv) Iv.half
            let u0 := Iv.add xIv halfT0
            let v0 := Iv.sub xIv halfT0
            let ou0 := Iv.sub Iv.one u0
            let ov0 := Iv.sub Iv.one v0
            if decide (0 < u0.lo) && decide (0 < ou0.lo) && decide (0 < v0.lo) && decide (0 < ov0.lo) then
              let Pab := Iv.add (Iv.add (Iv.mul ou0 ov0) (Iv.mul (Iv.mul u0 ov0) biv.qSV2))
                (Iv.add (Iv.mul (Iv.mul ou0 v0) biv.qSW2) (Iv.mul (Iv.mul u0 v0) biv.V2W2))
              let dPab := Iv.mul (Iv.sub
                (Iv.add (Iv.mul ov0 (Iv.sub biv.qSV2 Iv.one)) (Iv.mul v0 (Iv.sub biv.V2W2 biv.qSW2)))
                (Iv.add (Iv.mul ou0 (Iv.sub biv.qSW2 Iv.one)) (Iv.mul u0 (Iv.sub biv.V2W2 biv.qSV2)))) Iv.half
              let twoQSV2 := Iv.mul (Iv.ofInt 2) biv.qSV2
              let Paa := Iv.add (Iv.add (Iv.mul ou0 ou0) (Iv.mul (Iv.mul u0 ou0) twoQSV2))
                (Iv.mul (Iv.mul u0 u0) biv.V2sq)
              let dPaa := Iv.add (Iv.mul ou0 (Iv.sub biv.qSV2 Iv.one))
                (Iv.mul u0 (Iv.sub biv.V2sq biv.qSV2))
              match ivLog Pab, ivLog Paa, ivLog u0, ivLog ou0, ivLog v0, ivLog ov0,
                    Iv.divPos dPab Pab, Iv.divPos dPaa Paa with
              | some lPab, some lPaa, some lu0, some lou0, some lv0, some lov0, some qAB, some qAA =>
                let HeU := Iv.sub (Iv.neg (Iv.mul u0 lu0)) (Iv.mul ou0 lou0)
                let HeV := Iv.sub (Iv.neg (Iv.mul v0 lv0)) (Iv.mul ov0 lov0)
                let c72 := Iv.ofFrac 7 2
                let c74 := Iv.ofFrac 7 4
                let c32 := Iv.ofFrac 3 2
                let G2He := Iv.add (Iv.sub (Iv.sub
                  (Iv.add (Iv.mul (Iv.ofInt 3) lPab) (Iv.mul Iv.quarter lPaa))
                  (Iv.mul u0 (Iv.mul c72 biv.lV2)))
                  (Iv.mul v0 (Iv.mul (Iv.ofInt 3) biv.lW2)))
                  (Iv.mul (Iv.add HeU HeV) Iv.half)
                let G2p := Iv.sub (Iv.add (Iv.sub
                  (Iv.add (Iv.mul (Iv.ofInt 3) qAB) (Iv.mul Iv.quarter qAA))
                  (Iv.mul c74 biv.lV2))
                  (Iv.mul c32 biv.lW2))
                  (Iv.mul (Iv.sub (Iv.sub (Iv.add lu0 lov0) lou0) lv0) Iv.quarter)
                some (Iv.add G2He (Iv.mul (Iv.mul (Iv.mul G2p G2p) (Iv.mul xIv yIv)) biv.inv4cAA))
              | _, _, _, _, _, _, _, _ => none
            else none) with
        | none => rw [hbase, hp1, hp2] at h; cases h
        | some p2 =>
          cases hp3 : evalUnisVal siv.cS xIv yIv siv.unis biv.V_unis with
          | none => rw [hbase, hp1, hp2, hp3] at h; cases h
          | some p3 =>
            cases hp4S : evalPool4Val siv.cS xIv yIv siv.Si with
            | none => rw [hbase, hp1, hp2, hp3, hp4S] at h; cases h
            | some p4S =>
              cases hp4N : evalPool4Val siv.cN xIv yIv siv.N_pools with
              | none => rw [hbase, hp1, hp2, hp3, hp4S, hp4N] at h; cases h
              | some p4N =>
                cases hsIv : tailSIv xIv siv.M_N with
                | none => rw [hbase, hp1, hp2, hp3, hp4S, hp4N, hsIv] at h; cases h
                | some sIv =>
                  rw [hbase, hp1, hp2, hp3, hp4S, hp4N, hsIv] at h
                  injection h with hres; subst hres
                  -- 1. Base (`0` or `binEntropy x`)
                  have hbase_m : base.mem (if spec.use_rs then 0 else binEntropy x) := by
                    by_cases hrs : spec.use_rs = true
                    · simp only [siv, mkSpecIv, hrs, ↓reduceIte] at hbase ⊢
                      injection hbase with hb; subst hb; exact Iv.mem_zero
                    · simp only [siv, mkSpecIv, hrs, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
                      cases hlx : ivLog xIv with
                      | none => rw [hlx] at hbase; cases hbase
                      | some lx =>
                        cases hly : ivLog yIv with
                        | none => rw [hlx, hly] at hbase; cases hbase
                        | some ly =>
                          rw [hlx, hly] at hbase; injection hbase with hb; subst hb
                          unfold binEntropy
                          exact Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hx (ivLog_mem hx hlx).2))
                            (Iv.mem_mul hy (ivLog_mem hy hly).2)
                  -- 2. Pool 1
                  have hp1_m : p1.mem (pool1Term (qS spec) (spec.rho1 : ℝ) box.toTrial.V1 x) := by
                    cases hla1 : ivLog (Iv.add yIv (Iv.mul xIv (Iv.mul siv.qS biv.V1))) with
                    | none => rw [hla1] at hp1; cases hp1
                    | some la1 =>
                      cases hla2 : ivLog (Iv.add yIv (Iv.mul xIv biv.V1)) with
                      | none => rw [hla1, hla2] at hp1; cases hp1
                      | some la2 =>
                        rw [hla1, hla2] at hp1; injection hp1 with hp1; subst hp1
                        have ha1 := Iv.mem_add hy (Iv.mem_mul hx (Iv.mem_mul hqS hbiv.hV1_m))
                        have ha2 := Iv.mem_add hy (Iv.mem_mul hx hbiv.hV1_m)
                        have ha1' : (Iv.add yIv (Iv.mul xIv (Iv.mul siv.qS biv.V1))).mem
                            (1 - x + qS spec * (box.V1 : ℝ) * x) := by convert ha1 using 1; ring
                        have ha2' : (Iv.add yIv (Iv.mul xIv biv.V1)).mem
                            (1 - x + (box.V1 : ℝ) * x) := by convert ha2 using 1; ring
                        unfold pool1Term BoxCert.toTrial
                        exact Iv.mem_sub (Iv.mem_add
                          (Iv.mem_mul (Iv.mem_ofRat spec.rho1) (ivLog_mem ha1' hla1).2)
                          (Iv.mem_mul (Iv.mem_sub Iv.mem_one (Iv.mem_ofRat spec.rho1)) (ivLog_mem ha2' hla2).2))
                          (Iv.mem_mul hx hbiv.hlV1_m)
                  -- 3. Pool 2
                  have hp2_m : p2.mem (if spec.use_rs then
                      pool2Term (qS spec) box.toTrial.V2 box.toTrial.W2 box.toTrial.lam0 x else 0) := by
                    by_cases hrs : spec.use_rs = true
                    · simp only [siv, mkSpecIv, hrs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp2 ⊢
                      obtain ⟨_, _, _, hV2_m, hW2_m, hlam_m, hlV2_m, hlW2_m, hinv4_m,
                        hqSV2_m, hqSW2_m, hV2W2_m, hV2sq_m⟩ := hbiv.hrs hrs
                      split at hp2
                      · set t0 := x * (box.lam0 : ℝ) * (1 - x)
                        set u0_r := x + t0 / 2
                        set v0_r := x - t0 / 2
                        set halfT0 := Iv.mul (Iv.mul (Iv.mul xIv biv.lam0) yIv) Iv.half
                        set u0 := Iv.add xIv halfT0
                        set v0 := Iv.sub xIv halfT0
                        set ou0 := Iv.sub Iv.one u0
                        set ov0 := Iv.sub Iv.one v0
                        have ht0_m : halfT0.mem (t0 / 2) := by
                          have := Iv.mem_mul (Iv.mem_mul (Iv.mem_mul hx hlam_m) hy) Iv.mem_half
                          convert this using 1; dsimp only [t0]; ring
                        have hu0_m : u0.mem u0_r := Iv.mem_add hx ht0_m
                        have hv0_m : v0.mem v0_r := Iv.mem_sub hx ht0_m
                        have hou0_m : ou0.mem (1 - u0_r) := Iv.mem_sub Iv.mem_one hu0_m
                        have hov0_m : ov0.mem (1 - v0_r) := Iv.mem_sub Iv.mem_one hv0_m
                        set Pab := Iv.add (Iv.add (Iv.mul ou0 ov0) (Iv.mul (Iv.mul u0 ov0) biv.qSV2))
                          (Iv.add (Iv.mul (Iv.mul ou0 v0) biv.qSW2) (Iv.mul (Iv.mul u0 v0) biv.V2W2))
                        set dPab := Iv.mul (Iv.sub
                          (Iv.add (Iv.mul ov0 (Iv.sub biv.qSV2 Iv.one)) (Iv.mul v0 (Iv.sub biv.V2W2 biv.qSW2)))
                          (Iv.add (Iv.mul ou0 (Iv.sub biv.qSW2 Iv.one)) (Iv.mul u0 (Iv.sub biv.V2W2 biv.qSV2)))) Iv.half
                        set Paa := Iv.add (Iv.add (Iv.mul ou0 ou0) (Iv.mul (Iv.mul u0 ou0) (Iv.mul (Iv.ofInt 2) biv.qSV2)))
                          (Iv.mul (Iv.mul u0 u0) biv.V2sq)
                        set dPaa := Iv.add (Iv.mul ou0 (Iv.sub biv.qSV2 Iv.one))
                          (Iv.mul u0 (Iv.sub biv.V2sq biv.qSV2))
                        have hPab_m : Pab.mem (pAB (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) u0_r v0_r) := by
                          unfold pAB
                          have := Iv.mem_add (Iv.mem_add (Iv.mem_mul hou0_m hov0_m)
                            (Iv.mem_mul (Iv.mem_mul hu0_m hov0_m) hqSV2_m))
                            (Iv.mem_add (Iv.mem_mul (Iv.mem_mul hou0_m hv0_m) hqSW2_m)
                              (Iv.mem_mul (Iv.mem_mul hu0_m hv0_m) hV2W2_m))
                          convert this using 1; ring
                        have hdPab_m : dPab.mem (dPABdt (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) u0_r v0_r) := by
                          unfold dPABdt
                          have := Iv.mem_mul (Iv.mem_sub
                            (Iv.mem_add (Iv.mem_mul hov0_m (Iv.mem_sub hqSV2_m Iv.mem_one))
                              (Iv.mem_mul hv0_m (Iv.mem_sub hV2W2_m hqSW2_m)))
                            (Iv.mem_add (Iv.mem_mul hou0_m (Iv.mem_sub hqSW2_m Iv.mem_one))
                              (Iv.mem_mul hu0_m (Iv.mem_sub hV2W2_m hqSV2_m)))) Iv.mem_half
                          convert this using 1; ring
                        have hPaa_m : Paa.mem (pAA (qS spec) (box.V2 : ℝ) u0_r) := by
                          unfold pAA
                          have := Iv.mem_add (Iv.mem_add (Iv.mem_mul hou0_m hou0_m)
                            (Iv.mem_mul (Iv.mem_mul hu0_m hou0_m) (Iv.mem_mul (by simpa using Iv.mem_ofInt 2) hqSV2_m)))
                            (Iv.mem_mul (Iv.mem_mul hu0_m hu0_m) hV2sq_m)
                          convert this using 1; ring
                        have hdPaa_m : dPaa.mem (dPAAdt (qS spec) (box.V2 : ℝ) u0_r) := by
                          unfold dPAAdt
                          exact Iv.mem_add (Iv.mem_mul hou0_m (Iv.mem_sub hqSV2_m Iv.mem_one))
                            (Iv.mem_mul hu0_m (Iv.mem_sub hV2sq_m hqSV2_m))
                        cases hlPab : ivLog Pab with
                        | none => rw [hlPab] at hp2; cases hp2
                        | some lPab =>
                          cases hlPaa : ivLog Paa with
                          | none => rw [hlPab, hlPaa] at hp2; cases hp2
                          | some lPaa =>
                            cases hlu0 : ivLog u0 with
                            | none => rw [hlPab, hlPaa, hlu0] at hp2; cases hp2
                            | some lu0 =>
                              cases hlou0 : ivLog ou0 with
                              | none => rw [hlPab, hlPaa, hlu0, hlou0] at hp2; cases hp2
                              | some lou0 =>
                                cases hlv0 : ivLog v0 with
                                | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0] at hp2; cases hp2
                                | some lv0 =>
                                  cases hlov0 : ivLog ov0 with
                                  | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0] at hp2; cases hp2
                                  | some lov0 =>
                                    cases hqAB : Iv.divPos dPab Pab with
                                    | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, hqAB] at hp2; cases hp2
                                    | some qAB =>
                                      cases hqAA : Iv.divPos dPaa Paa with
                                      | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, hqAB, hqAA] at hp2; cases hp2
                                      | some qAA =>
                                        rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, hqAB, hqAA] at hp2
                                        injection hp2 with hp2; subst hp2
                                        have hHeU : (Iv.sub (Iv.neg (Iv.mul u0 lu0)) (Iv.mul ou0 lou0)).mem (binEntropy u0_r) :=
                                          Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hu0_m (ivLog_mem hu0_m hlu0).2))
                                            (Iv.mem_mul hou0_m (ivLog_mem hou0_m hlou0).2)
                                        have hHeV : (Iv.sub (Iv.neg (Iv.mul v0 lv0)) (Iv.mul ov0 lov0)).mem (binEntropy v0_r) :=
                                          Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hv0_m (ivLog_mem hv0_m hlv0).2))
                                            (Iv.mem_mul hov0_m (ivLog_mem hov0_m hlov0).2)
                                        have hc72 : (Iv.ofFrac 7 2).mem (7 / 2 : ℝ) := by simpa using Iv.mem_ofFrac (num := 7) (den := 2) (by omega)
                                        have hc74 : (Iv.ofFrac 7 4).mem (7 / 4 : ℝ) := by simpa using Iv.mem_ofFrac (num := 7) (den := 4) (by omega)
                                        have hc32 : (Iv.ofFrac 3 2).mem (3 / 2 : ℝ) := by simpa using Iv.mem_ofFrac (num := 3) (den := 2) (by omega)
                                        have hG2He_m : (Iv.add (Iv.sub (Iv.sub
                                            (Iv.add (Iv.mul (Iv.ofInt 3) lPab) (Iv.mul Iv.quarter lPaa))
                                            (Iv.mul u0 (Iv.mul (Iv.ofFrac 7 2) biv.lV2)))
                                            (Iv.mul v0 (Iv.mul (Iv.ofInt 3) biv.lW2)))
                                            (Iv.mul (Iv.add (Iv.sub (Iv.neg (Iv.mul u0 lu0)) (Iv.mul ou0 lou0))
                                              (Iv.sub (Iv.neg (Iv.mul v0 lv0)) (Iv.mul ov0 lov0))) Iv.half)).mem
                                            (G2PlusHe (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) x t0) := by
                                          unfold G2PlusHe
                                          have := Iv.mem_add (Iv.mem_sub (Iv.mem_sub
                                            (Iv.mem_add (Iv.mem_mul (by simpa using Iv.mem_ofInt 3) (ivLog_mem hPab_m hlPab).2)
                                              (Iv.mem_mul Iv.mem_quarter (ivLog_mem hPaa_m hlPaa).2))
                                            (Iv.mem_mul hu0_m (Iv.mem_mul hc72 hlV2_m)))
                                            (Iv.mem_mul hv0_m (Iv.mem_mul (by simpa using Iv.mem_ofInt 3) hlW2_m)))
                                            (Iv.mem_mul (Iv.mem_add hHeU hHeV) Iv.mem_half)
                                          convert this using 1; dsimp only [u0_r, v0_r]; ring
                                        set G2pIv := Iv.sub (Iv.add (Iv.sub
                                            (Iv.add (Iv.mul (Iv.ofInt 3) qAB) (Iv.mul Iv.quarter qAA))
                                            (Iv.mul (Iv.ofFrac 7 4) biv.lV2))
                                            (Iv.mul (Iv.ofFrac 3 2) biv.lW2))
                                            (Iv.mul (Iv.sub (Iv.sub (Iv.add lu0 lov0) lou0) lv0) Iv.quarter)
                                        have hG2p_m : G2pIv.mem
                                            (dG2PlusHe (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) x t0) := by
                                          unfold dG2PlusHe
                                          have := Iv.mem_sub (Iv.mem_add (Iv.mem_sub
                                            (Iv.mem_add (Iv.mem_mul (by simpa using Iv.mem_ofInt 3) (Iv.mem_divPos hdPab_m hPab_m hqAB).2)
                                              (Iv.mem_mul Iv.mem_quarter (Iv.mem_divPos hdPaa_m hPaa_m hqAA).2))
                                            (Iv.mem_mul hc74 hlV2_m))
                                            (Iv.mem_mul hc32 hlW2_m))
                                            (Iv.mem_mul (Iv.mem_sub (Iv.mem_sub
                                              (Iv.mem_add (ivLog_mem hu0_m hlu0).2 (ivLog_mem hov0_m hlov0).2)
                                              (ivLog_mem hou0_m hlou0).2) (ivLog_mem hv0_m hlv0).2) Iv.mem_quarter)
                                          convert this using 1; dsimp only [u0_r, v0_r]; ring
                                        unfold pool2Term BoxCert.toTrial
                                        have hquad := Iv.mem_mul (Iv.mem_mul (Iv.mem_mul hG2p_m hG2p_m) (Iv.mem_mul hx hy)) hinv4_m
                                        have hquad' : (Iv.mul (Iv.mul (Iv.mul G2pIv G2pIv) (Iv.mul xIv yIv)) biv.inv4cAA).mem
                                            ((dG2PlusHe (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) x t0) ^ 2 * (x * (1 - x)) /
                                              (4 * cAA (qS spec) (box.V2 : ℝ))) := by
                                          convert hquad using 1; ring
                                        exact Iv.mem_add hG2He_m hquad'
                      · cases hp2
                    · simp only [siv, mkSpecIv, hrs, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hp2 ⊢
                      injection hp2 with hp2; subst hp2; exact Iv.mem_zero
                  -- 4. Pools 3, 4S, 4N, 5
                  have hp3_m := evalUnisVal_sound hcS hx hy spec.unis box.V_unis biv.V_unis p3
                    (fun kc hkc => ⟨by have := (hv.hunis_valid kc hkc).1; omega, lt_of_le_of_lt (hv.hunis_valid kc hkc).2.2 hKmax_lt⟩)
                    hbiv.hVunis_len (fun p hp => ⟨(hbiv.hVunis_m p hp).2.1, (hbiv.hVunis_m p hp).2.2⟩) hp3
                  have hp4S_m := evalPool4Val_sound hcS hx hy spec.Si p4S
                    (fun kd hkd => lt_of_le_of_lt (hv.hSi_valid kd hkd).2.1 hKmax_lt) hp4S
                  have hp4N_m := evalPool4Val_sound hcN hx hy spec.N_pools p4N
                    (fun kd hkd => lt_of_le_of_lt (hv.hN_valid kd hkd).2.1 hKmax_lt) hp4N
                  obtain ⟨_, _, hsIv_m⟩ := tailSIv_mem (by dsimp only [siv, mkSpecIv]; have := hv.hMN_ge; omega) hx hsIv
                  have hp5_m : (Iv.neg (Iv.mul (Iv.mul xIv sIv) siv.tailCoeff)).mem
                      (pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x) := by
                    unfold pool5Term
                    have htc : siv.tailCoeff.mem ((1 - qN spec) * (spec.rho_tN : ℝ) * ((spec.M_N - 1 : ℕ) : ℝ)) := by
                      have := Iv.mem_mul hcN (Iv.mem_mul (Iv.mem_ofRat spec.rho_tN) (Iv.mem_ofNat (spec.M_N - 1)))
                      convert this using 1; ring
                    have hsIv_m' : sIv.mem (tailS spec.M_N x) := hsIv_m
                    have := Iv.mem_neg (Iv.mem_mul (Iv.mem_mul hx hsIv_m') htc)
                    convert this using 1; ring
                  unfold psiTilted
                  exact Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add
                    (Iv.mem_add (Iv.mem_add hbase_m hp1_m) hp2_m) hp3_m) hp4S_m) hp4N_m) hp5_m
  · cases h

private theorem evalUnisDual_sound {qS_val : ℝ} {cS : Iv} {xd yd : IvDual} {x : ℝ}
    (hcS : cS.mem (1 - qS_val)) (hxd : xd.encloses (fun t => t) x) (hyd : yd.encloses (fun t => 1 - t) x) :
    ∀ (us : List (Nat × Nat)) (vs : List ℚ) (vIvs : List (Iv × Iv)) (res : IvDual),
      (∀ kc ∈ us, 0 < kc.1 ∧ kc.1 < 8192) →
      vIvs.length = vs.length →
      (∀ p ∈ vs.zip vIvs, p.2.1.mem (p.1 : ℝ) ∧ p.2.2.mem (Real.log (p.1 : ℝ))) →
      evalUnisDual cS xd yd (us.map fun kc => (kc.1, Iv.ofFrac (kc.2 : Int) kc.1)) vIvs = some res →
      res.encloses (fun t => ((us.zip (vs.map fun q => (q : ℝ))).map fun p => pool3Term qS_val p.1.1 p.1.2 p.2 t).sum) x
  | [], [], [], res, _, _, _, h => by
    unfold evalUnisDual at h; injection h with hr; subst hr
    exact ⟨0, hasDerivAt_const x 0, Iv.mem_zero, Iv.mem_zero⟩
  | [], _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | [], [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _ :: _, _, _, _, _, h => by unfold evalUnisDual at h; cases h
  | _ :: _, [], [], _, _, _, _, h => by unfold evalUnisDual at h; cases h
  | _ :: _, [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | (kU, cU) :: us, v :: vs, (vIv, lvIv) :: vIvs, res, hbd, hlen, hvm, h => by
    simp only [List.map_cons] at h
    unfold evalUnisDual at h
    dsimp only at h
    have hk_pos : 0 < kU := (hbd (kU, cU) (List.mem_cons_self ..)).1
    have hk_lt : kU < 8192 := (hbd (kU, cU) (List.mem_cons_self ..)).2
    have hvh := hvm (v, (vIv, lvIv)) (List.mem_cons_self ..)
    set hD := IvDual.add yd (IvDual.scale vIv xd)
    set argD := IvDual.sub (IvDual.powNat hD kU)
      (IvDual.scale (Iv.mul (Iv.ofInt (kU : Int)) (Iv.mul cS vIv))
        (IvDual.mul xd (IvDual.powNat yd (kU - 1))))
    cases hlarg : IvDual.log argD with
    | none => rw [hlarg] at h; cases h
    | some larg =>
      cases hrest : evalUnisDual cS xd yd
          (us.map fun kc => (kc.1, Iv.ofFrac (kc.2 : Int) kc.1)) vIvs with
      | none => rw [hlarg, hrest] at h; cases h
      | some rest =>
        rw [hlarg, hrest] at h; injection h with hr; subst hr
        have hh_e : hD.encloses (fun t => 1 - t + (v : ℝ) * t) x :=
          IvDual.encloses_add hyd (IvDual.encloses_scale hvh.1 hxd)
        have harg_e : argD.encloses
            (fun t => (1 - t + (v : ℝ) * t) ^ kU - (kU : ℝ) * (1 - qS_val) * (v : ℝ) * t * (1 - t) ^ (kU - 1)) x := by
          have h1 := IvDual.encloses_powNat hk_lt hh_e
          have h2 := IvDual.encloses_scale (Iv.mem_mul (Iv.mem_ofNat kU) (Iv.mem_mul hcS hvh.1))
            (IvDual.encloses_mul hxd (IvDual.encloses_powNat (n := kU - 1) (by omega) hyd))
          have hsub := IvDual.encloses_sub h1 h2
          convert hsub using 1; funext t; ring
        have hlarg_e := (IvDual.encloses_log harg_e hlarg).2
        have hterm_e : (IvDual.scale (Iv.ofFrac (cU : Int) kU)
            (IvDual.sub larg (IvDual.scale (Iv.mul (Iv.ofInt (kU : Int)) lvIv) xd))).encloses
            (fun t => pool3Term qS_val kU cU (v : ℝ) t) x := by
          have hdens : (Iv.ofFrac (cU : Int) kU).mem ((cU : ℝ) / (kU : ℝ)) := by
            simpa using Iv.mem_ofFrac (num := (cU : Int)) hk_pos
          have hsub := IvDual.encloses_sub hlarg_e
            (IvDual.encloses_scale (Iv.mem_mul (Iv.mem_ofNat kU) hvh.2) hxd)
          have hsc := IvDual.encloses_scale hdens hsub
          convert hsc using 1; funext t; unfold pool3Term; ring
        have ih := evalUnisDual_sound hcS hxd hyd us vs vIvs rest
          (fun kc hkc => hbd kc (List.mem_cons_of_mem _ hkc))
          (by simp at hlen; exact hlen)
          (fun p hp => hvm p (List.mem_cons_of_mem _ hp)) hrest
        simpa only [List.map_cons, List.zip_cons_cons, List.sum_cons] using IvDual.encloses_add hterm_e ih

private theorem evalPool4Dual_sound {q_val : ℝ} {cQ : Iv} {xd yd : IvDual} {x : ℝ}
    (hcQ : cQ.mem (1 - q_val)) (hxd : xd.encloses (fun t => t) x) (hyd : yd.encloses (fun t => 1 - t) x) :
    ∀ (ps : List (Nat × ℚ)) (res : IvDual),
      (∀ kd ∈ ps, kd.1 < 8192) →
      evalPool4Dual cQ xd yd (ps.map fun kd => (kd.1, Iv.ofRat kd.2)) = some res →
      res.encloses (fun t => (ps.map fun kd => pool4Term q_val kd.1 (kd.2 : ℝ) t).sum) x
  | [], res, _, h => by
    unfold evalPool4Dual at h; injection h with hr; subst hr
    exact ⟨0, hasDerivAt_const x 0, Iv.mem_zero, Iv.mem_zero⟩
  | (k, d) :: ps, res, hbd, h => by
    simp only [List.map_cons] at h
    unfold evalPool4Dual at h
    dsimp only at h
    have hk_lt : k < 8192 := hbd (k, d) (List.mem_cons_self ..)
    set argD := if k == 1 then IvDual.sub (IvDual.const Iv.one) (IvDual.scale cQ xd)
      else IvDual.sub (IvDual.const Iv.one)
        (IvDual.scale (Iv.mul (Iv.ofInt (k : Int)) cQ) (IvDual.mul xd (IvDual.powNat yd (k - 1))))
    cases hlarg : IvDual.log argD with
    | none => rw [hlarg] at h; cases h
    | some larg =>
      cases hrest : evalPool4Dual cQ xd yd (ps.map fun kd => (kd.1, Iv.ofRat kd.2)) with
      | none => rw [hlarg, hrest] at h; cases h
      | some rest =>
        rw [hlarg, hrest] at h; injection h with hr; subst hr
        have harg_e : argD.encloses (fun t => 1 - (1 - q_val) * (k : ℝ) * t * (1 - t) ^ (k - 1)) x := by
          dsimp only [argD]
          by_cases hk1 : k = 1
          · subst hk1; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
            have := IvDual.encloses_sub (IvDual.encloses_const Iv.mem_one) (IvDual.encloses_scale hcQ hxd)
            convert this using 1
          · have hbf : (k == 1) = false := beq_false_of_ne hk1
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have := IvDual.encloses_sub (IvDual.encloses_const Iv.mem_one)
              (IvDual.encloses_scale (Iv.mem_mul (Iv.mem_ofNat k) hcQ)
                (IvDual.encloses_mul hxd (IvDual.encloses_powNat (n := k - 1) (by omega) hyd)))
            convert this using 1; funext t; ring
        have hlarg_e := (IvDual.encloses_log harg_e hlarg).2
        have hterm_e : (IvDual.scale (Iv.ofRat d) larg).encloses (fun t => pool4Term q_val k (d : ℝ) t) x :=
          IvDual.encloses_scale (Iv.mem_ofRat d) hlarg_e
        have ih := evalPool4Dual_sound hcQ hxd hyd ps rest
          (fun kd hkd => hbd kd (List.mem_cons_of_mem _ hkd)) hrest
        simpa only [List.map_cons, List.sum_cons] using IvDual.encloses_add hterm_e ih

private theorem evalPsiDual_sound {spec : LayoutSpec} {qSIv qNIv xIv : Iv}
    {box : BoxCert} {biv : BoxIv} {res : IvDual} {x : ℝ}
    (hv : LayoutValid spec) (hKmax_lt : spec.K_max < 8192)
    (hqS : qSIv.mem (qS spec)) (hqN : qNIv.mem (qN spec))
    (hbiv : BoxIvValid spec box biv) (hVlen : box.V_unis.length = spec.unis.length)
    (hx : xIv.mem x)
    (h : evalPsiDual (mkSpecIv spec qSIv qNIv) biv xIv = some res) :
    TrialValid spec box.toTrial x ∧ res.encloses (psiTilted spec box.toTrial) x := by
  unfold evalPsiDual at h
  dsimp only at h
  split at h
  · rename_i hxy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
    set siv := mkSpecIv spec qSIv qNIv
    set xd : IvDual := ⟨xIv, Iv.one⟩
    set yd : IvDual := ⟨Iv.sub Iv.one xIv, Iv.neg Iv.one⟩
    have hS := dyadicScale_pos
    have hx0 : 0 < x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hxy.1) hS) hx.1
    have hy : yd.v.mem (1 - x) := Iv.mem_sub Iv.mem_one hx
    have h1mx : 0 < 1 - x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hxy.2) hS) hy.1
    have hx1 : x < 1 := by linarith
    have hxd : xd.encloses (fun t => t) x := IvDual.encloses_id hx
    have hyd : yd.encloses (fun t => 1 - t) x := IvDual.encloses_one_sub_id hx
    have hcS : siv.cS.mem (1 - qS spec) := Iv.mem_sub Iv.mem_one hqS
    have hcN : siv.cN.mem (1 - qN spec) := Iv.mem_sub Iv.mem_one hqN
    cases hbase : (if siv.use_rs then some ⟨Iv.zero, Iv.zero⟩ else IvDual.entropy xd) with
    | none => rw [hbase] at h; cases h
    | some base =>
      cases hp1 : (match IvDual.log (IvDual.add yd (IvDual.scale (Iv.mul siv.qS biv.V1) xd)),
            IvDual.log (IvDual.add yd (IvDual.scale biv.V1 xd)) with
        | some la1, some la2 =>
          some (IvDual.sub (IvDual.add (IvDual.scale siv.rho1 la1) (IvDual.scale siv.omRho1 la2))
            (IvDual.scale biv.lV1 xd))
        | _, _ => none) with
      | none => rw [hbase, hp1] at h; cases h
      | some p1 =>
        cases hp2 : (if !siv.use_rs then some ⟨Iv.zero, Iv.zero⟩
          else
            let halfT0 := IvDual.scale (Iv.mul biv.lam0 Iv.half) (IvDual.mul xd yd)
            let u0 := IvDual.add xd halfT0
            let v0 := IvDual.sub xd halfT0
            let ou0 := IvDual.sub (IvDual.const Iv.one) u0
            let ov0 := IvDual.sub (IvDual.const Iv.one) v0
            if decide (0 < u0.v.lo) && decide (0 < ou0.v.lo) && decide (0 < v0.v.lo) && decide (0 < ov0.v.lo) then
              let Pab := IvDual.add (IvDual.add (IvDual.mul ou0 ov0) (IvDual.scale biv.qSV2 (IvDual.mul u0 ov0)))
                (IvDual.add (IvDual.scale biv.qSW2 (IvDual.mul ou0 v0)) (IvDual.scale biv.V2W2 (IvDual.mul u0 v0)))
              let dPab := IvDual.scale Iv.half (IvDual.sub
                (IvDual.add (IvDual.scale (Iv.sub biv.qSV2 Iv.one) ov0) (IvDual.scale (Iv.sub biv.V2W2 biv.qSW2) v0))
                (IvDual.add (IvDual.scale (Iv.sub biv.qSW2 Iv.one) ou0) (IvDual.scale (Iv.sub biv.V2W2 biv.qSV2) u0)))
              let twoQSV2 := Iv.mul (Iv.ofInt 2) biv.qSV2
              let Paa := IvDual.add (IvDual.add (IvDual.mul ou0 ou0) (IvDual.scale twoQSV2 (IvDual.mul u0 ou0)))
                (IvDual.scale biv.V2sq (IvDual.mul u0 u0))
              let dPaa := IvDual.add (IvDual.scale (Iv.sub biv.qSV2 Iv.one) ou0)
                (IvDual.scale (Iv.sub biv.V2sq biv.qSV2) u0)
              match IvDual.log Pab, IvDual.log Paa,
                    IvDual.log u0, IvDual.log ou0, IvDual.log v0, IvDual.log ov0,
                    IvDual.entropy u0, IvDual.entropy v0,
                    IvDual.divPos dPab Pab, IvDual.divPos dPaa Paa with
              | some lPab, some lPaa, some lu0, some lou0, some lv0, some lov0,
                some eu0, some ev0, some qAB, some qAA =>
                let c72 := Iv.ofFrac 7 2
                let c74 := Iv.ofFrac 7 4
                let c32 := Iv.ofFrac 3 2
                let G2He := IvDual.add (IvDual.sub (IvDual.sub
                  (IvDual.add (IvDual.scale (Iv.ofInt 3) lPab) (IvDual.scale Iv.quarter lPaa))
                  (IvDual.scale (Iv.mul c72 biv.lV2) u0))
                  (IvDual.scale (Iv.mul (Iv.ofInt 3) biv.lW2) v0))
                  (IvDual.scale Iv.half (IvDual.add eu0 ev0))
                let G2p := IvDual.sub (IvDual.add (IvDual.sub
                  (IvDual.add (IvDual.scale (Iv.ofInt 3) qAB) (IvDual.scale Iv.quarter qAA))
                  (IvDual.const (Iv.mul c74 biv.lV2)))
                  (IvDual.const (Iv.mul c32 biv.lW2)))
                  (IvDual.scale Iv.quarter (IvDual.sub (IvDual.sub (IvDual.add lu0 lov0) lou0) lv0))
                some (IvDual.add G2He (IvDual.scale biv.inv4cAA
                  (IvDual.mul (IvDual.mul G2p G2p) (IvDual.mul xd yd))))
              | _, _, _, _, _, _, _, _, _, _ => none
            else none) with
        | none => rw [hbase, hp1, hp2] at h; cases h
        | some p2 =>
          cases hp3 : evalUnisDual siv.cS xd yd siv.unis biv.V_unis with
          | none => rw [hbase, hp1, hp2, hp3] at h; cases h
          | some p3 =>
            cases hp4S : evalPool4Dual siv.cS xd yd siv.Si with
            | none => rw [hbase, hp1, hp2, hp3, hp4S] at h; cases h
            | some p4S =>
              cases hp4N : evalPool4Dual siv.cN xd yd siv.N_pools with
              | none => rw [hbase, hp1, hp2, hp3, hp4S, hp4N] at h; cases h
              | some p4N =>
                cases hsIv : tailSIv xIv siv.M_N with
                | none => rw [hbase, hp1, hp2, hp3, hp4S, hp4N, hsIv] at h; cases h
                | some sIv =>
                  rw [hbase, hp1, hp2, hp3, hp4S, hp4N, hsIv] at h
                  injection h with hres; subst hres
                  -- 1. Base
                  have hbase_e : base.encloses (fun t => if spec.use_rs then 0 else binEntropy t) x := by
                    by_cases hrs : spec.use_rs = true
                    · simp only [siv, mkSpecIv, hrs, ↓reduceIte] at hbase ⊢
                      injection hbase with hb; subst hb
                      exact ⟨0, hasDerivAt_const x 0, Iv.mem_zero, Iv.mem_zero⟩
                    · simp only [siv, mkSpecIv, hrs, Bool.false_eq_true, ↓reduceIte] at hbase ⊢
                      exact (IvDual.encloses_entropy hxd hbase).2.2
                  -- 2. Pool 1
                  have hp1_e : p1.encloses (fun t => pool1Term (qS spec) (spec.rho1 : ℝ) box.toTrial.V1 t) x := by
                    cases hla1 : IvDual.log (IvDual.add yd (IvDual.scale (Iv.mul siv.qS biv.V1) xd)) with
                    | none => rw [hla1] at hp1; cases hp1
                    | some la1 =>
                      cases hla2 : IvDual.log (IvDual.add yd (IvDual.scale biv.V1 xd)) with
                      | none => rw [hla1, hla2] at hp1; cases hp1
                      | some la2 =>
                        rw [hla1, hla2] at hp1; injection hp1 with hp1; subst hp1
                        have ha1 := IvDual.encloses_add hyd (IvDual.encloses_scale (Iv.mem_mul hqS hbiv.hV1_m) hxd)
                        have ha2 := IvDual.encloses_add hyd (IvDual.encloses_scale hbiv.hV1_m hxd)
                        have h1 := (IvDual.encloses_log ha1 hla1).2
                        have h2 := (IvDual.encloses_log ha2 hla2).2
                        have hcomb := IvDual.encloses_sub
                          (IvDual.encloses_add (IvDual.encloses_scale (Iv.mem_ofRat spec.rho1) h1)
                            (IvDual.encloses_scale (Iv.mem_sub Iv.mem_one (Iv.mem_ofRat spec.rho1)) h2))
                          (IvDual.encloses_scale hbiv.hlV1_m hxd)
                        convert hcomb using 1; funext t; unfold pool1Term BoxCert.toTrial; ring
                  -- 3. Pool 2 + RS `TrialValid` conditions!
                  have hp2_all : (spec.use_rs = true →
                      qS spec ≤ box.toTrial.V2 ∧ qS spec ≤ box.toTrial.W2 ∧
                      0 < cAA (qS spec) box.toTrial.V2 ∧
                      let half_t0 := x * box.toTrial.lam0 * (1 - x) / 2
                      0 < x + half_t0 ∧ x + half_t0 < 1 ∧ 0 < x - half_t0 ∧ x - half_t0 < 1) ∧
                      p2.encloses (fun t => if spec.use_rs then
                        pool2Term (qS spec) box.toTrial.V2 box.toTrial.W2 box.toTrial.lam0 t else 0) x := by
                    by_cases hrs : spec.use_rs = true
                    · simp only [siv, mkSpecIv, hrs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp2 ⊢
                      obtain ⟨hV2_ge, hW2_ge, hcAA_pos, hV2_m, hW2_m, hlam_m, hlV2_m, hlW2_m,
                        hinv4_m, hqSV2_m, hqSW2_m, hV2W2_m, hV2sq_m⟩ := hbiv.hrs hrs
                      split at hp2
                      · rename_i huv_pos
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at huv_pos
                        let f_ht0 : ℝ → ℝ := fun t => t * (box.lam0 : ℝ) * (1 - t) / 2
                        let f_u0 : ℝ → ℝ := fun t => t + f_ht0 t
                        let f_v0 : ℝ → ℝ := fun t => t - f_ht0 t
                        let f_ou0 : ℝ → ℝ := fun t => 1 - f_u0 t
                        let f_ov0 : ℝ → ℝ := fun t => 1 - f_v0 t
                        set halfT0 := IvDual.scale (Iv.mul biv.lam0 Iv.half) (IvDual.mul xd yd)
                        set u0 := IvDual.add xd halfT0
                        set v0 := IvDual.sub xd halfT0
                        set ou0 := IvDual.sub (IvDual.const Iv.one) u0
                        set ov0 := IvDual.sub (IvDual.const Iv.one) v0
                        have hht0_e : halfT0.encloses f_ht0 x := by
                          have := IvDual.encloses_scale (Iv.mem_mul hlam_m Iv.mem_half) (IvDual.encloses_mul hxd hyd)
                          convert this using 1; funext t; dsimp only [f_ht0]; ring
                        have hu0_e : u0.encloses f_u0 x := IvDual.encloses_add hxd hht0_e
                        have hv0_e : v0.encloses f_v0 x := IvDual.encloses_sub hxd hht0_e
                        have hou0_e : ou0.encloses f_ou0 x := IvDual.encloses_sub (IvDual.encloses_const Iv.mem_one) hu0_e
                        have hov0_e : ov0.encloses f_ov0 x := IvDual.encloses_sub (IvDual.encloses_const Iv.mem_one) hv0_e
                        have ⟨_, _, hu0_vm, _⟩ := hu0_e
                        have ⟨_, _, hou0_vm, _⟩ := hou0_e
                        have ⟨_, _, hv0_vm, _⟩ := hv0_e
                        have ⟨_, _, hov0_vm, _⟩ := hov0_e
                        have hu0_pos : 0 < f_u0 x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr huv_pos.1.1.1) hS) hu0_vm.1
                        have hou0_pos : 0 < 1 - f_u0 x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr huv_pos.1.1.2) hS) hou0_vm.1
                        have hv0_pos : 0 < f_v0 x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr huv_pos.1.2) hS) hv0_vm.1
                        have hov0_pos : 0 < 1 - f_v0 x := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr huv_pos.2) hS) hov0_vm.1
                        set Pab := IvDual.add (IvDual.add (IvDual.mul ou0 ov0) (IvDual.scale biv.qSV2 (IvDual.mul u0 ov0)))
                          (IvDual.add (IvDual.scale biv.qSW2 (IvDual.mul ou0 v0)) (IvDual.scale biv.V2W2 (IvDual.mul u0 v0)))
                        set dPab := IvDual.scale Iv.half (IvDual.sub
                          (IvDual.add (IvDual.scale (Iv.sub biv.qSV2 Iv.one) ov0) (IvDual.scale (Iv.sub biv.V2W2 biv.qSW2) v0))
                          (IvDual.add (IvDual.scale (Iv.sub biv.qSW2 Iv.one) ou0) (IvDual.scale (Iv.sub biv.V2W2 biv.qSV2) u0)))
                        set Paa := IvDual.add (IvDual.add (IvDual.mul ou0 ou0)
                          (IvDual.scale (Iv.mul (Iv.ofInt 2) biv.qSV2) (IvDual.mul u0 ou0)))
                          (IvDual.scale biv.V2sq (IvDual.mul u0 u0))
                        set dPaa := IvDual.add (IvDual.scale (Iv.sub biv.qSV2 Iv.one) ou0)
                          (IvDual.scale (Iv.sub biv.V2sq biv.qSV2) u0)
                        have hPab_e : Pab.encloses (fun t => pAB (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) (f_u0 t) (f_v0 t)) x := by
                          have := IvDual.encloses_add
                            (IvDual.encloses_add (IvDual.encloses_mul hou0_e hov0_e)
                              (IvDual.encloses_scale hqSV2_m (IvDual.encloses_mul hu0_e hov0_e)))
                            (IvDual.encloses_add (IvDual.encloses_scale hqSW2_m (IvDual.encloses_mul hou0_e hv0_e))
                              (IvDual.encloses_scale hV2W2_m (IvDual.encloses_mul hu0_e hv0_e)))
                          convert this using 1; funext t; unfold pAB; dsimp only [f_ou0, f_ov0]; ring
                        have hdPab_e : dPab.encloses (fun t => dPABdt (qS spec) (box.V2 : ℝ) (box.W2 : ℝ) (f_u0 t) (f_v0 t)) x := by
                          have := IvDual.encloses_scale Iv.mem_half (IvDual.encloses_sub
                            (IvDual.encloses_add (IvDual.encloses_scale (Iv.mem_sub hqSV2_m Iv.mem_one) hov0_e)
                              (IvDual.encloses_scale (Iv.mem_sub hV2W2_m hqSW2_m) hv0_e))
                            (IvDual.encloses_add (IvDual.encloses_scale (Iv.mem_sub hqSW2_m Iv.mem_one) hou0_e)
                              (IvDual.encloses_scale (Iv.mem_sub hV2W2_m hqSV2_m) hu0_e)))
                          convert this using 1; funext t; unfold dPABdt; dsimp only [f_ou0, f_ov0]; ring
                        have hPaa_e : Paa.encloses (fun t => pAA (qS spec) (box.V2 : ℝ) (f_u0 t)) x := by
                          have := IvDual.encloses_add
                            (IvDual.encloses_add (IvDual.encloses_mul hou0_e hou0_e)
                              (IvDual.encloses_scale (Iv.mem_mul (by simpa using Iv.mem_ofInt 2) hqSV2_m)
                                (IvDual.encloses_mul hu0_e hou0_e)))
                            (IvDual.encloses_scale hV2sq_m (IvDual.encloses_mul hu0_e hu0_e))
                          convert this using 1; funext t; unfold pAA; dsimp only [f_ou0]; ring
                        have hdPaa_e : dPaa.encloses (fun t => dPAAdt (qS spec) (box.V2 : ℝ) (f_u0 t)) x := by
                          have := IvDual.encloses_add
                            (IvDual.encloses_scale (Iv.mem_sub hqSV2_m Iv.mem_one) hou0_e)
                            (IvDual.encloses_scale (Iv.mem_sub hV2sq_m hqSV2_m) hu0_e)
                          convert this using 1; funext t; unfold dPAAdt; dsimp only [f_ou0]; ring
                        cases hlPab : IvDual.log Pab with
                        | none => rw [hlPab] at hp2; cases hp2
                        | some lPab =>
                          cases hlPaa : IvDual.log Paa with
                          | none => rw [hlPab, hlPaa] at hp2; cases hp2
                          | some lPaa =>
                            cases hlu0 : IvDual.log u0 with
                            | none => rw [hlPab, hlPaa, hlu0] at hp2; cases hp2
                            | some lu0 =>
                              cases hlou0 : IvDual.log ou0 with
                              | none => rw [hlPab, hlPaa, hlu0, hlou0] at hp2; cases hp2
                              | some lou0 =>
                                cases hlv0 : IvDual.log v0 with
                                | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0] at hp2; cases hp2
                                | some lv0 =>
                                  cases hlov0 : IvDual.log ov0 with
                                  | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0] at hp2; cases hp2
                                  | some lov0 =>
                                    cases heu0 : IvDual.entropy u0 with
                                    | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, heu0] at hp2; cases hp2
                                    | some eu0 =>
                                      cases hev0 : IvDual.entropy v0 with
                                      | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, heu0, hev0] at hp2; cases hp2
                                      | some ev0 =>
                                        cases hqAB : IvDual.divPos dPab Pab with
                                        | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, heu0, hev0, hqAB] at hp2; cases hp2
                                        | some qAB =>
                                          cases hqAA : IvDual.divPos dPaa Paa with
                                          | none => rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, heu0, hev0, hqAB, hqAA] at hp2; cases hp2
                                          | some qAA =>
                                            rw [hlPab, hlPaa, hlu0, hlou0, hlv0, hlov0, heu0, hev0, hqAB, hqAA] at hp2
                                            injection hp2 with hp2; subst hp2
                                            have hc72 : (Iv.ofFrac 7 2).mem (7 / 2 : ℝ) := by simpa using Iv.mem_ofFrac (num := 7) (den := 2) (by omega)
                                            have hc74 : (Iv.ofFrac 7 4).mem (7 / 4 : ℝ) := by simpa using Iv.mem_ofFrac (num := 7) (den := 4) (by omega)
                                            have hc32 : (Iv.ofFrac 3 2).mem (3 / 2 : ℝ) := by simpa using Iv.mem_ofFrac (num := 3) (den := 2) (by omega)
                                            have hG2He_e := IvDual.encloses_add
                                              (IvDual.encloses_sub
                                                (IvDual.encloses_sub
                                                  (IvDual.encloses_add
                                                    (IvDual.encloses_scale (by simpa using Iv.mem_ofInt 3) (IvDual.encloses_log hPab_e hlPab).2)
                                                    (IvDual.encloses_scale Iv.mem_quarter (IvDual.encloses_log hPaa_e hlPaa).2))
                                                  (IvDual.encloses_scale (Iv.mem_mul hc72 hlV2_m) hu0_e))
                                                (IvDual.encloses_scale (Iv.mem_mul (by simpa using Iv.mem_ofInt 3) hlW2_m) hv0_e))
                                              (IvDual.encloses_scale Iv.mem_half
                                                (IvDual.encloses_add (IvDual.encloses_entropy hu0_e heu0).2.2
                                                  (IvDual.encloses_entropy hv0_e hev0).2.2))
                                            have hG2p_e := IvDual.encloses_sub
                                              (IvDual.encloses_add
                                                (IvDual.encloses_sub
                                                  (IvDual.encloses_add
                                                    (IvDual.encloses_scale (by simpa using Iv.mem_ofInt 3) (IvDual.encloses_divPos hdPab_e hPab_e hqAB).2)
                                                    (IvDual.encloses_scale Iv.mem_quarter (IvDual.encloses_divPos hdPaa_e hPaa_e hqAA).2))
                                                  (IvDual.encloses_const (Iv.mem_mul hc74 hlV2_m)))
                                                (IvDual.encloses_const (Iv.mem_mul hc32 hlW2_m)))
                                              (IvDual.encloses_scale Iv.mem_quarter
                                                (IvDual.encloses_sub
                                                  (IvDual.encloses_sub
                                                    (IvDual.encloses_add (IvDual.encloses_log hu0_e hlu0).2
                                                      (IvDual.encloses_log hov0_e hlov0).2)
                                                    (IvDual.encloses_log hou0_e hlou0).2)
                                                  (IvDual.encloses_log hv0_e hlv0).2))
                                            have htot_p2 := IvDual.encloses_add hG2He_e
                                              (IvDual.encloses_scale hinv4_m
                                                (IvDual.encloses_mul (IvDual.encloses_mul hG2p_e hG2p_e)
                                                  (IvDual.encloses_mul hxd hyd)))
                                            refine ⟨fun _ => ⟨hV2_ge, hW2_ge, hcAA_pos, hu0_pos, by dsimp only [BoxCert.toTrial, f_u0, f_ht0] at hou0_pos ⊢; linarith, hv0_pos, by dsimp only [BoxCert.toTrial, f_v0, f_ht0] at hov0_pos ⊢; linarith⟩, ?_⟩
                                            convert htot_p2 using 1
                                            funext t; unfold pool2Term G2PlusHe dG2PlusHe BoxCert.toTrial
                                            dsimp only [f_u0, f_v0, f_ou0, f_ov0, f_ht0]; ring
                      · cases hp2
                    · simp only [siv, mkSpecIv, hrs, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hp2 ⊢
                      injection hp2 with hp2; subst hp2
                      exact ⟨fun hcontra => hcontra.elim, ⟨0, hasDerivAt_const x 0, Iv.mem_zero, Iv.mem_zero⟩⟩
                  -- 4. Pools 3, 4S, 4N, 5
                  have hp3_e := evalUnisDual_sound hcS hxd hyd spec.unis box.V_unis biv.V_unis p3
                    (fun kc hkc => ⟨by have := (hv.hunis_valid kc hkc).1; omega, lt_of_le_of_lt (hv.hunis_valid kc hkc).2.2 hKmax_lt⟩)
                    hbiv.hVunis_len (fun p hp => ⟨(hbiv.hVunis_m p hp).2.1, (hbiv.hVunis_m p hp).2.2⟩) hp3
                  have hp4S_e := evalPool4Dual_sound hcS hxd hyd spec.Si p4S
                    (fun kd hkd => lt_of_le_of_lt (hv.hSi_valid kd hkd).2.1 hKmax_lt) hp4S
                  have hp4N_e := evalPool4Dual_sound hcN hxd hyd spec.N_pools p4N
                    (fun kd hkd => lt_of_le_of_lt (hv.hN_valid kd hkd).2.1 hKmax_lt) hp4N
                  obtain ⟨_, _, hsIv_m⟩ := tailSIv_mem (by dsimp only [siv, mkSpecIv]; have := hv.hMN_ge; omega) hx hsIv
                  have hxSd_e : (IvDual.mk (Iv.mul xIv sIv) (Iv.sub sIv (Iv.powNat yd.v (siv.M_N - 2)))).encloses
                      (fun t => t * tailS spec.M_N t) x :=
                    ⟨tailS spec.M_N x - (1 - x) ^ (spec.M_N - 2),
                     hasDerivAt_mul_tailS (by have := hv.hMN_ge; omega) hx0,
                     Iv.mem_mul hx hsIv_m,
                     Iv.mem_sub hsIv_m (Iv.mem_powNat (by dsimp only [siv, mkSpecIv]; have := hv.hMN_lt_Kmax; omega) hy)⟩
                  have htc : siv.tailCoeff.mem ((1 - qN spec) * (spec.rho_tN : ℝ) * ((spec.M_N - 1 : ℕ) : ℝ)) := by
                    have := Iv.mem_mul hcN (Iv.mem_mul (Iv.mem_ofRat spec.rho_tN) (Iv.mem_ofNat (spec.M_N - 1)))
                    convert this using 1; ring
                  have hp5_e : (IvDual.neg (IvDual.scale siv.tailCoeff
                      ⟨Iv.mul xIv sIv, Iv.sub sIv (Iv.powNat yd.v (siv.M_N - 2))⟩)).encloses
                      (fun t => pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) t) x := by
                    have := IvDual.encloses_neg (IvDual.encloses_scale htc hxSd_e)
                    convert this using 1
                  -- Assemble `TrialValid` and total `encloses`!
                  have hVunis_pos : ∀ v ∈ box.toTrial.V_unis, 0 < v := by
                    intro v hv_mem
                    obtain ⟨q, hq_mem, rfl⟩ : ∃ q ∈ box.V_unis, (q : ℝ) = v := by
                      simpa [BoxCert.toTrial, eq_comm] using hv_mem
                    obtain ⟨idx, hidx_lt, hq_eq⟩ := List.getElem_of_mem hq_mem
                    have hzip_mem : (box.V_unis[idx], biv.V_unis[idx]'(by rw [hbiv.hVunis_len]; exact hidx_lt)) ∈ box.V_unis.zip biv.V_unis := by
                      rw [List.mem_iff_getElem]
                      exact ⟨idx, by simp [hbiv.hVunis_len, hidx_lt], by simp⟩
                    have := (hbiv.hVunis_m _ hzip_mem).1
                    rwa [hq_eq] at this
                  refine ⟨⟨hx0, hx1, hbiv.hV1_pos, by simp [BoxCert.toTrial, hVlen], hVunis_pos, hp2_all.1⟩, ?_⟩
                  have htot := IvDual.encloses_add (IvDual.encloses_add (IvDual.encloses_add
                    (IvDual.encloses_add (IvDual.encloses_add (IvDual.encloses_add hbase_e hp1_e)
                      hp2_all.2) hp3_e) hp4S_e) hp4N_e) hp5_e
                  convert htot using 1
  · cases h

/-- Centered Mean Value Theorem bound on `[a, b]` around midpoint `xm = (a + b) / 2`. -/
private theorem centered_mvt_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b, ∃ f' : ℝ, HasDerivAt f f' t ∧ |f'| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x ≤ f ((a + b) / 2) + ((b - a) / 2) * M := by
  set xm := (a + b) / 2
  have hxm_mem : xm ∈ Set.Icc a b := ⟨by dsimp only [xm]; linarith, by dsimp only [xm]; linarith⟩
  have hdist : |x - xm| ≤ (b - a) / 2 := by
    rw [abs_le]; dsimp only [xm]; constructor <;> linarith [hx.1, hx.2]
  by_cases hxeq : x = xm
  · subst hxeq
    have : 0 ≤ (b - a) / 2 * M := mul_nonneg (by linarith) hM
    linarith
  · have hlt_or : x < xm ∨ xm < x := lt_or_gt_of_ne hxeq
    have hdiff_le : |f x - f xm| ≤ M * |x - xm| := by
      rcases hlt_or with hlt | hlt
      · have hsub : Set.Icc x xm ⊆ Set.Icc a b := fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hxm_mem.2⟩
        have hcont : ContinuousOn f (Set.Icc x xm) := fun t ht =>
          let ⟨_, hd, _⟩ := hderiv t (hsub ht); hd.continuousAt.continuousWithinAt
        have hdiff_o : ∀ t ∈ Set.Ioo x xm, DifferentiableAt ℝ f t := fun t ht =>
          let ⟨_, hd, _⟩ := hderiv t (hsub ⟨ht.1.le, ht.2.le⟩); hd.differentiableAt
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont (fun t ht => (hdiff_o t ht).differentiableWithinAt)
        obtain ⟨f', hf', hfb⟩ := hderiv c (hsub ⟨hc.1.le, hc.2.le⟩)
        rw [hf'.deriv] at hslope
        have hxm_x : 0 < xm - x := by linarith
        have heq : f xm - f x = f' * (xm - x) := ((eq_div_iff hxm_x.ne').mp hslope).symm
        calc |f x - f xm| = |-(f xm - f x)| := by ring_nf
          _ = |f xm - f x| := abs_neg _
          _ = |f'| * |xm - x| := by rw [heq, abs_mul]
          _ = |f'| * |x - xm| := by rw [abs_sub_comm]
          _ ≤ M * |x - xm| := mul_le_mul_of_nonneg_right hfb (abs_nonneg _)
      · have hsub : Set.Icc xm x ⊆ Set.Icc a b := fun t ht => ⟨le_trans hxm_mem.1 ht.1, le_trans ht.2 hx.2⟩
        have hcont : ContinuousOn f (Set.Icc xm x) := fun t ht =>
          let ⟨_, hd, _⟩ := hderiv t (hsub ht); hd.continuousAt.continuousWithinAt
        have hdiff_o : ∀ t ∈ Set.Ioo xm x, DifferentiableAt ℝ f t := fun t ht =>
          let ⟨_, hd, _⟩ := hderiv t (hsub ⟨ht.1.le, ht.2.le⟩); hd.differentiableAt
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont (fun t ht => (hdiff_o t ht).differentiableWithinAt)
        obtain ⟨f', hf', hfb⟩ := hderiv c (hsub ⟨hc.1.le, hc.2.le⟩)
        rw [hf'.deriv] at hslope
        have hx_xm : 0 < x - xm := by linarith
        have heq : f x - f xm = f' * (x - xm) := ((eq_div_iff hx_xm.ne').mp hslope).symm
        calc |f x - f xm| = |f'| * |x - xm| := by rw [heq, abs_mul]
          _ ≤ M * |x - xm| := mul_le_mul_of_nonneg_right hfb (abs_nonneg _)
    have h1 : f x - f xm ≤ M * |x - xm| := le_trans (le_abs_self _) hdiff_le
    have h2 : M * |x - xm| ≤ M * ((b - a) / 2) := mul_le_mul_of_nonneg_left hdist hM
    linarith

/-! ### Soundness of `checkBox`, `checkBoxes`, `checkR1`, `checkR3`, `checkLayoutValid` -/

theorem checkBox_sound {spec : LayoutSpec} {qSIv qNIv : Iv} {box : BoxCert}
    (hv : LayoutValid spec) (hKmax_lt : spec.K_max < 8192)
    (hqS : qSIv.mem (qS spec)) (hqN : qNIv.mem (qN spec))
    (h : checkBox (mkSpecIv spec qSIv qNIv) box = true) :
    box.xL < box.xR ∧
    ∀ x ∈ Set.Icc (box.xL : ℝ) (box.xR : ℝ),
      TrialValid spec box.toTrial x ∧ psiTilted spec box.toTrial x ≤ -(1 / (dyadicScale : ℝ)) := by
  unfold checkBox at h
  dsimp only at h
  split at h
  · rename_i hbox_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, mkSpecIv, List.length_map] at hbox_ok
    split at h
    · rename_i hiv_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
      cases hbiv : mkBoxIv (mkSpecIv spec qSIv qNIv) box with
      | none => rw [hbiv] at h; cases h
      | some biv =>
        rw [hbiv] at h; dsimp only at h
        set XM := Iv.ofFrac (box.xL.num * (box.xR.den : Int) + box.xR.num * (box.xL.den : Int))
          (2 * box.xL.den * box.xR.den)
        set HW := Iv.ofFrac (box.xR.num * (box.xL.den : Int) - box.xL.num * (box.xR.den : Int))
          (2 * box.xL.den * box.xR.den)
        cases hval : evalPsiVal (mkSpecIv spec qSIv qNIv) biv XM with
        | none => rw [hval] at h; cases h
        | some vMid =>
          cases hdual : evalPsiDual (mkSpecIv spec qSIv qNIv) biv (Iv.ofRatBounds box.xL box.xR) with
          | none => rw [hval, hdual] at h; cases h
          | some dBox =>
            rw [hval, hdual] at h; dsimp only at h
            simp only [decide_eq_true_eq] at h
            have hbiv_v := mkBoxIv_sound hqS hbiv
            have hS := dyadicScale_pos
            have hxLR_r : (box.xL : ℝ) ≤ (box.xR : ℝ) := by exact_mod_cast hbox_ok.1.1.2.le
            have hd2_pos : 0 < 2 * box.xL.den * box.xR.den := Nat.mul_pos (Nat.mul_pos (by omega) box.xL.pos) box.xR.pos
            have hdL_ne : (box.xL.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr box.xL.pos.ne'
            have hdR_ne : (box.xR.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr box.xR.pos.ne'
            have hxm_m : XM.mem (((box.xL : ℝ) + (box.xR : ℝ)) / 2) := by
              have h1 := Iv.mem_ofFrac (num := box.xL.num * (box.xR.den : Int) + box.xR.num * (box.xL.den : Int)) hd2_pos
              convert h1 using 1
              rw [Rat.cast_def box.xL, Rat.cast_def box.xR]; push_cast; field_simp
            have hhw_m : HW.mem (((box.xR : ℝ) - (box.xL : ℝ)) / 2) := by
              have h1 := Iv.mem_ofFrac (num := box.xR.num * (box.xL.den : Int) - box.xL.num * (box.xR.den : Int)) hd2_pos
              convert h1 using 1
              rw [Rat.cast_def box.xL, Rat.cast_def box.xR]; push_cast; field_simp
            have hmid_m := evalPsiVal_sound hv hKmax_lt hqS hqN hbiv_v hxm_m hval
            have hderiv_all : ∀ t ∈ Set.Icc (box.xL : ℝ) (box.xR : ℝ),
                TrialValid spec box.toTrial t ∧
                ∃ f' : ℝ, HasDerivAt (psiTilted spec box.toTrial) f' t ∧
                  |f'| ≤ (Iv.maxAbs dBox.d : ℝ) / (dyadicScale : ℝ) := by
              intro t ht
              have ht_m : (Iv.ofRatBounds box.xL box.xR).mem t := Iv.mem_ofRatBounds ht.1 ht.2
              obtain ⟨htr, f', hf', _, hfd⟩ := evalPsiDual_sound hv hKmax_lt hqS hqN hbiv_v hbox_ok.2 ht_m hdual
              exact ⟨htr, f', hf', Iv.abs_le_maxAbs hfd⟩
            have hM_nn : 0 ≤ (Iv.maxAbs dBox.d : ℝ) / (dyadicScale : ℝ) := by
              obtain ⟨_, f', _, hf'⟩ := hderiv_all (box.xL : ℝ) ⟨le_rfl, hxLR_r⟩
              exact le_trans (abs_nonneg f') hf'
            refine ⟨hbox_ok.1.1.2, fun x hx => ?_⟩
            refine ⟨(hderiv_all x hx).1, ?_⟩
            have hmvt := centered_mvt_bound hxLR_r hM_nn (fun t ht => (hderiv_all t ht).2) hx
            have hhw_le : ((box.xR : ℝ) - (box.xL : ℝ)) / 2 ≤ (HW.hi : ℝ) / (dyadicScale : ℝ) := hhw_m.2
            have hcl := le_divCeil (a := HW.hi * Iv.maxAbs dBox.d) dyadicScale_pos_int
            have hprod_le : (((box.xR : ℝ) - (box.xL : ℝ)) / 2) * ((Iv.maxAbs dBox.d : ℝ) / (dyadicScale : ℝ)) ≤
                ((divCeil (HW.hi * Iv.maxAbs dBox.d) dyadicScale : Int) : ℝ) / (dyadicScale : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right hhw_le hM_nn
              refine le_trans h1 ?_
              have h2 := div_le_div_of_nonneg_right hcl hS.le
              refine le_trans (le_of_eq ?_) h2
              rw [div_div]; push_cast; ring
            have hub_le : (vMid.hi + divCeil (HW.hi * Iv.maxAbs dBox.d) dyadicScale : Int) ≤ -1 := by
              omega
            have hub_r : ((vMid.hi : ℝ) + ((divCeil (HW.hi * Iv.maxAbs dBox.d) dyadicScale : Int) : ℝ)) /
                (dyadicScale : ℝ) ≤ -(1 / (dyadicScale : ℝ)) := by
              rw [← neg_div]
              have : ((vMid.hi : ℝ) + ((divCeil (HW.hi * Iv.maxAbs dBox.d) dyadicScale : Int) : ℝ)) ≤ -1 := by
                exact_mod_cast hub_le
              exact div_le_div_of_nonneg_right this hS.le
            rw [add_div] at hub_r
            linarith [hmid_m.2, hmvt, hprod_le, hub_r]
    · cases h
  · cases h

/-- Soundness of a non-empty gapless Region 2 box chunk `boxes` tiling `[xStart, xEnd]`. -/
theorem checkBoxes_sound {spec : LayoutSpec} {qSIv qNIv : Iv} {xStart xEnd : ℚ}
    {boxes : List BoxCert}
    (hv : LayoutValid spec) (hKmax_lt : spec.K_max < 8192)
    (hqS : qSIv.mem (qS spec)) (hqN : qNIv.mem (qN spec))
    (hne : boxes ≠ [])
    (h : checkBoxes (mkSpecIv spec qSIv qNIv) xStart xEnd boxes = true) :
    ∀ x ∈ Set.Icc (xStart : ℝ) (xEnd : ℝ),
      ∃ tr : TrialParams, TrialValid spec tr x ∧ psiTilted spec tr x ≤ -(1 / (dyadicScale : ℝ)) := by
  induction boxes generalizing xStart with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    unfold checkBoxes checkBoxesAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hEq, hbox⟩, hrest⟩ := h
    subst hEq
    obtain ⟨_, hcov⟩ := checkBox_sound hv hKmax_lt hqS hqN hbox
    intro x hx
    cases bs with
    | nil =>
      unfold checkBoxesAux at hrest
      simp only [decide_eq_true_eq] at hrest
      subst hrest
      exact ⟨b.toTrial, hcov x hx⟩
    | cons b2 bs2 =>
      by_cases hle : x ≤ (b.xR : ℝ)
      · exact ⟨b.toTrial, hcov x ⟨hx.1, hle⟩⟩
      · push Not at hle
        exact ih (List.cons_ne_nil b2 bs2) hrest x ⟨hle.le, hx.2⟩

theorem checkLayoutValid_sound {spec : LayoutSpec} (h : checkLayoutValid spec = true) :
    LayoutValid spec ∧ spec.K_max < 8192 := by
  unfold checkLayoutValid at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, h14, ?_, ?_, ?_, h18, h19, ?_,
    h21, h22, h23, h24, h25, h26⟩, h12⟩
  · intro kc hkc; have := h15 kc hkc; exact ⟨this.1.1, this.1.2, this.2⟩
  · intro kd hkd; have := h16 kd hkd; exact ⟨this.1.1, this.1.2, this.2⟩
  · intro kd hkd; have := h17 kd hkd; exact ⟨this.1.1, this.1.2, this.2⟩
  · intro hrs
    rcases h20 with hfalse | hmod
    · exact absurd hrs (by simp [hfalse])
    · exact Nat.dvd_of_mod_eq_zero hmod

private theorem foldl_unis_r1_mem {omx : Iv} {x : ℝ} (homx : omx.mem (1 - x)) :
    ∀ (us : List (Nat × Nat)) (acc : Iv) (A : ℝ),
      (∀ kc ∈ us, kc.1 < 8192) → acc.mem A →
      (us.foldl (fun a kc => Iv.add a (Iv.mul (Iv.ofInt (kc.2 : Int)) (Iv.powNat omx (kc.1 - 1)))) acc).mem
        (A + (us.map fun kc => (kc.2 : ℝ) * (1 - x) ^ (kc.1 - 1)).sum)
  | [], acc, A, _, hA => by simpa using hA
  | (k, c) :: us, acc, A, hbd, hA => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hk : k < 8192 := hbd (k, c) (List.mem_cons_self ..)
    have hterm : (Iv.mul (Iv.ofInt (c : Int)) (Iv.powNat omx (k - 1))).mem ((c : ℝ) * (1 - x) ^ (k - 1)) :=
      Iv.mem_mul (Iv.mem_ofNat c) (Iv.mem_powNat (by omega) homx)
    have ih := foldl_unis_r1_mem homx us _ (A + (c : ℝ) * (1 - x) ^ (k - 1))
      (fun kc hkc => hbd kc (List.mem_cons_of_mem _ hkc)) (Iv.mem_add hA hterm)
    convert ih using 1; ring

theorem checkR1_sound {spec : LayoutSpec} {qSIv qNIv : Iv} {x_ana : ℚ}
    (hv : LayoutValid spec) (hKmax_lt : spec.K_max < 8192)
    (hqS : qSIv.mem (qS spec)) (hqN : qNIv.mem (qN spec))
    (h : checkR1 spec qSIv qNIv x_ana = true) :
    0 < (x_ana : ℝ) ∧ (x_ana : ℝ) < 1 ∧ 1 < alphaTail spec ∧ r1Bracket spec (x_ana : ℝ) < 0 := by
  unfold checkR1 at h
  split at h
  · rename_i hxa
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxa
    dsimp only at h
    cases hlxa : ivLog (Iv.ofRat x_ana) with
    | none => rw [hlxa] at h; cases h
    | some lxa =>
      rw [hlxa] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hS := dyadicScale_pos
      have hxa0 : 0 < (x_ana : ℝ) := by exact_mod_cast hxa.1
      have hxa1 : (x_ana : ℝ) < 1 := by exact_mod_cast hxa.2
      have hcS := Iv.mem_sub Iv.mem_one hqS
      have hcN := Iv.mem_sub Iv.mem_one hqN
      have halpha_m : (Iv.mul (Iv.mul (Iv.ofRat spec.rho_tN) (Iv.ofInt ((spec.M_N - 1 : Nat) : Int))) (Iv.sub Iv.one qNIv)).mem
          (alphaTail spec) := by
        unfold alphaTail
        exact Iv.mem_mul (Iv.mem_mul (Iv.mem_ofRat spec.rho_tN) (Iv.mem_ofNat (spec.M_N - 1))) hcN
      have halpha_gt1 : 1 < alphaTail spec := by
        have h1 : (1 : ℝ) < ((Iv.mul (Iv.mul (Iv.ofRat spec.rho_tN)
            (Iv.ofInt ((spec.M_N - 1 : Nat) : Int))) (Iv.sub Iv.one qNIv)).lo : ℝ) / (dyadicScale : ℝ) := by
          rw [one_lt_div hS]; exact_mod_cast h.1
        exact lt_of_lt_of_le h1 halpha_m.1
      have homx := Iv.mem_sub Iv.mem_one (Iv.mem_ofRat x_ana)
      have huSum := foldl_unis_r1_mem homx spec.unis Iv.zero 0
        (fun kc hkc => lt_of_le_of_lt (hv.hunis_valid kc hkc).2.2 hKmax_lt) Iv.mem_zero
      rw [zero_add] at huSum
      have hrs_m : (if spec.use_rs then Iv.mul (Iv.ofInt 6) (Iv.sub Iv.one (Iv.ofRat x_ana)) else Iv.zero).mem
          (if spec.use_rs then 6 * (1 - (x_ana : ℝ)) else 0) := by
        by_cases hrs : spec.use_rs = true
        · simp only [hrs, ↓reduceIte]; exact Iv.mem_mul (by simpa using Iv.mem_ofInt 6) homx
        · simp only [hrs, Bool.false_eq_true, ↓reduceIte]; exact Iv.mem_zero
      have hbeta_m : (Iv.mul (Iv.sub Iv.one qSIv)
          (Iv.add (Iv.add (Iv.ofRat spec.rho1)
            (if spec.use_rs then Iv.mul (Iv.ofInt 6) (Iv.sub Iv.one (Iv.ofRat x_ana)) else Iv.zero))
            (spec.unis.foldl (fun acc kc => Iv.add acc (Iv.mul (Iv.ofInt (kc.2 : Int))
              (Iv.powNat (Iv.sub Iv.one (Iv.ofRat x_ana)) (kc.1 - 1)))) Iv.zero))).mem
          (betaLin spec (x_ana : ℝ)) := by
        unfold betaLin
        exact Iv.mem_mul hcS (Iv.mem_add (Iv.mem_add (Iv.mem_ofRat spec.rho1) hrs_m) huSum)
      have hlxa_m := (ivLog_mem (Iv.mem_ofRat x_ana) hlxa).2
      have hr1_m : (Iv.add (Iv.sub (Iv.add (Iv.neg (Iv.mul (Iv.sub
            (Iv.mul (Iv.mul (Iv.ofRat spec.rho_tN) (Iv.ofInt ((spec.M_N - 1 : Nat) : Int))) (Iv.sub Iv.one qNIv))
            Iv.one) (Iv.neg lxa))) Iv.one)
          (Iv.mul (Iv.sub Iv.one qSIv)
            (Iv.add (Iv.add (Iv.ofRat spec.rho1)
              (if spec.use_rs then Iv.mul (Iv.ofInt 6) (Iv.sub Iv.one (Iv.ofRat x_ana)) else Iv.zero))
              (spec.unis.foldl (fun acc kc => Iv.add acc (Iv.mul (Iv.ofInt (kc.2 : Int))
                (Iv.powNat (Iv.sub Iv.one (Iv.ofRat x_ana)) (kc.1 - 1)))) Iv.zero))))
          (Iv.mul (Iv.mul (Iv.mul (Iv.ofRat spec.rho_tN) (Iv.ofInt ((spec.M_N - 1 : Nat) : Int))) (Iv.sub Iv.one qNIv))
            (harmIv (spec.M_N - 2)))).mem (r1Bracket spec (x_ana : ℝ)) := by
        unfold r1Bracket
        have h1 := Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_neg (Iv.mem_mul
          (Iv.mem_sub halpha_m Iv.mem_one) (Iv.mem_neg hlxa_m))) Iv.mem_one) hbeta_m)
          (Iv.mem_mul halpha_m (harmIv_mem (spec.M_N - 2)))
        convert h1 using 1; ring
      have hr1_neg : r1Bracket spec (x_ana : ℝ) < 0 :=
        lt_of_le_of_lt hr1_m.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2) hS)
      exact ⟨hxa0, hxa1, halpha_gt1, hr1_neg⟩
  · cases h

theorem checkR3_sound {spec : LayoutSpec} {qSIv : Iv} {x_hi : ℚ}
    (hv : LayoutValid spec) (hqS : qSIv.mem (qS spec))
    (h : checkR3 spec qSIv x_hi = true) :
    (1 / 2 : ℝ) ≤ (x_hi : ℝ) ∧ (x_hi : ℝ) < 1 ∧
    ∀ x ∈ Set.Icc (x_hi : ℝ) 1, 1 / 2 ≤ x ∧ psiRegion3 spec x ≤ -(1 / (dyadicScale : ℝ)) := by
  unfold checkR3 at h
  split at h
  · rename_i hxh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxh
    dsimp only at h
    cases hlxh : ivLog (Iv.ofRat x_hi) with
    | none => rw [hlxh] at h; cases h
    | some lxh =>
      cases hlomx : ivLog (Iv.sub Iv.one (Iv.ofRat x_hi)) with
      | none => rw [hlxh, hlomx] at h; cases h
      | some lomx =>
        cases hlarg : ivLog (Iv.sub Iv.one (Iv.mul (Iv.sub Iv.one qSIv) (Iv.ofRat x_hi))) with
        | none => rw [hlxh, hlomx, hlarg] at h; cases h
        | some larg =>
          rw [hlxh, hlomx, hlarg] at h
          simp only [decide_eq_true_eq] at h
          have hS := dyadicScale_pos
          have hxh_half : (1 / 2 : ℝ) ≤ (x_hi : ℝ) := by
            rw [Rat.cast_def, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr x_hi.pos)]
            have hle_r : ((x_hi.den : Int) : ℝ) ≤ 2 * (x_hi.num : ℝ) := by exact_mod_cast hxh.1
            push_cast at hle_r; linarith
          have hxh_lt1 : (x_hi : ℝ) < 1 := by exact_mod_cast hxh.2
          have hx_m := Iv.mem_ofRat x_hi
          have homx_m := Iv.mem_sub Iv.mem_one hx_m
          have hhe_m : (Iv.sub (Iv.neg (Iv.mul (Iv.ofRat x_hi) lxh))
              (Iv.mul (Iv.sub Iv.one (Iv.ofRat x_hi)) lomx)).mem (binEntropy (x_hi : ℝ)) :=
            Iv.mem_sub (Iv.mem_neg (Iv.mem_mul hx_m (ivLog_mem hx_m hlxh).2))
              (Iv.mem_mul homx_m (ivLog_mem homx_m hlomx).2)
          have harg_m := Iv.mem_sub Iv.mem_one (Iv.mem_mul (Iv.mem_sub Iv.mem_one hqS) hx_m)
          have hr3_m : (Iv.add (Iv.sub (Iv.neg (Iv.mul (Iv.ofRat x_hi) lxh))
              (Iv.mul (Iv.sub Iv.one (Iv.ofRat x_hi)) lomx))
              (Iv.mul (Iv.ofRat spec.rho1) larg)).mem (psiRegion3 spec (x_hi : ℝ)) :=
            Iv.mem_add hhe_m (Iv.mem_mul (Iv.mem_ofRat spec.rho1) (ivLog_mem harg_m hlarg).2)
          have hle_neg1 : ((Iv.add (Iv.sub (Iv.neg (Iv.mul (Iv.ofRat x_hi) lxh))
              (Iv.mul (Iv.sub Iv.one (Iv.ofRat x_hi)) lomx))
              (Iv.mul (Iv.ofRat spec.rho1) larg)).hi : Int) ≤ -1 := by omega
          have hr3_xh : psiRegion3 spec (x_hi : ℝ) ≤ -(1 / (dyadicScale : ℝ)) := by
            refine le_trans hr3_m.2 ?_
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hle_neg1) hS.le
          refine ⟨hxh_half, hxh_lt1, fun x hx => ?_⟩
          refine ⟨le_trans hxh_half hx.1, ?_⟩
          have hanti := psiRegion3_antitone hv
          exact le_trans (hanti ⟨hxh_half, hxh_lt1.le⟩ ⟨le_trans hxh_half hx.1, hx.2⟩ hx.1) hr3_xh
  · cases h

/-! ### Master Certificate Bridge: Split Chunks + R1 + R3 → Theorem 5.2 Input -/

/-- Master bridge: given valid `LayoutSpec`, `qS`/`qN` power-of-3 brackets, Region 1, Region 3,
    and a full Region 2 covering `[x_ana, x_hi]` with `x_ana ≤ x_0`, produces:
    1. `LayoutValid spec`,
    2. Region 1 strict negativity on `(0, x_ana]` (matching Phase 1 zero-gap `(0, 1]` spec), and
    3. Uniform `≤ -(1 / S)` bound on EVERY `x ∈ [x_0, 1]` ready for `vplus_strict_exp_bound_of_cert`! -/
theorem cert_covers_Icc {spec : LayoutSpec} {qSIv qNIv : Iv} {x_ana x_hi : ℚ}
    (hL : checkLayoutValid spec = true)
    (hqS_chk : checkPow3Bracket (-spec.b) qSIv = true)
    (hqN_chk : checkPow3Bracket (spec.p_N - spec.b) qNIv = true)
    (hR1_chk : checkR1 spec qSIv qNIv x_ana = true)
    (hR3_chk : checkR3 spec qSIv x_hi = true)
    (hxa_le_x0 : x_ana ≤ spec.x_0)
    (hR2_cov : ∀ x ∈ Set.Icc (x_ana : ℝ) (x_hi : ℝ),
      ∃ tr : TrialParams, TrialValid spec tr x ∧ psiTilted spec tr x ≤ -(1 / (dyadicScale : ℝ))) :
    LayoutValid spec ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) (x_ana : ℝ),
      binEntropy x + (spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x) +
        (if spec.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec) * x * (1 - x)) else 0) +
        (spec.unis.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x < 0) ∧
    (∀ x ∈ Set.Icc (spec.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec tr x ∧ psiTilted spec tr x ≤ -(1 / (dyadicScale : ℝ))) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec x ≤ -(1 / (dyadicScale : ℝ)))) := by
  obtain ⟨hv, hKmax_lt⟩ := checkLayoutValid_sound hL
  have hqS : qSIv.mem (qS spec) := by
    have := checkPow3Bracket_sound hqS_chk
    unfold qS; simpa using this
  have hqN : qNIv.mem (qN spec) := by
    have := checkPow3Bracket_sound hqN_chk
    unfold qN; simpa using this
  obtain ⟨hxa0, hxa1, halpha, hr1⟩ := checkR1_sound hv hKmax_lt hqS hqN hR1_chk
  obtain ⟨_, _, hR3⟩ := checkR3_sound hv hqS hR3_chk
  refine ⟨hv, region1_strict_neg hv hxa0 hxa1 halpha hr1, fun x hx => ?_⟩
  by_cases hle : x ≤ (x_hi : ℝ)
  · left
    have hxa_le : (x_ana : ℝ) ≤ (spec.x_0 : ℝ) := by exact_mod_cast hxa_le_x0
    exact hR2_cov x ⟨le_trans hxa_le hx.1, hle⟩
  · right
    push Not at hle
    exact hR3 x ⟨hle.le, hx.2⟩

/-- Master bridge variant accepting `LayoutValid spec` and pre-reduced `rN = spec.p_N - spec.b`,
    so `rfl` certificate checkers never invoke `Rat.sub` or `Rat.div` in the kernel. -/
theorem cert_covers_Icc_of_valid {spec : LayoutSpec} {qSIv qNIv : Iv} {x_ana x_hi rN : ℚ}
    (hv : LayoutValid spec) (hKmax_lt : spec.K_max < 8192)
    (hrN : rN = spec.p_N - spec.b)
    (hqS_chk : checkPow3Bracket (-spec.b) qSIv = true)
    (hqN_chk : checkPow3Bracket rN qNIv = true)
    (hR1_chk : checkR1 spec qSIv qNIv x_ana = true)
    (hR3_chk : checkR3 spec qSIv x_hi = true)
    (hxa_le_x0 : x_ana ≤ spec.x_0)
    (hR2_cov : ∀ x ∈ Set.Icc (x_ana : ℝ) (x_hi : ℝ),
      ∃ tr : TrialParams, TrialValid spec tr x ∧ psiTilted spec tr x ≤ -(1 / (dyadicScale : ℝ))) :
    LayoutValid spec ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) (x_ana : ℝ),
      binEntropy x + (spec.rho1 : ℝ) * Real.log (1 - (1 - qS spec) * x) +
        (if spec.use_rs then 3 * Real.log (1 - 2 * (1 - qS spec) * x * (1 - x)) else 0) +
        (spec.unis.map fun kc => ((kc.2 : ℝ) / (kc.1 : ℝ)) *
          Real.log (1 - (kc.1 : ℝ) * (1 - qS spec) * x * (1 - x) ^ (kc.1 - 1))).sum +
        pool5Term (qN spec) spec.M_N (spec.rho_tN : ℝ) x < 0) ∧
    (∀ x ∈ Set.Icc (spec.x_0 : ℝ) 1,
      (∃ tr : TrialParams, TrialValid spec tr x ∧ psiTilted spec tr x ≤ -(1 / (dyadicScale : ℝ))) ∨
      (1 / 2 ≤ x ∧ psiRegion3 spec x ≤ -(1 / (dyadicScale : ℝ)))) := by
  have hqS : qSIv.mem (qS spec) := by
    have := checkPow3Bracket_sound hqS_chk
    unfold qS; simpa using this
  have hqN : qNIv.mem (qN spec) := by
    have := checkPow3Bracket_sound hqN_chk
    rw [hrN] at this
    unfold qN; simpa using this
  obtain ⟨hxa0, hxa1, halpha, hr1⟩ := checkR1_sound hv hKmax_lt hqS hqN hR1_chk
  obtain ⟨_, _, hR3⟩ := checkR3_sound hv hqS hR3_chk
  refine ⟨hv, region1_strict_neg hv hxa0 hxa1 halpha hr1, fun x hx => ?_⟩
  by_cases hle : x ≤ (x_hi : ℝ)
  · left
    have hxa_le : (x_ana : ℝ) ≤ (spec.x_0 : ℝ) := by exact_mod_cast hxa_le_x0
    exact hR2_cov x ⟨le_trans hxa_le hx.1, hle⟩
  · right
    push Not at hle
    exact hR3 x ⟨hle.le, hx.2⟩

/-- Helper to chain two adjacent Region 2 intervals `[a, b]` and `[b, c]` into `[a, c]`. -/
theorem cover_Icc_trans {P : ℝ → Prop} {a b c : ℝ}
    (h1 : ∀ x ∈ Set.Icc a b, P x) (h2 : ∀ x ∈ Set.Icc b c, P x) :
    ∀ x ∈ Set.Icc a c, P x := by
  intro x hx
  by_cases hle : x ≤ b
  · exact h1 x ⟨hx.1, hle⟩
  · push Not at hle; exact h2 x ⟨hle.le, hx.2⟩

end VPlusTetra
