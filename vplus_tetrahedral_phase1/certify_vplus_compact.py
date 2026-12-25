#!/usr/bin/env python3
"""
Compact, Referee-Checkable 50-Digit Interval Certificate Generator
for the Qutrit V_+ Tetrahedral Recursion (Zero Unverified Gap on (0, 1]).

Certifies FOUR rigorous, exact-integer-copy theorems:
  1A. Combined Primary (Tang Prop. 6 p_N = 0.389886729, RS-pairs(1/2, 7, 6) + AM-GM Lemma 12):
        gamma_prod(Sym^n(V_+)) < 0.3993  (beats Tang Prop. 7's 0.418896 by -0.0196)
  1B. Standalone Primary (Hunt R2 Rung 1 p_N = 0.401531, RS-pairs(1/2, 7, 6) + AM-GM Lemma 12):
        gamma_prod(Sym^n(V_+)) < 0.4060  (beats Tang Prop. 7's 0.418896 by -0.0129, zero Tang Prop. 6 dep.)
  2A. Combined Pure-1-Pool (p_N = 0.389886729, ZERO (A, B) split, ZERO Lemma 12!):
        gamma_prod(Sym^n(V_+)) < 0.3998
  2B. Standalone Pure-1-Pool (p_N = 0.401531, ZERO (A, B) split, ZERO Lemma 12!):
        gamma_prod(Sym^n(V_+)) < 0.4062

Key rigor properties (closing EVERY gap in the overnight script):
  1. Exact-integer bit copies in every pool (NO fractional singleton bug, NO non-integer c_k!).
     - Pool 1: k = 1 WITHOUT replacement (rho_1*m singletons from 1 shuffled copy of m bits; 1D convex).
     - Pool 2 (Primary): independent random partition (A, B) of size (m/2, m/2), 7 copies of A, 6 copies of B
       -> 3m AB-pairs + (1/4)m AA-pairs = 3.25m pairs, zero wasted slots, exact 4-line AM-GM strong concavity!
     - Higher shuffled pools: uniform exact-integer c_k = 2 copies (e.g. k=6, k=14 or k=7, k=16).
     - Discrete independent S and N pools + random-arity Norrell harmonic tail capped at K_max = 5,000!
  2. Exact mask cutoff x_0 = 1/5000 = 2e-4, available density 4*(1 - x_0) = 3.9992; all used densities <= 3.9990.
     Exact tail-cap monotonicity: for x >= x_0 and K_max = 5000 >= ceil(1/x_0) - 1, A_{K_max}(x) <= A_k(x) for all k >= K_max.
  3. ZERO unverified gap on (0, 1]:
     - Region 1: (0, x_ana] proved by 5-line elementary analytic harmonic-tail bound.
     - Region 2: [x_ana, 99/100] proved by adaptive 50-digit mpmath.iv centered MVT (IvDual).
     - Region 3: [99/100, 1] proved by 1-line decreasing-function endpoint check at x = 99/100.

Outputs:
  - vplus_compact_certificate.json
  - Verified independently from scratch by verify_vplus_compact_standalone.py!
"""
import json
import math
import os
import time
from fractions import Fraction
import mpmath as mp
from mpmath import iv
import numpy as np
from scipy.optimize import linprog

iv.dps = 50
mp.mp.dps = 50


# ---------------------------------------------------------------------------
# Exact Forward-Mode Interval Automatic Differentiation (IvDual over mpmath.iv)
# ---------------------------------------------------------------------------
class IvDual:
    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v = v if isinstance(v, iv.mpf) else iv.mpf(v)
        self.d = iv.mpf(0) if d is None else (d if isinstance(d, iv.mpf) else iv.mpf(d))

    def __add__(self, o):
        if isinstance(o, IvDual):
            return IvDual(self.v + o.v, self.d + o.d)
        return IvDual(self.v + o, self.d)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if isinstance(o, IvDual):
            return IvDual(self.v - o.v, self.d - o.d)
        return IvDual(self.v - o, self.d)

    def __rsub__(self, o):
        return IvDual(o - self.v, -self.d)

    def __neg__(self):
        return IvDual(-self.v, -self.d)

    def __mul__(self, o):
        if isinstance(o, IvDual):
            return IvDual(self.v * o.v, self.d * o.v + self.v * o.d)
        c = o if isinstance(o, iv.mpf) else iv.mpf(o)
        return IvDual(self.v * c, self.d * c)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        if isinstance(o, IvDual):
            assert o.v.a > 0 or o.v.b < 0, f"Division by interval containing 0: {o.v}"
            return IvDual(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))
        c = o if isinstance(o, iv.mpf) else iv.mpf(o)
        return IvDual(self.v / c, self.d / c)

    def __rtruediv__(self, o):
        assert self.v.a > 0 or self.v.b < 0, f"Division by interval containing 0: {self.v}"
        c = o if isinstance(o, iv.mpf) else iv.mpf(o)
        return IvDual(c / self.v, -c * self.d / (self.v * self.v))


def d_log(a: IvDual) -> IvDual:
    assert a.v.a > 0, f"log domain error: {a.v}"
    return IvDual(iv.log(a.v), a.d / a.v)


def d_pow_int(a: IvDual, n: int) -> IvDual:
    if n == 0:
        return IvDual(iv.mpf(1), iv.mpf(0))
    if n == 1:
        return a
    # Use binary exponentiation for tight interval power
    v_nm1 = a.v ** (n - 1)
    return IvDual(v_nm1 * a.v, iv.mpf(n) * v_nm1 * a.d)


def frac_to_iv(fr: Fraction) -> iv.mpf:
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def frac_str(fr: Fraction) -> str:
    return f"{fr.numerator}/{fr.denominator}"


# ---------------------------------------------------------------------------
# Exact 50-Digit IvDual Evaluator for Psi(x) with Fixed Rational Parameters
# ---------------------------------------------------------------------------
def d_entropy(z: IvDual) -> IvDual:
    """Exact IvDual for binary entropy H_e(z) = -z ln z - (1-z) ln(1-z),
    with exact derivative z' * ln((1-z)/z) (zero 1 - 1 cancellation!)."""
    one = iv.mpf(1)
    oz = one - z.v
    assert z.v.a > 0 and oz.a > 0, f"entropy domain error: {z.v}"
    val = -(z.v * iv.log(z.v)) - oz * iv.log(oz)
    der = z.d * (iv.log(oz) - iv.log(z.v))
    return IvDual(val, der)


def exact_tail_S_pt(x_pt: iv.mpf, M_N: int) -> iv.mpf:
    """Evaluate S(x) = -ln(x) - sum_{j=1}^{M_N-2} (1-x)^j/j at a point x_pt via Horner."""
    one = iv.mpf(1)
    y = one - x_pt
    s = iv.mpf(0)
    for j in range(M_N - 2, 0, -1):
        s = (s + (one / iv.mpf(j))) * y
    return -iv.log(x_pt) - s


def d_tail_xS(x_dual: IvDual, M_N: int) -> IvDual:
    """Exact IvDual for f(x) = x * S(x) where S(x) = sum_{j>=M_N-1} (1-x)^j / j.
    Since S(x) is strictly decreasing on (0, 1], S([xL, xR]) = [S(xR).a, S(xL).b] (ZERO cancellation!).
    Exact derivative: d/dx [x*S(x)] = S(x) - (1-x)^{M_N-2} (collapses all M_N-2 terms identically!)."""
    one = iv.mpf(1)
    xL_pt = iv.mpf(x_dual.v.a)
    xR_pt = iv.mpf(x_dual.v.b)
    if x_dual.v.a == x_dual.v.b:
        S_iv = exact_tail_S_pt(xL_pt, M_N)
    else:
        S_hi = exact_tail_S_pt(xL_pt, M_N)  # S is decreasing -> max at xL
        S_lo = exact_tail_S_pt(xR_pt, M_N)  # min at xR
        S_iv = iv.mpf([S_lo.a, S_hi.b])
    y_iv = one - x_dual.v
    val = x_dual.v * S_iv
    der = x_dual.d * (S_iv - (y_iv ** (M_N - 2)))
    return IvDual(val, der)


def eval_psi_ivdual(x_dual: IvDual, layout_iv: dict, trial_iv: dict) -> IvDual:
    """
    Evaluate the rigorous upper bound Psi(x; trial) and its exact derivative Psi'(x; trial)
    in 50-digit mpmath.iv via IvDual!
    (Always keep IvDual on the LHS of binary ops so mpmath.iv.mpf does not intercept.)
    """
    one = iv.mpf(1)
    q_S = layout_iv["q_S"]
    q_N = layout_iv["q_N"]
    c_S = one - q_S
    c_N = one - q_N
    y_dual = (-x_dual) + one  # 1 - x

    # 1. Binary entropy H_e(x) (when use_rs=True, H_e(x) cancels identically with -KL in Pool 2
    #    to give (H_e(u_0) + H_e(v_0))/2 with ZERO cancellation error!)
    total = IvDual(iv.mpf(0), iv.mpf(0)) if layout_iv["use_rs"] else d_entropy(x_dual)

    # 2. Pool 1: k = 1 WITHOUT replacement (rho1*m singletons from 1 shuffled copy)
    rho1 = layout_iv["rho1"]
    V1 = trial_iv["V1"]
    ln_V1 = iv.log(V1)
    total = total + (
        d_log(y_dual + x_dual * (q_S * V1)) * rho1
        + d_log(y_dual + x_dual * V1) * (one - rho1)
        - x_dual * ln_V1
    )

    # 3. Pool 2 (if RS-pairs(1/2, 7, 6)): Exact 4-line AM-GM Lemma 12 upper bound!
    #    Note: H_e(x) - (1/2)D(u_0||x) - (1/2)D(v_0||x) == (1/2)H_e(u_0) + (1/2)H_e(v_0) identically!
    if layout_iv["use_rs"]:
        V2 = trial_iv["V2"]
        W2 = trial_iv["W2"]
        lam0 = trial_iv["lam0"]
        assert V2.a >= q_S.b and W2.a >= q_S.b, "Lemma 12 requires V2, W2 >= q_S"
        max_V_inv = V2 if V2.a >= 1 else (one / V2)
        c_AA = iv.mpf(1) / 8 - (c_S / (iv.mpf(4) * (one + q_S))) * max_V_inv
        assert c_AA.a > 0, f"AM-GM strong concavity constant c_AA must be > 0: {c_AA}"

        ln_V2 = iv.log(V2)
        ln_W2 = iv.log(W2)
        half = iv.mpf(1) / 2
        t0 = (x_dual * lam0) * y_dual
        half_t0 = t0 * half
        u0 = x_dual + half_t0
        v0 = x_dual - half_t0
        ou0 = (-u0) + one
        ov0 = (-v0) + one
        assert u0.v.a > 0 and ou0.v.a > 0 and v0.v.a > 0 and ov0.v.a > 0, "u0/v0 out of (0,1)"

        Pab = (ou0 * ov0) + (u0 * ov0) * (q_S * V2) + (ou0 * v0) * (q_S * W2) + (u0 * v0) * (V2 * W2)
        dPab_du = ov0 * (q_S * V2 - one) + v0 * (V2 * W2 - q_S * W2)
        dPab_dv = ou0 * (q_S * W2 - one) + u0 * (V2 * W2 - q_S * V2)
        dPab_dt = (dPab_du - dPab_dv) * half

        Paa = (ou0 * ou0) + (u0 * ou0) * (iv.mpf(2) * q_S * V2) + (u0 * u0) * (V2 * V2)
        dPaa_dt = ou0 * (q_S * V2 - one) + u0 * (V2 * V2 - q_S * V2)

        ent_uv = (d_entropy(u0) + d_entropy(v0)) * half

        G2_plus_He = (
            d_log(Pab) * iv.mpf(3)
            + d_log(Paa) * (iv.mpf(1) / 4)
            - u0 * ((iv.mpf(7) / 2) * ln_V2)
            - v0 * (iv.mpf(3) * ln_W2)
            + ent_uv
        )
        G2_dt = (
            (dPab_dt / Pab) * iv.mpf(3)
            + (dPaa_dt / Paa) * (iv.mpf(1) / 4)
            - (iv.mpf(7) / 4) * ln_V2
            + (iv.mpf(3) / 2) * ln_W2
            - (d_log(u0) + d_log(ov0) - d_log(ou0) - d_log(v0)) * (iv.mpf(1) / 4)
        )
        quad_pen = (G2_dt * G2_dt) * (x_dual * y_dual) * (one / (iv.mpf(4) * c_AA))
        total = total + G2_plus_He + quad_pen

    # 4. Higher uniform shuffled Stabilizer pools: (k, c_k) -> density c_k / k
    for idx_u, (k_u, c_u, dens_u) in enumerate(layout_iv["unis"]):
        Vu = trial_iv["V_unis"][idx_u]
        ln_Vu = iv.log(Vu)
        h = y_dual + x_dual * Vu
        arg = d_pow_int(h, k_u) - (x_dual * d_pow_int(y_dual, k_u - 1)) * (iv.mpf(k_u) * c_S * Vu)
        total = total + (d_log(arg) - x_dual * (iv.mpf(k_u) * ln_Vu)) * dens_u

    # 5. Independent Stabilizer discrete pools
    for k_s, dens_s in layout_iv["Si"]:
        if k_s == 1:
            arg = (-(x_dual * c_S)) + one
        else:
            arg = (-(x_dual * d_pow_int(y_dual, k_s - 1)) * (iv.mpf(k_s) * c_S)) + one
        total = total + d_log(arg) * dens_s

    # 6. Independent Norrell discrete pools
    for k_n, dens_n in layout_iv["N"]:
        if k_n == 1:
            arg = (-(x_dual * c_N)) + one
        else:
            arg = (-(x_dual * d_pow_int(y_dual, k_n - 1)) * (iv.mpf(k_n) * c_N)) + one
        total = total + d_log(arg) * dens_n

    # 7. Independent random-arity Norrell harmonic tail (M_N .. K_max=5000):
    M_N = layout_iv["M_N"]
    rho_tN = layout_iv["rho_tN"]
    total = total - d_tail_xS(x_dual, M_N) * (c_N * rho_tN * iv.mpf(M_N - 1))

    return total


def check_box_iv(xL: Fraction, xR: Fraction, layout_iv: dict, trial_iv: dict):
    """
    Prove Psi(x) < 0 for ALL x in [xL, xR] using the tighter of:
      (a) Direct 50-digit iv evaluation Psi([xL, xR]).b
      (b) Centered MVT: Psi(x_m).b + ((xR - xL)/2) * max(|Psi'([xL, xR])|)
    Returns (passed: bool, upper_bound_float: float).
    """
    xm = (xL + xR) / 2
    hw = frac_to_iv((xR - xL) / 2)
    X_iv = iv.mpf([frac_to_iv(xL).a, frac_to_iv(xR).b])
    xm_iv = frac_to_iv(xm)

    res_X = eval_psi_ivdual(IvDual(X_iv, iv.mpf(1)), layout_iv, trial_iv)
    ub_direct = res_X.v.b

    res_m = eval_psi_ivdual(IvDual(xm_iv, iv.mpf(1)), layout_iv, trial_iv)
    max_abs_d = max(abs(res_X.d.a), abs(res_X.d.b))
    ub_mvt = (res_m.v + hw * iv.mpf(max_abs_d)).b

    ub = min(ub_direct, ub_mvt)
    return (ub < 0), float(ub)


# ---------------------------------------------------------------------------
# Fast Float Optimizer for Rational Layout & Per-Box Trial Parameters
# ---------------------------------------------------------------------------
def float_opt_trial_at_x(x: float, layout_f: dict):
    """Compute clean small-denominator rational trial parameters at midpoint x."""
    q = layout_f["q_S"]
    y = 1.0 - x
    r1 = layout_f["rho1"]

    # 1. Exact optimal V1 for k=1 without replacement
    A = q * x
    B = 1.0 - r1 + r1 * q - x * (1.0 + q)
    V1_opt = (-B + math.sqrt(B * B + 4.0 * A * y)) / (2.0 * A)
    V1_fr = Fraction(V1_opt).limit_denominator(2000)
    if V1_fr <= 0:
        V1_fr = Fraction(1, 1)

    # 2. Optimal V2, W2, lam0 for RS-pairs(1/2, 7, 6)
    V2_fr, W2_fr, lam0_fr = Fraction(1), Fraction(1), Fraction(0)
    if layout_f["use_rs"]:
        dAB, dAA, SA, SB = 3.0, 0.25, 3.5, 3.0
        t_lim = 2.0 * min(x, y)
        lq = math.log(q)

        def eval_t_opt(V, W):
            lo, hi = -t_lim * (1.0 - 1e-12), t_lim * (1.0 - 1e-12)
            t = 0.0
            for _ in range(12):
                u = x + 0.5 * t; v = x - 0.5 * t
                Pab = (1-u)*(1-v) + q*V*u*(1-v) + q*W*(1-u)*v + V*W*u*v
                dPab = 0.5*(-(1-v) + q*V*(1-v) - q*W*v + V*W*v - (-(1-u) - q*V*u + q*W*(1-u) + V*W*u))
                d2Pab = -0.5*(1 - q*V - q*W + V*W)
                Paa = (1-u)**2 + 2*q*V*u*(1-u) + (V*u)**2
                dPaa = 0.5*(-2*(1-u) + 2*q*V*(1-2*u) + 2*V*V*u)
                d2Paa = 0.5*(1 - 2*q*V + V*V)
                g1 = dAB*dPab/Pab + dAA*dPaa/Paa - 0.5*SA*math.log(V) + 0.5*SB*math.log(W) - 0.25*math.log((u*(1-v))/((1-u)*v))
                if g1 > 0: lo = t
                else: hi = t
                g2 = dAB*(d2Pab*Pab - dPab**2)/(Pab**2) + dAA*(d2Paa*Paa - dPaa**2)/(Paa**2) - 0.125/(u*(1-u)) - 0.125/(v*(1-v))
                if abs(g1) < 1e-13: break
                tn = t - g1/g2
                t = tn if lo < tn < hi else 0.5*(lo + hi)
            u = x + 0.5*t; v = x - 0.5*t
            Pab = (1-u)*(1-v) + q*V*u*(1-v) + q*W*(1-u)*v + V*W*u*v
            Paa = (1-u)**2 + 2*q*V*u*(1-u) + (V*u)**2
            # D_kl
            kl = 0.5*(u*math.log(u/x) + (1-u)*math.log((1-u)/y) + v*math.log(v/x) + (1-v)*math.log((1-v)/y))
            val = dAB*math.log(Pab) + dAA*math.log(Paa) - SA*u*math.log(V) - SB*v*math.log(W) - kl
            return val, t

        # Clamp strictly inside [q + 1e-4, 1/q - 1e-4] so rationalized V2, W2 >= q_S strictly!
        lq_in = math.log(q + 5e-4)
        hq_in = math.log(1.0 / q - 5e-4)
        bv, blv, blw = 1e9, 0.0, 0.0
        for lv in np.linspace(lq_in, hq_in, 7):
            V = math.exp(float(lv))
            for lw in np.linspace(lq_in, hq_in, 7):
                val, _ = eval_t_opt(V, math.exp(float(lw)))
                if val < bv:
                    bv, blv, blw = val, float(lv), float(lw)
        step = (hq_in - lq_in) / 6.0
        for _ in range(5):
            for ax in (0, 1):
                lo = max(lq_in, (blv if ax == 0 else blw) - step)
                hi = min(hq_in, (blv if ax == 0 else blw) + step)
                for _ in range(10):
                    m1, m2 = lo + (hi - lo)/3.0, hi - (hi - lo)/3.0
                    v1, _ = eval_t_opt(math.exp(m1), math.exp(blw)) if ax == 0 else eval_t_opt(math.exp(blv), math.exp(m1))
                    v2, _ = eval_t_opt(math.exp(m2), math.exp(blw)) if ax == 0 else eval_t_opt(math.exp(blv), math.exp(m2))
                    if v1 < v2: hi = m2
                    else: lo = m1
                if ax == 0: blv = 0.5*(lo + hi)
                else: blw = 0.5*(lo + hi)
            step *= 0.35

        V2_opt, W2_opt = math.exp(blv), math.exp(blw)
        V2_fr = Fraction(V2_opt).limit_denominator(2000)
        W2_fr = Fraction(W2_opt).limit_denominator(2000)
        # Ensure V2_fr, W2_fr strictly >= q + 1e-4 and <= 1/q - 1e-4
        q_lo_fr = Fraction(math.ceil((q + 5e-4) * 2000), 2000)
        q_hi_fr = Fraction(math.floor((1.0 / q - 5e-4) * 2000), 2000)
        V2_fr = min(q_hi_fr, max(q_lo_fr, V2_fr))
        W2_fr = min(q_hi_fr, max(q_lo_fr, W2_fr))
        _, t_opt = eval_t_opt(float(V2_fr), float(W2_fr))
        lam0_opt = t_opt / (x * y)
        lam0_opt = max(-1.8, min(1.8, lam0_opt))
        lam0_fr = Fraction(lam0_opt).limit_denominator(2000)

    # 3. Optimal Vu for each uniform shuffled pool
    V_unis_fr = []
    c_S = 1.0 - q
    for k_u, _c_u, _d_u in layout_f["unis"]:
        ly = (k_u - 1) * math.log(y)

        def f_sh(u):
            V = math.exp(u)
            h = y + V * x
            lhk = k_u * math.log(h)
            lr = math.log(k_u * c_S * x) + u + ly - lhk
            if lr >= -1e-13:
                return 1e9
            return lhk + math.log(1.0 - (math.exp(lr) if lr > -700 else 0.0)) - k_u * x * u

        bu, bv = 0.0, f_sh(0.0)
        for u in np.linspace(-1.5, 1.5, 13):
            v = f_sh(float(u))
            if v < bv:
                bv, bu = v, float(u)
        lo, hi = bu - 0.3, bu + 0.3
        for _ in range(18):
            m1, m2 = lo + (hi - lo)/3.0, hi - (hi - lo)/3.0
            if f_sh(m1) < f_sh(m2): hi = m2
            else: lo = m1
        u_opt = 0.5 * (lo + hi)
        if f_sh(0.0) <= f_sh(u_opt) + 1e-12:
            Vu_fr = Fraction(1, 1)
        else:
            Vu_fr = Fraction(math.exp(u_opt)).limit_denominator(2000)
            if Vu_fr <= 0:
                Vu_fr = Fraction(1, 1)
        V_unis_fr.append(Vu_fr)

    return {"V1": V1_fr, "V2": V2_fr, "W2": W2_fr, "lam0": lam0_fr, "V_unis": V_unis_fr}


def build_rational_layout_via_lp(spec: dict):
    """
    Use float LP to find near-optimal rational densities for discrete independent S, N, and
    Norrell harmonic tail, then snap to exact Fractions with sum <= 3999/1000 < 4*(1 - 1/5000).
    """
    p_N = float(spec["p_N"])
    b_val = float(spec["b"])
    q_S = 3.0 ** (-b_val)
    q_N = 3.0 ** (p_N - b_val)
    r1 = float(spec["rho1"])
    use_rs = spec["use_rs"]
    unis = spec["unis"]
    M_N = spec["M_N"]
    alpha_min = spec["alpha_min"]

    xs = np.unique(np.concatenate([np.geomspace(1e-6, 0.05, 90), np.linspace(0.05, 0.99, 120)]))
    H_vec = np.array([-x * math.log(x) - (1 - x) * math.log(1 - x) for x in xs])

    def phi_indep(k, x, q):
        lt = math.log((1.0 - q) * k * x) + (k - 1) * math.log(1.0 - x)
        return 0.0 if lt < -700 else math.log(max(1e-300, 1.0 - math.exp(lt)))

    def tail_sur(M, x, q):
        y = 1.0 - x; s = -math.log(x); yp = 1.0
        for j in range(1, M - 1):
            yp *= y; s -= yp / j
        return -(1.0 - q) * (M - 1) * x * max(0.0, s)

    layout_f_tmp = {
        "q_S": q_S, "rho1": r1, "use_rs": use_rs,
        "unis": [(k, c, c / k) for k, c in unis],
    }
    base = H_vec.copy()
    for idx_x, x in enumerate(xs):
        y = 1.0 - x
        A = q_S * x; B = 1.0 - r1 + r1 * q_S - x * (1.0 + q_S)
        V1 = (-B + math.sqrt(B * B + 4.0 * A * y)) / (2.0 * A)
        base[idx_x] += r1 * math.log(y + q_S * V1 * x) + (1.0 - r1) * math.log(y + V1 * x) - x * math.log(V1)
        tr = float_opt_trial_at_x(float(x), layout_f_tmp)
        if use_rs:
            V2, W2, lam0 = float(tr["V2"]), float(tr["W2"]), float(tr["lam0"])
            # Evaluate EXACT Lemma 12 upper bound (not just max_t!) so LP matches certified bound!
            c_S = 1.0 - q_S
            c_AA = 0.125 - (c_S / (4.0 * (1.0 + q_S))) * max(V2, 1.0 / V2)
            t0 = lam0 * x * y
            u0, v0 = x + 0.5 * t0, x - 0.5 * t0
            ou0, ov0 = 1.0 - u0, 1.0 - v0
            Pab = ou0*ov0 + q_S*V2*u0*ov0 + q_S*W2*ou0*v0 + V2*W2*u0*v0
            dPab = 0.5*((q_S*V2 - 1)*ov0 + (V2*W2 - q_S*W2)*v0 - ((q_S*W2 - 1)*ou0 + (V2*W2 - q_S*V2)*u0))
            Paa = ou0*ou0 + 2*q_S*V2*u0*ou0 + V2*V2*u0*u0
            dPaa = 0.5*(2*(q_S*V2 - 1)*ou0 + 2*(V2*V2 - q_S*V2)*u0)
            kl = 0.5*(u0*math.log(u0/x) + ou0*math.log(ou0/y) + v0*math.log(v0/x) + ov0*math.log(ov0/y))
            G2 = 3.0*math.log(Pab) + 0.25*math.log(Paa) - 3.5*u0*math.log(V2) - 3.0*v0*math.log(W2) - kl
            G2p = 3.0*dPab/Pab + 0.25*dPaa/Paa - 1.75*math.log(V2) + 1.5*math.log(W2) - 0.25*math.log((u0*ov0)/(ou0*v0))
            base[idx_x] += G2 + (G2p * G2p) * (x * y) / (4.0 * c_AA)
        for idx_u, (k_u, c_u) in enumerate(unis):
            Vu = float(tr["V_unis"][idx_u])
            h = y + Vu * x
            arg = (h ** k_u) - k_u * (1.0 - q_S) * Vu * x * (y ** (k_u - 1))
            base[idx_x] += (c_u / k_u) * (math.log(arg) - k_u * x * math.log(Vu))

    ks_Si = [1, 2, 6, 8, 12, 16, 24, 30, 50, 80, 110]
    ks_N = [8, 10, 14, 20, 30, 50, 80, 120, 150]
    used_fr = spec["rho1"] + (Fraction(13, 4) if use_rs else Fraction(0)) + sum(Fraction(c, k) for k, c in unis)
    budget_fr = Fraction(39991, 10000)  # strictly < 4*(1 - 1/5000) = 39992/10000!
    remS_f = float(budget_fr - used_fr) - 5e-5

    L_tN = np.array([tail_sur(M_N, x, q_N) for x in xs])[:, None]
    L_Si = np.array([[phi_indep(k, x, q_S) for k in ks_Si] for x in xs])
    L_N = np.array([[phi_indep(k, x, q_N) for k in ks_N] for x in xs])
    nSi, nN = len(ks_Si), len(ks_N)

    # Weight the slack by H_e(x) so small-x points get equal RELATIVE safety margin!
    A_ub = np.vstack([
        np.hstack([L_tN, L_Si, L_N, -H_vec[:, None]]),
        np.hstack([[0.0], np.ones(nSi), np.zeros(nN), [0.0]]),
        np.hstack([[1.0], np.zeros(nSi), np.ones(nN), [0.0]]),
        np.hstack([[-(M_N - 1) * (1.0 - q_N)], np.zeros(nSi + nN), [0.0]]),
    ])
    b_ub = np.concatenate([-base, [remS_f, float(budget_fr) - 1e-4, -alpha_min]])
    c_lp = np.zeros(1 + nSi + nN + 1); c_lp[-1] = 1.0
    res = linprog(c_lp, A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * (1 + nSi + nN) + [(None, None)], method="highs")
    assert res.success, f"LP failed for {spec['name']}"

    # Snap to clean exact Fractions (denominator 10000), rounding nearest then trimming if needed!
    DEN = 10000
    rho_tN_fr = Fraction(math.ceil(float(res.x[0]) * DEN), DEN)
    Si_fr = []
    for i, k_s in enumerate(ks_Si):
        n_int = round(float(res.x[1 + i]) * DEN)
        if n_int > 0:
            Si_fr.append((k_s, Fraction(n_int, DEN)))
    N_fr = []
    for i, k_n in enumerate(ks_N):
        n_int = round(float(res.x[1 + nSi + i]) * DEN)
        if n_int > 0:
            N_fr.append((k_n, Fraction(n_int, DEN)))

    tot_S = used_fr + sum(d for _, d in Si_fr)
    while tot_S > budget_fr:
        idx_max = max(range(len(Si_fr)), key=lambda i: Si_fr[i][1])
        k_m, d_m = Si_fr[idx_max]
        Si_fr[idx_max] = (k_m, d_m - Fraction(1, DEN))
        tot_S = used_fr + sum(d for _, d in Si_fr)
    tot_N = rho_tN_fr + sum(d for _, d in N_fr)
    while tot_N > budget_fr:
        idx_max = max(range(len(N_fr)), key=lambda i: N_fr[i][1])
        k_m, d_m = N_fr[idx_max]
        N_fr[idx_max] = (k_m, d_m - Fraction(1, DEN))
        tot_N = rho_tN_fr + sum(d for _, d in N_fr)
    assert tot_S <= budget_fr and tot_N <= budget_fr, f"Budget exceeded: S={tot_S}, N={tot_N}"
    return rho_tN_fr, Si_fr, N_fr, tot_S, tot_N, -float(res.x[-1])


def certify_single_theorem(spec: dict):
    t0 = time.time()
    rho_tN_fr, Si_fr, N_fr, tot_S, tot_N, lp_margin = build_rational_layout_via_lp(spec)

    p_N_fr = spec["p_N"]
    b_fr = spec["b"]
    rho1_fr = spec["rho1"]
    use_rs = spec["use_rs"]
    unis = spec["unis"]
    M_N = spec["M_N"]
    x_0_fr = Fraction(1, 5000)
    K_max = 5000
    x_hi_fr = Fraction(99, 100)

    # Exact 50-digit interval constants
    q_S_iv = iv.mpf(3) ** (-frac_to_iv(b_fr))
    q_N_iv = iv.mpf(3) ** (frac_to_iv(p_N_fr) - frac_to_iv(b_fr))
    c_S_iv = iv.mpf(1) - q_S_iv
    c_N_iv = iv.mpf(1) - q_N_iv

    layout_iv = {
        "q_S": q_S_iv,
        "q_N": q_N_iv,
        "rho1": frac_to_iv(rho1_fr),
        "use_rs": use_rs,
        "unis": [(k, c, frac_to_iv(Fraction(c, k))) for k, c in unis],
        "Si": [(k, frac_to_iv(d)) for k, d in Si_fr],
        "N": [(k, frac_to_iv(d)) for k, d in N_fr],
        "M_N": M_N,
        "rho_tN": frac_to_iv(rho_tN_fr),
    }
    layout_f = {
        "q_S": float(q_S_iv.mid),
        "rho1": float(rho1_fr),
        "use_rs": use_rs,
        "unis": [(k, c, c / k) for k, c in unis],
    }

    # --- REGION 1: Analytic near-zero bound (0, x_ana] ---
    # Using V=W=1 linear negative slopes beta_lin from Pool 1, RS-pairs P_AB, and uniform pools,
    # plus Norrell harmonic tail alpha_tail = rho_tN*(M_N-1)*(1-q_N) > 1:
    #   Phi(x) <= x * [-(alpha_tail - 1)*ln(1/x) + 1 - beta_lin + alpha_tail*H_{M_N-2}]
    alpha_iv = frac_to_iv(rho_tN_fr) * iv.mpf(M_N - 1) * c_N_iv
    assert alpha_iv.a > 1, f"Analytic tail requires alpha_tail > 1, got {alpha_iv}"
    H_M_iv = sum(iv.mpf(1) / iv.mpf(j) for j in range(1, M_N - 1))
    # Pick largest clean rational x_ana = 1/10^k (k >= 3) that passes strictly in 50-digit iv!
    x_ana_fr = None
    exp10 = None
    for k_pow in range(3, 25):
        cand = Fraction(1, 10 ** k_pow)
        xc_iv = frac_to_iv(cand)
        omx = iv.mpf(1) - xc_iv
        beta_lin = frac_to_iv(rho1_fr)
        if use_rs:
            beta_lin = beta_lin + iv.mpf(6) * omx
        for k_u, c_u in unis:
            beta_lin = beta_lin + iv.mpf(c_u) * (omx ** (k_u - 1))
        beta_lin = beta_lin * c_S_iv
        r1_check = -(alpha_iv - iv.mpf(1)) * (-iv.log(xc_iv)) + iv.mpf(1) - beta_lin + alpha_iv * H_M_iv
        if r1_check.b < 0:
            x_ana_fr = cand
            exp10 = -k_pow
            break
    assert x_ana_fr is not None, "Region 1 analytic check failed down to 1e-24!"

    # --- REGION 3: Analytic near-one bound [99/100, 1] ---
    xh_iv = frac_to_iv(x_hi_fr)
    He_xh = -xh_iv * iv.log(xh_iv) - (iv.mpf(1) - xh_iv) * iv.log(iv.mpf(1) - xh_iv)
    r3_check = He_xh + frac_to_iv(rho1_fr) * iv.log(iv.mpf(1) - xh_iv * c_S_iv)
    assert r3_check.b < 0, f"Region 3 analytic check failed: {r3_check}"

    # --- REGION 2: Adaptive 50-digit iv subdivision covering [x_ana, 99/100] ---
    grid_pts = [x_ana_fr]
    cur = x_ana_fr
    while cur < Fraction(1, 100):
        nxt = min(Fraction(1, 100), cur * 2)
        grid_pts.append(nxt)
        cur = nxt
    for num in range(5, 99, 4):
        grid_pts.append(Fraction(num, 100))
    if grid_pts[-1] != x_hi_fr:
        grid_pts.append(x_hi_fr)

    stack = [(grid_pts[i], grid_pts[i + 1]) for i in range(len(grid_pts) - 1)]
    stack.reverse()
    certified_boxes = []
    max_ub = -1e9

    while stack:
        xL, xR = stack.pop()
        xm = (xL + xR) / 2
        tr_fr = float_opt_trial_at_x(float(xm), layout_f)
        tr_iv = {
            "V1": frac_to_iv(tr_fr["V1"]),
            "V2": frac_to_iv(tr_fr["V2"]),
            "W2": frac_to_iv(tr_fr["W2"]),
            "lam0": frac_to_iv(tr_fr["lam0"]),
            "V_unis": [frac_to_iv(v) for v in tr_fr["V_unis"]],
        }
        # Verify u0, v0 in (0, 1) across the entire box; if not, shrink lam0 or bisect!
        ok = False
        ub = 1.0
        try:
            ok, ub = check_box_iv(xL, xR, layout_iv, tr_iv)
        except AssertionError:
            ok = False
        if ok:
            if ub > max_ub:
                max_ub = ub
            certified_boxes.append({
                "xL": frac_str(xL),
                "xR": frac_str(xR),
                "V1": frac_str(tr_fr["V1"]),
                "V2": frac_str(tr_fr["V2"]) if use_rs else None,
                "W2": frac_str(tr_fr["W2"]) if use_rs else None,
                "lam0": frac_str(tr_fr["lam0"]) if use_rs else None,
                "V_unis": [frac_str(v) for v in tr_fr["V_unis"]],
            })
        else:
            assert (xR - xL) > Fraction(1, 10**18), f"Interval failed to certify near x={float(xm)}: ub={ub}"
            stack.append((xm, xR))
            stack.append((xL, xm))

    # Compute exact integer divisibility period D so every pool size is an exact integer for m = D * l!
    def lcm(a, b):
        return a * b // math.gcd(a, b)

    D_int = 5000  # x_0 = 1/5000 -> a = x_0 * m in Z
    D_int = lcm(D_int, rho1_fr.denominator)
    if use_rs:
        D_int = lcm(D_int, 4)  # m/2, 3m, m/4 exact integers
    for k_u, c_u in unis:
        D_int = lcm(D_int, Fraction(c_u, k_u).denominator)
    for _, d_fr in Si_fr:
        D_int = lcm(D_int, d_fr.denominator)
    for _, d_fr in N_fr:
        D_int = lcm(D_int, d_fr.denominator)
    D_int = lcm(D_int, rho_tN_fr.denominator)

    dt = time.time() - t0
    print(f"  [CERTIFIED 50-DIGIT IV] {spec['id']:22s}: b < {float(b_fr):.4f} "
          f"| boxes={len(certified_boxes):3d} | x_ana=10^{exp10} | max_ub={max_ub:+.2e} "
          f"| D={D_int} | time={dt:.2f}s")

    return {
        "id": spec["id"],
        "name": spec["name"],
        "p_N": frac_str(p_N_fr),
        "b": frac_str(b_fr),
        "x_0": frac_str(x_0_fr),
        "K_max": K_max,
        "x_ana": frac_str(x_ana_fr),
        "x_hi": frac_str(x_hi_fr),
        "D_integrality_period": D_int,
        "rho1": frac_str(rho1_fr),
        "use_rs": use_rs,
        "unis": [[k, c] for k, c in unis],
        "Si": [[k, frac_str(d)] for k, d in Si_fr],
        "N": [[k, frac_str(d)] for k, d in N_fr],
        "M_N": M_N,
        "rho_tN": frac_str(rho_tN_fr),
        "total_S_density": frac_str(tot_S),
        "total_N_density": frac_str(tot_N),
        "n_boxes": len(certified_boxes),
        "max_box_upper_bound_float": max_ub,
        "boxes": certified_boxes,
    }


def main():
    t_all = time.time()
    print("=" * 84)
    print("COMPACT 50-DIGIT INTERVAL CERTIFICATE GENERATOR (ZERO GAP ON (0, 1], K_max = 5000)")
    print("=" * 84)

    # Exact rational inputs:
    # - Tang Prop. 6: p_N = 0.389886729 = 389886729 / 10^9 (strictly > exact log_3(y_0) = 0.3898867289...!)
    # - Hunt Round 2 Rung 1 (Lean-verified Zenodo 25018720): p_N = 0.401531 = 401531 / 10^6
    pN_tang = Fraction(389886729, 10**9)
    pN_hunt = Fraction(401531, 10**6)

    specs = [
        {
            "id": "combined_rs_primary",
            "name": "Combined (Tang Prop. 6) with RS-pairs(1/2, 7, 6) + AM-GM Lemma 12",
            "p_N": pN_tang,
            "b": Fraction(3993, 10000),
            "rho1": Fraction(19, 80),
            "use_rs": True,
            "unis": [(6, 2), (14, 2)],
            "M_N": 150,
            "alpha_min": 1.25,
        },
        {
            "id": "standalone_rs_primary",
            "name": "Standalone (Hunt R2 Rung 1) with RS-pairs(1/2, 7, 6) + AM-GM Lemma 12",
            "p_N": pN_hunt,
            "b": Fraction(4061, 10000),
            "rho1": Fraction(11, 50),
            "use_rs": True,
            "unis": [(7, 2), (16, 2)],
            "M_N": 180,
            "alpha_min": 1.25,
        },
        {
            "id": "combined_pure1pool",
            "name": "Combined (Tang Prop. 6) Pure 1-Pool (ZERO (A,B) split, ZERO Lemma 12)",
            "p_N": pN_tang,
            "b": Fraction(3998, 10000),
            "rho1": Fraction(1, 4),
            "use_rs": False,
            "unis": [(2, 6), (6, 2), (14, 2)],
            "M_N": 150,
            "alpha_min": 1.30,
        },
        {
            "id": "standalone_pure1pool",
            "name": "Standalone (Hunt R2 Rung 1) Pure 1-Pool (ZERO (A,B) split, ZERO Lemma 12)",
            "p_N": pN_hunt,
            "b": Fraction(4062, 10000),
            "rho1": Fraction(1, 4),
            "use_rs": False,
            "unis": [(2, 6), (6, 2), (14, 2)],
            "M_N": 180,
            "alpha_min": 1.30,
        },
    ]

    certs = [certify_single_theorem(sp) for sp in specs]
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vplus_compact_certificate.json")
    payload = {
        "description": "Compact 50-digit mpmath.iv certificates for Qutrit V_+ tetrahedral recursion (zero gap on (0, 1])",
        "mpmath_iv_dps": 50,
        "certificates": certs,
    }
    with open(out_path, "w") as f:
        json.dump(payload, f, indent=2)

    tot_boxes = sum(c["n_boxes"] for c in certs)
    print(f"\nSaved {len(certs)} certificates ({tot_boxes} total boxes) to {out_path}")
    print(f"Total generation + 50-digit verification time: {time.time() - t_all:.2f}s")


if __name__ == "__main__":
    main()
