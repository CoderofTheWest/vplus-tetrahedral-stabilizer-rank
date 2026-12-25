#!/usr/bin/env python3
"""
Standalone 50-Digit Interval Verifier for vplus_compact_certificate.json.

Imports ONLY stdlib (json, math, os, time, fractions) + mpmath (NO numpy, NO scipy).
Recomputes and verifies from scratch for every certificate in the JSON:
  1. Exact rational budget checks: total_S <= 4*(1 - x_0), total_N <= 4*(1 - x_0),
     exact tail-cap monotonicity K_max >= ceil(1/x_0) - 1, and exact integrality period D.
  2. Region 1 (x in (0, x_ana]): 5-line elementary analytic harmonic-tail check in 50-digit iv.
  3. Region 2 (x in [x_ana, x_hi]): exact gapless tiling xL_0 == x_ana, xR_{i} == xL_{i+1},
     xR_{last} == x_hi, Lemma 12 hypotheses (V2, W2 >= q_S, AM-GM c_AA > 0, u0, v0 in (0,1)),
     and strict negativity Psi(x) < 0 via 50-digit IvDual centered MVT / direct iv on every box.
  4. Region 3 (x in [x_hi, 1]): 1-line decreasing-function endpoint check at x = x_hi in 50-digit iv.
"""
import json
import math
import os
import time
from fractions import Fraction
from mpmath import iv

iv.dps = 50


class IvDual:
    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v = v if isinstance(v, iv.mpf) else iv.mpf(v)
        self.d = iv.mpf(0) if d is None else (d if isinstance(d, iv.mpf) else iv.mpf(d))

    def __add__(self, o):
        return IvDual(self.v + o.v, self.d + o.d) if isinstance(o, IvDual) else IvDual(self.v + o, self.d)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        return IvDual(self.v - o.v, self.d - o.d) if isinstance(o, IvDual) else IvDual(self.v - o, self.d)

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
            assert o.v.a > 0 or o.v.b < 0
            return IvDual(self.v / o.v, (self.d * o.v - self.v * o.d) / (o.v * o.v))
        c = o if isinstance(o, iv.mpf) else iv.mpf(o)
        return IvDual(self.v / c, self.d / c)


def d_log(a: IvDual) -> IvDual:
    assert a.v.a > 0, f"log domain violation: {a.v}"
    return IvDual(iv.log(a.v), a.d / a.v)


def d_pow_int(a: IvDual, n: int) -> IvDual:
    if n == 0:
        return IvDual(iv.mpf(1), iv.mpf(0))
    if n == 1:
        return a
    v_nm1 = a.v ** (n - 1)
    return IvDual(v_nm1 * a.v, iv.mpf(n) * v_nm1 * a.d)


def parse_fr(s: str) -> Fraction:
    num, den = s.split("/")
    return Fraction(int(num), int(den))


def fr_iv(fr: Fraction) -> iv.mpf:
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def d_entropy(z: IvDual) -> IvDual:
    one = iv.mpf(1)
    oz = one - z.v
    assert z.v.a > 0 and oz.a > 0, f"entropy domain error: {z.v}"
    return IvDual(-(z.v * iv.log(z.v)) - oz * iv.log(oz), z.d * (iv.log(oz) - iv.log(z.v)))


def exact_tail_S_pt(x_pt: iv.mpf, M_N: int) -> iv.mpf:
    one = iv.mpf(1)
    y = one - x_pt
    s = iv.mpf(0)
    for j in range(M_N - 2, 0, -1):
        s = (s + (one / iv.mpf(j))) * y
    return -iv.log(x_pt) - s


def d_tail_xS(x_dual: IvDual, M_N: int) -> IvDual:
    one = iv.mpf(1)
    xL_pt, xR_pt = iv.mpf(x_dual.v.a), iv.mpf(x_dual.v.b)
    if x_dual.v.a == x_dual.v.b:
        S_iv = exact_tail_S_pt(xL_pt, M_N)
    else:
        S_hi = exact_tail_S_pt(xL_pt, M_N)
        S_lo = exact_tail_S_pt(xR_pt, M_N)
        S_iv = iv.mpf([S_lo.a, S_hi.b])
    y_iv = one - x_dual.v
    return IvDual(x_dual.v * S_iv, x_dual.d * (S_iv - (y_iv ** (M_N - 2))))


def eval_psi_ivdual(x_dual: IvDual, L: dict, tr: dict) -> IvDual:
    one = iv.mpf(1)
    half = iv.mpf(1) / 2
    q_S, q_N = L["q_S"], L["q_N"]
    c_S, c_N = one - q_S, one - q_N
    y_dual = (-x_dual) + one

    # Binary entropy H_e(x) (cancels identically with -KL in Pool 2 when use_rs=True)
    total = IvDual(iv.mpf(0), iv.mpf(0)) if L["use_rs"] else d_entropy(x_dual)

    # Pool 1: k=1 without replacement
    rho1, V1 = L["rho1"], tr["V1"]
    assert V1.a > 0
    total = total + (
        d_log(y_dual + x_dual * (q_S * V1)) * rho1
        + d_log(y_dual + x_dual * V1) * (one - rho1)
        - x_dual * iv.log(V1)
    )

    # Pool 2: RS-pairs(1/2, 7, 6) + exact 4-line AM-GM Lemma 12
    if L["use_rs"]:
        V2, W2, lam0 = tr["V2"], tr["W2"], tr["lam0"]
        assert V2.a >= q_S.b and W2.a >= q_S.b, "Lemma 12 requires V2, W2 >= q_S"
        max_V = V2 if V2.a >= 1 else (one / V2)
        c_AA = iv.mpf(1) / 8 - (c_S / (iv.mpf(4) * (one + q_S))) * max_V
        assert c_AA.a > 0, f"AM-GM c_AA <= 0: {c_AA}"

        ln_V2, ln_W2 = iv.log(V2), iv.log(W2)
        half_t0 = ((x_dual * lam0) * y_dual) * half
        u0 = x_dual + half_t0
        v0 = x_dual - half_t0
        ou0, ov0 = (-u0) + one, (-v0) + one
        assert u0.v.a > 0 and ou0.v.a > 0 and v0.v.a > 0 and ov0.v.a > 0

        Pab = (ou0 * ov0) + (u0 * ov0) * (q_S * V2) + (ou0 * v0) * (q_S * W2) + (u0 * v0) * (V2 * W2)
        dPab_dt = (
            ov0 * (q_S * V2 - one) + v0 * (V2 * W2 - q_S * W2)
            - (ou0 * (q_S * W2 - one) + u0 * (V2 * W2 - q_S * V2))
        ) * half
        Paa = (ou0 * ou0) + (u0 * ou0) * (iv.mpf(2) * q_S * V2) + (u0 * u0) * (V2 * V2)
        dPaa_dt = ou0 * (q_S * V2 - one) + u0 * (V2 * V2 - q_S * V2)

        G2_plus_He = (
            d_log(Pab) * iv.mpf(3)
            + d_log(Paa) * (iv.mpf(1) / 4)
            - u0 * ((iv.mpf(7) / 2) * ln_V2)
            - v0 * (iv.mpf(3) * ln_W2)
            + (d_entropy(u0) + d_entropy(v0)) * half
        )
        G2p = (
            (dPab_dt / Pab) * iv.mpf(3)
            + (dPaa_dt / Paa) * (iv.mpf(1) / 4)
            - (iv.mpf(7) / 4) * ln_V2
            + (iv.mpf(3) / 2) * ln_W2
            - (d_log(u0) + d_log(ov0) - d_log(ou0) - d_log(v0)) * (iv.mpf(1) / 4)
        )
        total = total + G2_plus_He + (G2p * G2p) * (x_dual * y_dual) * (one / (iv.mpf(4) * c_AA))

    # Uniform shuffled pools
    for idx_u, (k_u, dens_u) in enumerate(L["unis"]):
        Vu = tr["V_unis"][idx_u]
        assert Vu.a > 0
        h = y_dual + x_dual * Vu
        arg = d_pow_int(h, k_u) - (x_dual * d_pow_int(y_dual, k_u - 1)) * (iv.mpf(k_u) * c_S * Vu)
        total = total + (d_log(arg) - x_dual * (iv.mpf(k_u) * iv.log(Vu))) * dens_u

    # Independent Stabilizer pools
    for k_s, dens_s in L["Si"]:
        arg = (-(x_dual * c_S)) + one if k_s == 1 else (-(x_dual * d_pow_int(y_dual, k_s - 1)) * (iv.mpf(k_s) * c_S)) + one
        total = total + d_log(arg) * dens_s

    # Independent Norrell pools
    for k_n, dens_n in L["N"]:
        arg = (-(x_dual * c_N)) + one if k_n == 1 else (-(x_dual * d_pow_int(y_dual, k_n - 1)) * (iv.mpf(k_n) * c_N)) + one
        total = total + d_log(arg) * dens_n

    # Random-arity Norrell harmonic tail (M_N .. K_max)
    M_N = L["M_N"]
    total = total - d_tail_xS(x_dual, M_N) * (c_N * L["rho_tN"] * iv.mpf(M_N - 1))
    return total


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "vplus_compact_certificate.json")
    with open(cert_path) as f:
        data = json.load(f)

    print("=" * 84)
    print("STANDALONE 50-DIGIT INTERVAL VERIFIER (ZERO NUMPY/SCIPY, ZERO GAP ON (0, 1])")
    print("=" * 84)

    for cert in data["certificates"]:
        tc = time.time()
        p_N_fr = parse_fr(cert["p_N"])
        b_fr = parse_fr(cert["b"])
        x_0_fr = parse_fr(cert["x_0"])
        K_max = int(cert["K_max"])
        x_ana_fr = parse_fr(cert["x_ana"])
        x_hi_fr = parse_fr(cert["x_hi"])
        D_int = int(cert["D_integrality_period"])
        rho1_fr = parse_fr(cert["rho1"])
        use_rs = bool(cert["use_rs"])
        unis_raw = [(int(k), int(c)) for k, c in cert["unis"]]
        Si_raw = [(int(k), parse_fr(d)) for k, d in cert["Si"]]
        N_raw = [(int(k), parse_fr(d)) for k, d in cert["N"]]
        M_N = int(cert["M_N"])
        rho_tN_fr = parse_fr(cert["rho_tN"])

        # 1. Exact rational budget, monotonicity, and integer-copy divisibility checks!
        avail = Fraction(4) * (Fraction(1) - x_0_fr)
        assert Fraction(0) < x_0_fr < Fraction(1)
        assert Fraction(K_max) >= Fraction(1) / x_0_fr - Fraction(1), "K_max too small for tail monotonicity!"
        assert Fraction(0) < rho1_fr < Fraction(1)
        assert all(c >= 1 and k >= 2 for k, c in unis_raw)
        assert all(k >= 1 and d > 0 for k, d in Si_raw)
        assert all(k >= 1 and d > 0 for k, d in N_raw)
        assert M_N >= 3 and M_N < K_max and rho_tN_fr > 0

        tot_S = rho1_fr + (Fraction(13, 4) if use_rs else Fraction(0)) + sum(Fraction(c, k) for k, c in unis_raw) + sum(d for _, d in Si_raw)
        tot_N = rho_tN_fr + sum(d for _, d in N_raw)
        assert tot_S <= avail, f"S budget exceeded: {tot_S} > {avail}"
        assert tot_N <= avail, f"N budget exceeded: {tot_N} > {avail}"

        # Check integrality period D_int makes EVERY block/slot/site count an exact integer!
        assert (x_0_fr * D_int).denominator == 1
        assert (rho1_fr * D_int).denominator == 1
        if use_rs:
            assert D_int % 4 == 0
        for k, c in unis_raw:
            assert (Fraction(c, k) * D_int).denominator == 1
        for _, d in Si_raw + N_raw:
            assert (d * D_int).denominator == 1
        assert (rho_tN_fr * D_int).denominator == 1

        # 50-digit iv constants
        q_S = iv.mpf(3) ** (-fr_iv(b_fr))
        q_N = iv.mpf(3) ** (fr_iv(p_N_fr) - fr_iv(b_fr))
        c_S = iv.mpf(1) - q_S
        c_N = iv.mpf(1) - q_N
        assert 0 < q_S.a and q_S.b < 1 and 0 < q_N.a and q_N.b < 1

        # 2. Region 1: (0, x_ana] elementary analytic harmonic-tail + V=W=1 linear-slope check!
        assert Fraction(0) < x_ana_fr < x_hi_fr < Fraction(1)
        alpha = fr_iv(rho_tN_fr) * iv.mpf(M_N - 1) * c_N
        assert alpha.a > 1, f"alpha <= 1: {alpha}"
        H_M = sum(iv.mpf(1) / iv.mpf(j) for j in range(1, M_N - 1))
        xa_iv = fr_iv(x_ana_fr)
        omx = iv.mpf(1) - xa_iv
        beta_lin = fr_iv(rho1_fr)
        if use_rs:
            beta_lin = beta_lin + iv.mpf(6) * omx
        for k_u, c_u in unis_raw:
            beta_lin = beta_lin + iv.mpf(c_u) * (omx ** (k_u - 1))
        beta_lin = beta_lin * c_S
        r1 = -(alpha - iv.mpf(1)) * (-iv.log(xa_iv)) + iv.mpf(1) - beta_lin + alpha * H_M
        assert r1.b < 0, f"Region 1 failed: {r1}"

        # 3. Region 3: [x_hi, 1] decreasing-function endpoint check!
        assert x_hi_fr >= Fraction(1, 2)
        xh = fr_iv(x_hi_fr)
        He_xh = -xh * iv.log(xh) - (iv.mpf(1) - xh) * iv.log(iv.mpf(1) - xh)
        r3 = He_xh + fr_iv(rho1_fr) * iv.log(iv.mpf(1) - xh * c_S)
        assert r3.b < 0, f"Region 3 failed: {r3}"

        # 4. Region 2: [x_ana, x_hi] gapless 50-digit iv tiling!
        L_iv = {
            "q_S": q_S, "q_N": q_N, "rho1": fr_iv(rho1_fr), "use_rs": use_rs,
            "unis": [(k, fr_iv(Fraction(c, k))) for k, c in unis_raw],
            "Si": [(k, fr_iv(d)) for k, d in Si_raw],
            "N": [(k, fr_iv(d)) for k, d in N_raw],
            "M_N": M_N, "rho_tN": fr_iv(rho_tN_fr),
        }
        boxes = cert["boxes"]
        assert len(boxes) > 0
        prev_R = x_ana_fr
        max_ub = None
        for idx_b, box in enumerate(boxes):
            xL = parse_fr(box["xL"])
            xR = parse_fr(box["xR"])
            assert xL == prev_R and xL < xR, f"Tiling gap/overlap at box {idx_b}: {xL} vs {prev_R}"
            prev_R = xR

            tr = {
                "V1": fr_iv(parse_fr(box["V1"])),
                "V2": fr_iv(parse_fr(box["V2"])) if use_rs else None,
                "W2": fr_iv(parse_fr(box["W2"])) if use_rs else None,
                "lam0": fr_iv(parse_fr(box["lam0"])) if use_rs else None,
                "V_unis": [fr_iv(parse_fr(s)) for s in box["V_unis"]],
            }
            assert len(tr["V_unis"]) == len(unis_raw)

            xm = (xL + xR) / 2
            hw = fr_iv((xR - xL) / 2)
            X_iv = iv.mpf([fr_iv(xL).a, fr_iv(xR).b])
            res_X = eval_psi_ivdual(IvDual(X_iv, iv.mpf(1)), L_iv, tr)
            res_m = eval_psi_ivdual(IvDual(fr_iv(xm), iv.mpf(1)), L_iv, tr)
            max_abs_d = max(abs(res_X.d.a), abs(res_X.d.b))
            ub = min(res_X.v.b, (res_m.v + hw * iv.mpf(max_abs_d)).b)
            assert ub < 0, f"Box {idx_b} [{xL}, {xR}] NOT strictly negative: ub={ub}"
            if max_ub is None or ub > max_ub:
                max_ub = ub

        assert prev_R == x_hi_fr, f"Tiling ended at {prev_R} != {x_hi_fr}"
        print(f"  [PASS] {cert['id']:22s}: b < {float(b_fr):.4f} | boxes={len(boxes):3d} "
              f"| S={float(tot_S):.4f}, N={float(tot_N):.4f} <= {float(avail):.4f} "
              f"| R1={float(r1.b):+.2e}, R2_max={float(max_ub):+.2e}, R3={float(r3.b):+.2e} "
              f"| time={time.time()-tc:.2f}s")

    print(f"\nALL {len(data['certificates'])} COMPACT 50-DIGIT INTERVAL CERTIFICATES VERIFIED IN {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
