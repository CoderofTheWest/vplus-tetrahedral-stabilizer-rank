#!/usr/bin/env python3
"""
Zero-Float Exact Rational Farkas Dual Certificate Generator & Verifier
for the Ternary Pair-Code Seeding Obstruction (Y_(0,1) = Y_(0,2) = 0)
across ALL integers d in [3, 22] plus d = 24, 28!

Theorem certified (100% in exact Python int / fractions.Fraction arithmetic — ZERO floats in verification!):
  Let y_0 in (2, 3) be the unique positive real root of y^3 - 3y - 6 = 0.
  For every d in {3, 4, ..., 22, 24, 28}, there exists an explicit sparse vector
  lambda in Q_{>= 0}^{|I_d|} such that:
    1. Exact rational bracket: y_lo < y_0 < y_hi (checked by y_lo^3 - 3 y_lo - 6 < 0 < y_hi^3 - 3 y_hi - 6).
    2. Exact-integer Complete Krawtchouk matrix M_int (computed in exact Z[omega], zero floats).
    3. Exact rational lower bounds c_j^- <= c_j(y_0) for every j in I_d.
    4. Exact nonnegativity: lambda_i >= 0 for all i in I_d.
    5. Exact dual feasibility (reduced costs):
         c_j^- - sum_i lambda_i * M_int[i][j] >= 0   for ALL j in I_d \ {(0,0), (0,1), (0,2)}.
    6. Exact strict obstruction:
         D_obj := c_0^- - sum_i lambda_i * M_int[i][0] > y_hi^{2d}.
  Hence for EVERY ternary linear code C <= F_3^d with Y_(0,1) = Y_(0,2) = 0,
    Z_{C^perp}^{pair}(y_0) / y_0^{2d} >= D_obj / y_hi^{2d} > 1.

Outputs:
  - pair_code_farkas_duals.json (compact exact rational dual certificates: sparse [idx, num, den])
  - Independently verifiable from scratch by verify_pair_code_duals_standalone.py (ZERO numpy/scipy/floats!).
"""
import json
import os
import time
from fractions import Fraction
import mpmath as mp
import numpy as np
from scipy.optimize import linprog


def exact_y0_bracket():
    """
    Compute exact rational bracket y_lo < y_0 < y_hi with width 10^{-20},
    verified in pure exact Fraction arithmetic via f(y) = y^3 - 3y - 6!
    """
    D = 10 ** 20
    lo, hi = 2 * D, 3 * D
    while hi - lo > 1:
        mid = (lo + hi) // 2
        # Check (mid/D)^3 - 3*(mid/D) - 6 < 0  <=>  mid^3 - 3*mid*D^2 - 6*D^3 < 0
        if mid ** 3 - 3 * mid * (D ** 2) - 6 * (D ** 3) < 0:
            lo = mid
        else:
            hi = mid
    y_lo = Fraction(lo, D)
    y_hi = Fraction(hi, D)
    assert Fraction(2) < y_lo < y_hi < Fraction(3)
    assert y_lo ** 3 - 3 * y_lo - 6 < 0
    assert y_hi ** 3 - 3 * y_hi - 6 > 0
    return y_lo, y_hi


def exact_krawtchouk_int(d: int):
    """
    Build the exact-integer Complete Krawtchouk matrix M_int for F_3^d
    using exact Eisenstein integer Z[omega] polynomial multiplication (ZERO floats!).
    """
    def mul_linear(PA, PB, deg, c0a, c0b, c1a, c1b, c2a, c2b):
        nd = deg + 1
        RA = [[0] * (nd + 1 - i) for i in range(nd + 1)]
        RB = [[0] * (nd + 1 - i) for i in range(nd + 1)]
        for i in range(deg + 1):
            rowA = PA[i]
            rowB = PB[i]
            for j in range(deg + 1 - i):
                a = rowA[j]
                b = rowB[j]
                if a == 0 and b == 0:
                    continue
                RA[i][j] += a * c0a - b * c0b
                RB[i][j] += a * c0b + b * c0a - b * c0b
                RA[i + 1][j] += a * c1a - b * c1b
                RB[i + 1][j] += a * c1b + b * c1a - b * c1b
                RA[i][j + 1] += a * c2a - b * c2b
                RB[i][j + 1] += a * c2b + b * c2a - b * c2b
        return RA, RB

    pairs = [(p, q) for p in range(d + 1) for q in range(p, d + 1 - p)]
    nvars = len(pairs)
    col_of = {pq: j for j, pq in enumerate(pairs)}
    M_int = [[0] * nvars for _ in range(nvars)]

    C_pows = [([[1]], [[0]])]
    for r in range(d):
        PA, PB = C_pows[-1]
        C_pows.append(mul_linear(PA, PB, r, 1, 0, 1, 0, 1, 0))

    for r in range(d + 1):
        rem = d - r
        PA, PB = C_pows[r]
        deg = r
        for p in range(rem // 2 + 1):
            if p > 0:
                PA, PB = mul_linear(PA, PB, deg, 1, 0, 0, 1, -1, -1)
                deg += 1
                PA, PB = mul_linear(PA, PB, deg, 1, 0, -1, -1, 0, 1)
                deg += 1
            q = rem - p
            QA, QB = PA, PB
            qdeg = deg
            for _ in range(q - p):
                QA, QB = mul_linear(QA, QB, qdeg, 1, 0, -1, -1, 0, 1)
                qdeg += 1
            assert qdeg == d
            j = col_of[(p, q)]
            if p == q:
                for i, (a, b) in enumerate(pairs):
                    va, vb = QA[a][b], QB[a][b]
                    assert vb == 0
                    M_int[i][j] = va
            else:
                for i, (a, b) in enumerate(pairs):
                    va, vb = QA[a][b], QB[a][b]
                    M_int[i][j] = 2 * va - vb
    return pairs, M_int


def exact_c_lower_bounds(d: int, pairs, y_lo: Fraction, y_hi: Fraction):
    """
    Exact rational lower bounds c_j^- <= c_j(y_0) for all j in I_d.
    Since |c_j(y)| = mult * (2y+1)^{d-p-q} * (y-1)^{p+q} * |tau| is strictly increasing on [2, 3]:
      - if sign(c_j) > 0: c_j(y_0) >= c_j(y_lo)
      - if sign(c_j) < 0: c_j(y_0) >= c_j(y_hi)
    """
    a_lo, a_hi = 2 * y_lo + 1, 2 * y_hi + 1
    b_lo, b_hi = y_lo - 1, y_hi - 1  # positive magnitudes of -(y-1)
    a_lo_p = [Fraction(1)] * (d + 1)
    a_hi_p = [Fraction(1)] * (d + 1)
    b_lo_p = [Fraction(1)] * (d + 1)
    b_hi_p = [Fraction(1)] * (d + 1)
    for k in range(1, d + 1):
        a_lo_p[k] = a_lo_p[k - 1] * a_lo
        a_hi_p[k] = a_hi_p[k - 1] * a_hi
        b_lo_p[k] = b_lo_p[k - 1] * b_lo
        b_hi_p[k] = b_hi_p[k - 1] * b_hi

    c_lo = []
    for p, q in pairs:
        mult = 1 if p == q else 2
        tau = Fraction(1) if (p - q) % 3 == 0 else Fraction(-1, 2)
        sgn_b = -1 if ((p + q) % 2 == 1) else 1
        sgn_tot = sgn_b * (1 if tau > 0 else -1)
        mag_tau = abs(tau)
        if sgn_tot > 0:
            val = mult * a_lo_p[d - p - q] * b_lo_p[p + q] * mag_tau
        else:
            val = -(mult * a_hi_p[d - p - q] * b_hi_p[p + q] * mag_tau)
        c_lo.append(val)
    return c_lo


def solve_and_certify_dual(d: int, y_lo: Fraction, y_hi: Fraction):
    """
    Solve the DUAL LP in HiGHS with an interior slack margin, rationalize lambda >= 0
    to exact Fractions, and verify 100% in exact Fraction arithmetic (ZERO floats!).
    """
    t0 = time.time()
    pairs, M_int = exact_krawtchouk_int(d)
    n = len(pairs)
    assert pairs[0] == (0, 0)
    c_lo = exact_c_lower_bounds(d, pairs, y_lo, y_hi)
    y_hi_2d = y_hi ** (2 * d)

    # Free primal columns: all j except (0,0), (0,1), (0,2)
    free_cols = [j for j, pq in enumerate(pairs) if pq not in ((0, 0), (0, 1), (0, 2))]

    # Exact dual LP:
    #   minimize   sum_i M_{i,0} * lambda_i
    #   subject to sum_i M_{i,j} * lambda_i <= c_j^-   for all j in free_cols
    #              lambda_i >= 0
    # Wait: |c_j^-| spans ~14+ orders of magnitude at d >= 22 (from (2y+1)^d down to (y-1)^d),
    # so we FIRST normalize each constraint j by |c_j^-| (making every RHS exactly +1 or -1!),
    # and THEN apply Ruiz equilibration (row/col inf-norm scaling) on A_raw so HiGHS sees
    # well-conditioned O(1) entries across all rows and columns even at d = 28!
    M_f = np.array(M_int, dtype=np.float64)
    c_f = np.array([float(v) for v in c_lo], dtype=np.float64)
    abs_c_free = np.abs(c_f[free_cols])
    assert np.all(abs_c_free > 0.0)

    # Row-normalize A_dual by abs_c_free -> RHS is strictly sgn(c_j^-) in {-1.0, +1.0}
    A_raw = M_f[:, free_cols].T / abs_c_free[:, None]   # shape (m_free, n)
    b_raw = np.sign(c_f[free_cols])                      # exact {-1.0, +1.0}
    c_raw = M_f[:, 0].copy()                             # objective coeffs on lambda_i

    # Ruiz equilibration: find positive diagonal scalings D_r (m_free,) and D_c (n,)
    # such that A_eq = diag(D_r) @ A_raw @ diag(D_c) has ~unit inf-norm on rows & cols.
    # Substituting lambda = D_c * z:
    #   min  (c_raw * D_c)^T z
    #   s.t. (D_r[:,None] * A_raw * D_c[None,:]) z <= D_r * b_raw,   z >= 0.
    D_r = np.ones(len(free_cols), dtype=np.float64)
    D_c = np.ones(n, dtype=np.float64)
    A_eq = A_raw.copy()
    for _ in range(15):
        r_norm = np.max(np.abs(A_eq), axis=1)
        r_norm[r_norm == 0.0] = 1.0
        dr = 1.0 / np.sqrt(r_norm)
        D_r *= dr
        A_eq *= dr[:, None]

        c_norm_col = np.max(np.abs(A_eq), axis=0)
        c_norm_col[c_norm_col == 0.0] = 1.0
        dc = 1.0 / np.sqrt(c_norm_col)
        D_c *= dc
        A_eq *= dc[None, :]

    c_eq = c_raw * D_c
    c_eq_scale = max(float(np.max(np.abs(c_eq))), 1.0)
    c_eq /= c_eq_scale
    b_eq_base = D_r * b_raw

    cert_lambda = None
    cert_ratio_f = None
    cert_D_obj = None

    # Try progressive interior margins in normalized (O(1)) coordinates + cutting-plane tightening!
    for eps_rel in [1e-4, 1e-5, 1e-6, 1e-8, 1e-10, 1e-12, 0.0]:
        b_eq = b_eq_base - eps_rel * D_r
        for cut_round in range(8):
            res = linprog(c_eq, A_ub=A_eq, b_ub=b_eq, bounds=(0.0, None), method="highs")
            if not res.success:
                break

            lam_raw = res.x * D_c
            last_violations = None
            for max_den in [10**6, 10**9, 10**12, 10**16, None]:
                lam_sparse = []
                for i, val in enumerate(lam_raw):
                    if val > 0.0:
                        fr = Fraction(float(val)) if max_den is None else Fraction(float(val)).limit_denominator(max_den)
                        if fr > 0:
                            lam_sparse.append((i, fr))

                dot0 = sum(fr * M_int[i][0] for i, fr in lam_sparse)
                D_obj = c_lo[0] - dot0
                if D_obj <= y_hi_2d:
                    continue

                violations = []
                for idx_f, j in enumerate(free_cols):
                    dotj = sum(fr * M_int[i][j] for i, fr in lam_sparse)
                    rc = c_lo[j] - dotj
                    if rc < 0:
                        violations.append((idx_f, rc))
                last_violations = violations
                if not violations:
                    cert_lambda = lam_sparse
                    cert_D_obj = D_obj
                    cert_ratio_f = float(D_obj / y_hi_2d)
                    break
            if cert_lambda is not None:
                break
            if not last_violations:
                break  # D_obj was too small at this eps_rel; try smaller eps_rel!
            for idx_f, rc in last_violations:
                j = free_cols[idx_f]
                slack_shift = max(1e-11, 4.0 * float(-rc) / abs_c_free[idx_f])
                b_eq[idx_f] -= slack_shift * D_r[idx_f]
        if cert_lambda is not None:
            break

    # Fallback for large d (e.g. d >= 26) where alternating-sign Krawtchouk cancellation exceeds float64:
    # Extract the optimal simplex basis (B_rows, J_act) from HiGHS and solve the square active system
    # in 60-digit mpmath arithmetic, then convert to exact Fractions and verify strictly in Q!
    if cert_lambda is None:
        for eps_mp in [1e-4, 1e-5, 1e-6]:
            res = linprog(c_eq, A_ub=A_eq, b_ub=D_r * (b_raw - eps_mp), bounds=(0.0, None), method="highs")
            if not res.success:
                continue
            B_rows = [i for i, v in enumerate(res.x) if v > 1e-12]
            marg = -res.ineqlin.marginals
            J_act = [idx_f for idx_f, m in enumerate(marg) if m > 1e-12]
            if len(B_rows) != len(J_act) or len(B_rows) == 0:
                continue
            mp.mp.dps = 60
            k = len(B_rows)
            A_mp = mp.matrix([[mp.mpf(M_int[B_rows[col]][free_cols[J_act[row]]]) for col in range(k)] for row in range(k)])
            eps_shift = mp.mpf(str(eps_mp * 0.1))
            rhs_list = []
            for idx_f in J_act:
                cj = c_lo[free_cols[idx_f]]
                cj_mp = mp.mpf(cj.numerator) / mp.mpf(cj.denominator)
                rhs_list.append(cj_mp - eps_shift * abs(cj_mp))
            sol = mp.lu_solve(A_mp, mp.matrix(rhs_list))
            if min(sol) <= 0:
                continue
            for n_digits in [25, 35, 45]:
                lam_sparse = [(B_rows[idx_b], Fraction(mp.nstr(sol[idx_b], n_digits))) for idx_b in range(k)]
                if any(fr <= 0 for _, fr in lam_sparse):
                    continue
                D_obj = c_lo[0] - sum(fr * M_int[i][0] for i, fr in lam_sparse)
                if D_obj <= y_hi_2d:
                    continue
                if all(c_lo[j] - sum(fr * M_int[i][j] for i, fr in lam_sparse) >= 0 for j in free_cols):
                    cert_lambda = lam_sparse
                    cert_D_obj = D_obj
                    cert_ratio_f = float(D_obj / y_hi_2d)
                    break
            if cert_lambda is not None:
                break

    assert cert_lambda is not None, f"Failed to produce exact rational Farkas dual at d={d}!"
    dt = time.time() - t0
    print(f"  [EXACT Q-FARKAS VERIFIED] d={d:2d} (|I_d|={n:3d}, nnz={len(cert_lambda):3d}): "
          f"D_obj / y_hi^(2d) = {cert_ratio_f:.10f} > 1  (time={dt:.2f}s)")
    return {
        "d": d,
        "n_pairs": n,
        "nnz": len(cert_lambda),
        "ratio_lower_bound_float": cert_ratio_f,
        "D_obj_gt_y_hi_2d": True,
        "lambda_sparse": [[i, fr.numerator, fr.denominator] for i, fr in cert_lambda],
    }


def main():
    t_start = time.time()
    print("=" * 78)
    print("ZERO-FLOAT EXACT RATIONAL FARKAS DUAL CERTIFICATES (Y_(0,1) = Y_(0,2) = 0)")
    print("=" * 78)
    y_lo, y_hi = exact_y0_bracket()
    print(f"Exact rational bracket on y_0 (y^3 = 3y + 6):")
    print(f"  y_lo = {y_lo.numerator} / {y_lo.denominator}  (~ {float(y_lo):.18f})")
    print(f"  y_hi = {y_hi.numerator} / {y_hi.denominator}  (~ {float(y_hi):.18f})")
    print(f"  Verified exact: y_lo^3 - 3*y_lo - 6 < 0 < y_hi^3 - 3*y_hi - 6.\n")

    ds = list(range(3, 23)) + [24, 28]
    certs = []
    for d in ds:
        certs.append(solve_and_certify_dual(d, y_lo, y_hi))

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pair_code_farkas_duals.json")
    payload = {
        "theorem": "Exact Rational Farkas Dual Obstruction for Ternary Pair-Code Seeds (Y_(0,1)=Y_(0,2)=0)",
        "y_lo": [y_lo.numerator, y_lo.denominator],
        "y_hi": [y_hi.numerator, y_hi.denominator],
        "degrees_certified": ds,
        "certificates": certs,
    }
    with open(out_path, "w") as f:
        json.dump(payload, f, indent=2)

    min_r = min(c["ratio_lower_bound_float"] for c in certs)
    print(f"\nSaved {len(certs)} exact rational Farkas dual certificates to {out_path}")
    print(f"Minimum certified lower bound D_obj / y_hi^(2d) across all {len(certs)} lengths: {min_r:.10f} > 1")
    print(f"Total runtime: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()
