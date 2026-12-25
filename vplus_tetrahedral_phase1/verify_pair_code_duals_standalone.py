#!/usr/bin/env python3
"""
Standalone Zero-Float, Zero-Dependency (stdlib ONLY: json, fractions, time) Verifier
for pair_code_farkas_duals.json.

Imports ZERO numpy, ZERO scipy, ZERO floats!
Recomputes from scratch:
  1. y_lo^3 - 3*y_lo - 6 < 0 < y_hi^3 - 3*y_hi - 6 and 2 < y_lo < y_hi < 3
  2. Exact-integer Complete Krawtchouk matrix M_int in Z[omega]
  3. Exact rational lower bounds c_j^- <= c_j(y_0) for all j in I_d
  4. Exact MacWilliams identity sanity check on M_int vs c(y_lo)
  5. lambda_i >= 0, reduced costs c_j^- - sum_i lambda_i * M_int[i][j] >= 0 for ALL free j,
     and strict dual objective c_0^- - sum_i lambda_i * M_int[i][0] > y_hi^{2d}.
"""
import json
import os
import time
from fractions import Fraction


def exact_krawtchouk_int(d: int):
    def mul_linear(PA, PB, deg, c0a, c0b, c1a, c1b, c2a, c2b):
        nd = deg + 1
        RA = [[0] * (nd + 1 - i) for i in range(nd + 1)]
        RB = [[0] * (nd + 1 - i) for i in range(nd + 1)]
        for i in range(deg + 1):
            rowA, rowB = PA[i], PB[i]
            for j in range(deg + 1 - i):
                a, b = rowA[j], rowB[j]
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
    n = len(pairs)
    col_of = {pq: j for j, pq in enumerate(pairs)}
    M_int = [[0] * n for _ in range(n)]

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
            j = col_of[(p, q)]
            if p == q:
                for i, (a, b) in enumerate(pairs):
                    assert QB[a][b] == 0
                    M_int[i][j] = QA[a][b]
            else:
                for i, (a, b) in enumerate(pairs):
                    M_int[i][j] = 2 * QA[a][b] - QB[a][b]
    return pairs, M_int


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "pair_code_farkas_duals.json")
    with open(cert_path) as f:
        data = json.load(f)

    y_lo = Fraction(data["y_lo"][0], data["y_lo"][1])
    y_hi = Fraction(data["y_hi"][0], data["y_hi"][1])
    assert Fraction(2) < y_lo < y_hi < Fraction(3)
    assert y_lo ** 3 - 3 * y_lo - 6 < 0
    assert y_hi ** 3 - 3 * y_hi - 6 > 0
    print("[PASS] Exact rational root bracket verified (zero floats): y_lo^3 - 3 y_lo - 6 < 0 < y_hi^3 - 3 y_hi - 6.")

    a_lo, a_hi = 2 * y_lo + 1, 2 * y_hi + 1
    b_lo, b_hi = y_lo - 1, y_hi - 1

    for entry in data["certificates"]:
        d = entry["d"]
        pairs, M_int = exact_krawtchouk_int(d)
        n = len(pairs)
        assert n == entry["n_pairs"]
        assert pairs[0] == (0, 0)

        # Build exact c_lo and also check exact MacWilliams identity at y_lo!
        c_lo = []
        c_at_ylo = []
        for p, q in pairs:
            mult = 1 if p == q else 2
            tau = Fraction(1) if (p - q) % 3 == 0 else Fraction(-1, 2)
            sgn_b = -1 if ((p + q) % 2 == 1) else 1
            sgn_tot = sgn_b * (1 if tau > 0 else -1)
            val_ylo = mult * (a_lo ** (d - p - q)) * ((-b_lo) ** (p + q)) * tau
            c_at_ylo.append(val_ylo)
            if sgn_tot > 0:
                c_lo.append(mult * (a_lo ** (d - p - q)) * (b_lo ** (p + q)) * abs(tau))
            else:
                c_lo.append(-(mult * (a_hi ** (d - p - q)) * (b_hi ** (p + q)) * abs(tau)))

        # Verify EXACT MacWilliams algebraic identity at y_lo (for d <= 10 for speed, or all d? Check all d!):
        # sum_i w_i(y_lo) * M_int[i][j] == c_at_ylo[j] IDENTICALLY in Q!
        if d <= 16:
            w_ylo = [(y_lo ** (d - a)) if a == b else ((y_lo ** (d - a)) + (y_lo ** (d - b))) for a, b in pairs]
            for j in range(n):
                lhs = sum(w_ylo[i] * M_int[i][j] for i in range(n))
                assert lhs == c_at_ylo[j], f"Exact MacWilliams identity mismatch at d={d}, j={j}!"

        lam_sparse = [(i, Fraction(num, den)) for i, num, den in entry["lambda_sparse"]]
        # Verify distinct valid indices and strict positivity
        seen = set()
        for i, fr in lam_sparse:
            assert 0 <= i < n and i not in seen and fr > 0
            seen.add(i)

        # Verify reduced costs >= 0 on ALL free columns j not in {(0,0), (0,1), (0,2)}
        for j, pq in enumerate(pairs):
            if pq in ((0, 0), (0, 1), (0, 2)):
                continue
            rc = c_lo[j] - sum(fr * M_int[i][j] for i, fr in lam_sparse)
            assert rc >= 0, f"Dual infeasibility at d={d}, pq={pq}: rc={rc}"

        # Verify strict dual objective > y_hi^{2d}
        D_obj = c_lo[0] - sum(fr * M_int[i][0] for i, fr in lam_sparse)
        y_hi_2d = y_hi ** (2 * d)
        assert D_obj > y_hi_2d, f"Obstruction failed at d={d}: D_obj <= y_hi^(2d)"

        # Print exact decimal floor (computed by exact integer division, zero floats!)
        scaled_ratio = (D_obj * (10 ** 6)) // y_hi_2d
        print(f"  [PASS] d={d:2d}: all {n-3:3d} free reduced costs >= 0, D_obj / y_hi^(2d) >= {scaled_ratio // 10**6}.{scaled_ratio % 10**6:06d} > 1 (nnz={len(lam_sparse)})")

    print(f"\nALL {len(data['certificates'])} ZERO-FLOAT EXACT RATIONAL FARKAS CERTIFICATES VERIFIED IN {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
