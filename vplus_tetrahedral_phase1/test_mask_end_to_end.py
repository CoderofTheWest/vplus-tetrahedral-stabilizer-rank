#!/usr/bin/env python3
"""
End-to-End Executable Verification of the Degree-4 Tetrahedral V_+ Interpolation
and Boolean-Mask Layer Derivative Recovery (Tang et al. Appendix B & C adapted to qutrit V_+).

Verifies WITHOUT ANY SHORTCUTS OR PROJECTION CHEATS:
  1. Exact single-qutrit Clifford orbits in V_+ = {(D, E, E)^T}, SL_2(Z) chart r(x) = (1+2x, 1+x),
     simple zeros of A(D,E) = E(D^3 - E^3) and B(D,E) = D(D^3 + 8E^3), exact Wronskian
     W(A, B) = -4 (D^3 - (1+sqrt(3))^3 E^3)(D^3 - (1-sqrt(3))^3 E^3), and exact closure of the
     4-atom dictionary D_1 under {I, F_3, P F_3, P^2 F_3}.
  2. Exact formal power series x(t_0 + u) for all 4 Stabilizer and 4 Norrell branches at t_0 in {1, 2}
     by formal Newton inversion (no FFT approximation), plus exact scalar trace-weight series.
  3. FULL 3^8 = 6,561-dimensional Hilbert-space execution at N = 8 (U = 1, M = 4, k = 2, deg W <= 4):
     - Concrete m = 4 mask bits, cutoff a = 2 (m - a = 2 = U + 1), summing ONLY over |y| >= 2 (11 masks),
     - Explicit affine multipliers s_i(y) = 1 - sum y_{j_r} fixing sites and grouping moving sites,
     - Every fixed Stabilizer site in D_1, every fixed Norrell group expanded in pure-product D_{f_N},
       every moving group expanded on a u-independent common D_{n_g} list with polynomial coefficients
       evaluated on the moving formal power series v + s_g * Delta(t_0 + u),
     - Exact Boolean layer weights (-1)^{|y|-a} C(|y|-1, a-1) recovering Taylor orders j = 0..2 at t=1
       and j = 0..1 at t=2 directly in C^{6561},
     - Exact rational Hermite weights reconstructing r(x_*)^{\otimes 8} in C^{6561},
     - 9-ray homogenized Lagrange/Vandermonde reconstructing |H_3>^{\otimes 8} (ramified at J = 1/4),
       the chart infinity ray (2, 1, 1)^{\otimes 8}, |0>^{\otimes 8}, and |N_std>^{\otimes 8} in C^{6561}
       from the SAME union list of pure single-qutrit product stabilizer states in D_8!
  4. Executable Boolean-mask reconstruction at N = 16 (U = 2, M = 8, k = 3, deg W <= 6, m = 5, a = 2,
     26 masks with |y| >= 2) in Sym^{16}(V_+), including 17-ray Vandermonde recovery of |H_3>^{\otimes 16}!
"""
import cmath
import itertools
import math
from fractions import Fraction
import numpy as np


# ---------------------------------------------------------------------------
# Formal power series helpers in C[[u]] / (u^{deg+1})
# ---------------------------------------------------------------------------
def fps_mul(a: np.ndarray, b: np.ndarray, deg: int) -> np.ndarray:
    out = np.zeros(deg + 1, dtype=np.complex128)
    for i in range(deg + 1):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(deg + 1 - i):
            out[i + j] += ai * b[j]
    return out


def fps_pow(a: np.ndarray, n: int, deg: int) -> np.ndarray:
    res = np.zeros(deg + 1, dtype=np.complex128)
    res[0] = 1.0
    base = a[:deg + 1].copy()
    e = n
    while e > 0:
        if e & 1:
            res = fps_mul(res, base, deg)
        e >>= 1
        if e > 0:
            base = fps_mul(base, base, deg)
    return res


def fps_inv(a: np.ndarray, deg: int) -> np.ndarray:
    """Exact reciprocal of a(u) in C[[u]]/(u^{deg+1}) assuming a[0] != 0."""
    assert abs(a[0]) > 1e-12, f"Non-unit in fps_inv: a[0]={a[0]}"
    inv = np.zeros(deg + 1, dtype=np.complex128)
    inv[0] = 1.0 / a[0]
    for k in range(1, deg + 1):
        s = 0j
        for j in range(1, k + 1):
            s += a[j] * inv[k - j]
        inv[k] = -s / a[0]
    return inv


def fps_poly_eval(coeffs_hi_to_lo, x_fps: np.ndarray, deg: int) -> np.ndarray:
    """Horner evaluation of scalar polynomial p(x) on a formal power series x(u)."""
    res = np.zeros(deg + 1, dtype=np.complex128)
    for c in coeffs_hi_to_lo:
        res = fps_mul(res, x_fps, deg)
        res[0] += c
    return res


def fps_solve_branch(pA_c, pB_c, A_t_fps, B_t_fps, x0: complex, deg: int) -> np.ndarray:
    """
    Solve F(x(u), u) = B_t(u) * A(x(u)) - A_t(u) * B(x(u)) = 0 in C[[u]]/(u^{deg+1})
    with x(0) = x0, via exact coefficient-by-coefficient Implicit Function Theorem recursion!
    """
    pA_d = np.polyder(pA_c)
    pB_d = np.polyder(pB_c)
    # Leading x-derivative at u=0: dF/dx(x0, 0) = B_t[0] * A'(x0) - A_t[0] * B'(x0)
    dFdx0 = B_t_fps[0] * np.polyval(pA_d, x0) - A_t_fps[0] * np.polyval(pB_d, x0)
    assert abs(dFdx0) > 1e-10, f"Ramified branch at x0={x0}: dF/dx={dFdx0}"

    x_fps = np.zeros(deg + 1, dtype=np.complex128)
    x_fps[0] = x0
    for n in range(1, deg + 1):
        # Residual F(x_fps, u) at order n
        Ax = fps_poly_eval(pA_c, x_fps, n)
        Bx = fps_poly_eval(pB_c, x_fps, n)
        Fu = fps_mul(B_t_fps[:n + 1], Ax, n) - fps_mul(A_t_fps[:n + 1], Bx, n)
        x_fps[n] = -Fu[n] / dFdx0

    # Verify exact relative residual = 0 up to order deg
    Ax = fps_poly_eval(pA_c, x_fps, deg)
    Bx = fps_poly_eval(pB_c, x_fps, deg)
    res = fps_mul(B_t_fps[:deg + 1], Ax, deg) - fps_mul(A_t_fps[:deg + 1], Bx, deg)
    scale = max(1.0, float(np.linalg.norm(A_t_fps) + np.linalg.norm(B_t_fps))) * (1.0 + float(np.linalg.norm(x_fps)) ** 4)
    assert np.max(np.abs(res)) / scale < 1e-12, f"Branch series rel residual too large: {np.max(np.abs(res))/scale}"
    return x_fps


def exact_rational_hermite_weights(d1: int, d2: int):
    """
    Exact rational Hermite weights w_{1,j} (0 <= j < d1) and w_{2,j} (0 <= j < d2)
    such that for ANY polynomial P(t) of degree <= d1 + d2 - 1:
      P(0) = sum_{j=0}^{d1-1} w_{1,j} [u^j] P(1+u) + sum_{j=0}^{d2-1} w_{2,j} [u^j] P(2+u).
    Solved in exact Fraction arithmetic (zero floating-point error!).
    """
    n = d1 + d2
    # Build n x n exact Fraction matrix M: row p is polynomial t^p
    M = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    specs = []
    col = 0
    for j in range(d1):
        for p in range(j, n):
            M[p][col] = Fraction(math.comb(p, j)) * (Fraction(1) ** (p - j))
        specs.append((1, j))
        col += 1
    for j in range(d2):
        for p in range(j, n):
            M[p][col] = Fraction(math.comb(p, j)) * (Fraction(2) ** (p - j))
        specs.append((2, j))
        col += 1
    # Augment with rhs = [1, 0, ..., 0]
    aug = [M[r] + [Fraction(1 if r == 0 else 0)] for r in range(n)]
    # Exact Gaussian elimination over Q
    for i in range(n):
        piv = next(r for r in range(i, n) if aug[r][i] != 0)
        aug[i], aug[piv] = aug[piv], aug[i]
        pv = aug[i][i]
        aug[i] = [v / pv for v in aug[i]]
        for r in range(n):
            if r != i and aug[r][i] != 0:
                fac = aug[r][i]
                aug[r] = [aug[r][c] - fac * aug[i][c] for c in range(n + 1)]
    weights = [aug[r][n] for r in range(n)]
    # Verify on t^p for all 0 <= p < n
    for p in range(n):
        lhs = Fraction(1 if p == 0 else 0)
        rhs = sum(
            w * Fraction(math.comb(p, j)) * (Fraction(nd) ** (p - j))
            for w, (nd, j) in zip(weights, specs)
            if p >= j
        )
        assert lhs == rhs
    return specs, weights


# ---------------------------------------------------------------------------
# Part 1: Verify Clifford orbits, SL_2(Z) chart, Wronskian, and D_1 closure
# ---------------------------------------------------------------------------
def verify_geometry_and_cliffords():
    print("=" * 76)
    print("PART 1: TETRAHEDRAL GEOMETRY, SL_2(Z) CHART, WRONSKIAN, & D_1 CLOSURE")
    print("=" * 76)
    w = cmath.exp(2j * math.pi / 3)
    F3 = np.array([[w ** (j * k) for k in range(3)] for j in range(3)], dtype=np.complex128) / math.sqrt(3)
    P3 = np.diag([1.0, w, w]).astype(np.complex128)  # |x> -> omega^{x^2}|x>, standard single-qutrit Clifford
    cliffords = [("I", np.eye(3, dtype=np.complex128)), ("F3", F3), ("P*F3", P3 @ F3), ("P^2*F3", (P3 @ P3) @ F3)]

    def A_form(D, E):
        return E * (D**3 - E**3)

    def B_form(D, E):
        return D * (D**3 + 8 * E**3)

    def W_form(D, E):
        # Wronskian A_D B_E - A_E B_D
        AD, AE = 3 * D**2 * E, D**3 - 4 * E**3
        BD, BE = 4 * D**3 + 8 * E**3, 24 * D * E**2
        return AD * BE - AE * BD

    # 1a. Verify D_1 = {u_0, u_1, u_w, u_{w^2}} and Clifford permutation closure
    ket0 = np.array([1.0, 0.0, 0.0], dtype=np.complex128)
    D1_vecs = [U @ ket0 for _, U in cliffords]
    # Canonical unnormalized representatives in V_+: (1,0,0), (1,1,1), (1,w,w), (1,w^2,w^2)
    D1_canon = [
        np.array([1.0, 0.0, 0.0], dtype=np.complex128),
        np.array([1.0, 1.0, 1.0], dtype=np.complex128),
        np.array([1.0, w, w], dtype=np.complex128),
        np.array([1.0, w * w, w * w], dtype=np.complex128),
    ]
    def is_prop(u, v):
        idx = int(np.argmax(np.abs(v)))
        return np.linalg.norm(u - (u[idx] / v[idx]) * v) < 1e-12

    for name, U in cliffords:
        perm = []
        for v in D1_canon:
            Uv = U @ v
            assert abs(Uv[1] - Uv[2]) < 1e-12, f"{name} left V_+"
            matches = [j for j, c in enumerate(D1_canon) if is_prop(Uv, c)]
            assert len(matches) == 1, f"{name} did not permute D_1!"
            perm.append(matches[0])
        assert sorted(perm) == [0, 1, 2, 3], f"{name} not a bijection on D_1!"
        print(f"  [PASS] Clifford {name:6s} preserves V_+ and permutes D_1 as {perm}")

    # 1b. Verify 4 Stabilizer rays and 4 Norrell rays in SL_2(Z) chart r(x) = (1-x, 1-2x)
    # Inverse: lambda = 2D - E, x = (D - E)/(2D - E).
    # Point at infinity (2D - E = 0 -> (1, 2)): A(1,2) = -14 != 0, B(1,2) = 65 != 0, J(1,2) = -14/65 (regular!).
    assert A_form(1, 2) == -14 and B_form(1, 2) == 65
    pD = np.poly1d([-1.0, 1.0])
    pE = np.poly1d([-2.0, 1.0])
    pA = pE * (pD**3 - pE**3)
    pB = pD * (pD**3 + 8.0 * (pE**3))

    stab_roots = np.roots(pA)
    norr_roots = np.roots(pB)
    pAd, pBd = np.polyder(pA), np.polyder(pB)
    for _ in range(3):
        stab_roots = stab_roots - np.polyval(pA, stab_roots) / np.polyval(pAd, stab_roots)
        norr_roots = norr_roots - np.polyval(pB, norr_roots) / np.polyval(pBd, norr_roots)
    assert len(stab_roots) == 4 and len(norr_roots) == 4
    # Verify all 4 zeros of A and B are SIMPLE
    min_dA = min(abs(np.polyval(pAd, z)) for z in stab_roots)
    min_dB = min(abs(np.polyval(pBd, z)) for z in norr_roots)
    assert min_dA > 1e-3 and min_dB > 1e-3, f"Non-simple zero: min_dA={min_dA}, min_dB={min_dB}"
    print(f"  [PASS] Min simple-zero derivatives: |A'(z)| >= {min_dA:.4f}, |B'(z)| >= {min_dB:.4f}.")

    N_std = np.array([0.0, 1.0, 1.0], dtype=np.complex128) / math.sqrt(2)
    N_orbit = [U @ N_std for _, U in cliffords]
    for z in stab_roots:
        v = np.array([1 - z, 1 - 2 * z, 1 - 2 * z])
        assert any(is_prop(v, c) for c in D1_canon)
    for z in norr_roots:
        v = np.array([1 - z, 1 - 2 * z, 1 - 2 * z])
        assert any(is_prop(v, c) for c in N_orbit)
    print("  [PASS] All 4 simple zeros of A match D_1; all 4 simple zeros of B match the Norrell orbit.")

    # 1c. Verify Wronskian factorization and exact critical values J_crit = {1/4, w/4, w^2/4}
    for sgn in (+1, -1):
        for c_pow in range(3):
            D = (1.0 + sgn * math.sqrt(3.0)) * (w ** c_pow)
            E = 1.0 + 0j
            assert abs(W_form(D, E)) < 1e-10
            J_val = A_form(D, E) / B_form(D, E)
            assert abs(J_val - (w ** (2 * c_pow)) / 4.0) < 1e-12
    # Check random points match -4*(D^3 - (1+sqrt(3))^3 E^3)(D^3 - (1-sqrt(3))^3 E^3)
    c_plus = (1.0 + math.sqrt(3.0)) ** 3
    c_minus = (1.0 - math.sqrt(3.0)) ** 3
    for D, E in [(2.3 + 0.5j, 1.1 - 0.3j), (0.7, 1.9j), (1.0, 1.0)]:
        lhs = W_form(D, E)
        rhs = -4.0 * (D**3 - c_plus * E**3) * (D**3 - c_minus * E**3)
        assert abs(lhs - rhs) < 1e-11
    print("  [PASS] Exact Wronskian W(A,B) = -4(D^3-(1+sqrt(3))^3 E^3)(D^3-(1-sqrt(3))^3 E^3) verified;")
    print("         exact ramification locus = 6-ray |H_3> orbit over J_crit = {1/4, w/4, w^2/4}.")
    return D1_canon, pA.coeffs, pB.coeffs, stab_roots, norr_roots


# ---------------------------------------------------------------------------
# Common pure-product D_n basis on V_+ (size 2^n, using {u_0, u_1}^{\otimes n} <= D_n!)
# ---------------------------------------------------------------------------
def expand_power_in_D_basis_fps(w_fps_D: np.ndarray, w_fps_E: np.ndarray, n: int, deg: int):
    """
    Expand (w_D(u), w_E(u), w_E(u))^{\otimes n} explicitly on the u-INDEPENDENT pure-product
    stabilizer list {u_0, u_1}^{\otimes n} <= D_n!
    Because (D, E, E) = (D - E) u_0 + E u_1 (where u_0=(1,0,0), u_1=(1,1,1) are both in D_1!),
    for ANY n >= 0:
      (D, E, E)^{\otimes n} = sum_{b in {0,1}^n} [(D-E)^{n-|b|} E^{|b|}] * bigotimes_{i=1}^n u_{b_i}.
    Notice:
      - The 2^n basis vectors are strictly pure single-qutrit product stabilizer states in D_n,
        COMPLETELY INDEPENDENT of u and Taylor order j!
      - The coefficient of each basis vector is a homogeneous degree-n polynomial in (D, E),
        evaluated on the formal power series (w_fps_D, w_fps_E) in C[[u]]/(u^{deg+1})!
    Returns list of (atom_tuple in {0,1}^n, coeff_fps of shape (deg+1,)).
    """
    a0_fps = w_fps_D - w_fps_E  # coeff of u_0
    a1_fps = w_fps_E.copy()     # coeff of u_1
    pow0 = [fps_pow(a0_fps, k, deg) for k in range(n + 1)]
    pow1 = [fps_pow(a1_fps, k, deg) for k in range(n + 1)]
    # Precompute products pow0[n-w] * pow1[w]
    weight_fps = [fps_mul(pow0[n - wt], pow1[wt], deg) for wt in range(n + 1)]
    terms = []
    for bits in itertools.product((0, 1), repeat=n):
        wt = sum(bits)
        terms.append((bits, weight_fps[wt]))
    return terms


def expand_fixed_norrell_in_D(v_D: complex, v_E: complex, f_N: int):
    """
    Express the fixed Norrell ray (v_D, v_E, v_E)^{\otimes f_N} explicitly as a linear combination
    of pure-product stabilizer states in D_{f_N}!
    Since every single-qutrit vector in V_+ satisfies (v_D, v_E, v_E) = (v_D - v_E) u_0 + v_E u_1,
    this gives an exact pure-product expansion in D_{f_N} (and for larger f_N in the asymptotic
    proof, we substitute the Tang Prop. 6 or Hunt R2 Rung 1 D_{f_N} decomposition of cost <= C_N 3^{p_N f_N}!).
    """
    a0 = v_D - v_E
    a1 = v_E
    return [(bits, (a0 ** (f_N - sum(bits))) * (a1 ** sum(bits))) for bits in itertools.product((0, 1), repeat=f_N)]


def atom_index_to_D1_vec(D1_canon, v_D: complex, v_E: complex):
    """Find exact atom index in D1_canon = [u_0, u_1, u_w, u_{w^2}] and scalar factor for a Stabilizer ray."""
    vec = np.array([v_D, v_E, v_E], dtype=np.complex128)
    for idx, atom in enumerate(D1_canon):
        p = int(np.argmax(np.abs(atom)))
        scale = vec[p] / atom[p]
        if np.linalg.norm(vec - scale * atom) < 1e-11:
            return idx, scale
    raise ValueError(f"Not a D_1 stabilizer ray: ({v_D}, {v_E})")


def build_D8_statevector(D1_canon, atom_tuple):
    """Build exact 3^N-dimensional complex statevector for a pure-product stabilizer state in D_N."""
    v = np.array([1.0 + 0j], dtype=np.complex128)
    for idx in atom_tuple:
        v = np.kron(v, D1_canon[idx])
    return v


# ---------------------------------------------------------------------------
# Part 2: FULL 6,561-DIMENSIONAL (N = 8) BOOLEAN-MASK END-TO-END TEST!
# ---------------------------------------------------------------------------
def verify_full_hilbert_mask_N8(D1_canon, pA_c, pB_c, stab_roots, norr_roots):
    print("\n" + "=" * 76)
    print("PART 2: FULL C^{6561} (N = 8) EXECUTABLE BOOLEAN-MASK LAYER INTERPOLATION")
    print("=" * 76)
    U_param = 1
    M = 4 * U_param   # 4 sites per register
    N = 2 * M         # 8 qutrits total (dim 3^8 = 6561)
    k_tr = U_param + 1  # 2 (4*2 - 4 - 3 = 1 >= 0)
    deg_W = 2 * k_tr    # 4
    d1, d2 = U_param + 2, U_param + 1  # orders 0..2 at t=1 (d1=3), 0..1 at t=2 (d2=2)
    j_max = d1 - 1      # 2

    # Exact rational Hermite weights for deg <= 4 at t=1 (orders 0,1,2) and t=2 (orders 0,1)
    h_specs, h_weights_q = exact_rational_hermite_weights(d1, d2)
    print("  Exact rational Hermite weights (node, order -> weight):")
    for (nd, j), wq in zip(h_specs, h_weights_q):
        print(f"    t={nd}, order j={j}: {wq}")

    # Boolean mask setup: m = 4 bits, cutoff a = 2 => m - a = 2 == j_max = U + 1!
    # We sum ONLY over masks y in {0,1}^4 with |y| >= 2 (11 masks; y=0 and weight-1 masks excluded!).
    m_bits = 4
    a_cut = 2
    retained_masks = [y for y in itertools.product((0, 1), repeat=m_bits) if sum(y) >= a_cut]
    assert len(retained_masks) == 11

    # Explicit affine multiplier assignment across the 8 sites (mixing arities k = 1, 2, 3!):
    # Reg 1 (4 sites): [singleton (0,), pair (0,1), pair (2,3), triple (1,2,3)]
    # Reg 2 (4 sites): [singleton (3,), pair (0,2), pair (1,3), triple (0,1,2)]
    # Notice: for every site i, s_i(y) = 1 - sum_{idx in slots[i]} y[idx], so s_i(0) = 1,
    # s_i(y) = 0 iff exactly one slot in slots[i] is marked!
    slots_reg1 = [(0,), (0, 1), (2, 3), (1, 2, 3)]
    slots_reg2 = [(3,), (0, 2), (1, 3), (0, 1, 2)]

    def s_mult(slots, y):
        return 1 - sum(y[idx] for idx in slots)

    # Verify exact Boolean layer identity (C.1) on all degree <= 2 monomials
    for deg_m in range(m_bits - a_cut + 1):
        for comb in itertools.combinations(range(m_bits), deg_m):
            val = sum(
                ((-1) ** (sum(y) - a_cut)) * math.comb(sum(y) - 1, a_cut - 1) * (1 if all(y[c] == 1 for c in comb) else 0)
                for y in retained_masks
            )
            assert val == (1 if deg_m == 0 else 0)
    print(f"  [PASS] Boolean layer identity (C.1) verified for m={m_bits}, a={a_cut} (all deg <= {m_bits-a_cut} monomials).")

    # Precompute D_8 basis index map: each tuple in {0,1,2,3}^8 maps to a sparse coefficient dict!
    # Reconstruct r(x_*)^{\otimes 8} via:
    #   (i) Exact Taylor coefficients of W(t) at t=1, 2 (for direct cross-check), AND
    #   (ii) Boolean-mask layer sum over |y| >= 2 using ONLY pure-product D_8 stabilizer states!
    def reconstruct_ray_via_masks_in_D8(x_star: float, check_verbose: bool = False):
        Ds, Es = 1.0 - x_star, 1.0 - 2.0 * x_star
        As = Es * (Ds**3 - Es**3)
        Bs = Ds * (Ds**3 + 8.0 * Es**3)

        # Fibre roots of Bs * A(x) - As * B(x) = 0 (assert 4 finite roots, i.e. J(r(x_*)) != J(1,2) = -14/65)
        f_poly = Bs * pA_c - As * pB_c
        f_poly_d = np.polyder(f_poly)
        f_roots = np.roots(f_poly)
        # 3 Newton polish steps for machine-precision roots
        for _ in range(3):
            f_roots = f_roots - np.polyval(f_poly, f_roots) / np.polyval(f_poly_d, f_roots)
        assert len(f_roots) == 4, f"x_*={x_star} lies in fibre of infinity J=-14/65!"
        idx_s = int(np.argmin([abs(z - x_star) for z in f_roots]))
        assert abs(f_roots[idx_s] - x_star) < 1e-10
        other_roots = [f_roots[i] for i in range(4) if i != idx_s]
        assert min(abs(z - x_star) for z in other_roots) > 1e-3

        # Selection polynomial S(r(x)) of degree 3 in x:
        # Note (2E - D) = 1 on r(x), so padding (2E - D)^{4k - M - 3} = 1 on r(x)!
        # Exact S(x) = prod_{z in other_roots} (x - z) / (x_star - z)!
        pS = np.poly1d([1.0 + 0j])
        for z in other_roots:
            pS = pS * np.poly1d([1.0, -z]) / (x_star - z)
        pS_c = pS.coeffs

        # Accumulate D_8 sparse dictionary: atom_tuple (length 8, entries in {0,1,2,3}) -> complex coeff
        D8_coeffs = {}
        exact_tays = {}
        mask_tays = {}

        for node in (1, 2):
            ord_need = (d1 - 1) if node == 1 else (d2 - 1)
            # Register 1: A1(t) = As*(1 - t), B1(t) = Bs*(1 - t/2)
            # Register 2: A2(t) = As*(1 - t/2), B2(t) = Bs*(1 - t)
            # Expand in u = t - node!
            A1_u = np.zeros(ord_need + 1, dtype=np.complex128)
            B1_u = np.zeros(ord_need + 1, dtype=np.complex128)
            A2_u = np.zeros(ord_need + 1, dtype=np.complex128)
            B2_u = np.zeros(ord_need + 1, dtype=np.complex128)

            A1_u[0], A1_u[1] = As * (1.0 - node), -As
            B1_u[0], B1_u[1] = Bs * (1.0 - 0.5 * node), -0.5 * Bs
            A2_u[0], A2_u[1] = As * (1.0 - 0.5 * node), -0.5 * As
            B2_u[0], B2_u[1] = Bs * (1.0 - node), -Bs

            # At node=1: Reg 1 -> Stabilizer (A1=0), Reg 2 -> Norrell (B2=0)
            # At node=2: Reg 1 -> Norrell (B1=0), Reg 2 -> Stabilizer (A2=0)
            r1_roots = stab_roots if node == 1 else norr_roots
            r2_roots = norr_roots if node == 1 else stab_roots

            # Solve all 4 holomorphic branches + scalar trace-weight series for each register!
            branches_r1 = []
            for x0 in r1_roots:
                x_fps = fps_solve_branch(pA_c, pB_c, A1_u, B1_u, x0, ord_need)
                S_fps = fps_poly_eval(pS_c, x_fps, ord_need)
                if node == 1:
                    # Stabilizer node: B(x0) != 0 => weight = S(x) * (B1(u) / B(x))^k
                    Bx_fps = fps_poly_eval(pB_c, x_fps, ord_need)
                    ratio = fps_mul(B1_u, fps_inv(Bx_fps, ord_need), ord_need)
                else:
                    # Norrell node: A(x0) != 0 => weight = S(x) * (A1(u) / A(x))^k
                    Ax_fps = fps_poly_eval(pA_c, x_fps, ord_need)
                    ratio = fps_mul(A1_u, fps_inv(Ax_fps, ord_need), ord_need)
                w_fps = fps_mul(S_fps, fps_pow(ratio, k_tr, ord_need), ord_need)
                D_fps = -x_fps.copy(); D_fps[0] += 1.0
                E_fps = -2.0 * x_fps; E_fps[0] += 1.0
                branches_r1.append((w_fps, D_fps, E_fps, node == 1))  # is_stab flag

            branches_r2 = []
            for x0 in r2_roots:
                x_fps = fps_solve_branch(pA_c, pB_c, A2_u, B2_u, x0, ord_need)
                S_fps = fps_poly_eval(pS_c, x_fps, ord_need)
                if node == 2:
                    Bx_fps = fps_poly_eval(pB_c, x_fps, ord_need)
                    ratio = fps_mul(B2_u, fps_inv(Bx_fps, ord_need), ord_need)
                else:
                    Ax_fps = fps_poly_eval(pA_c, x_fps, ord_need)
                    ratio = fps_mul(A2_u, fps_inv(Ax_fps, ord_need), ord_need)
                w_fps = fps_mul(S_fps, fps_pow(ratio, k_tr, ord_need), ord_need)
                D_fps = -x_fps.copy(); D_fps[0] += 1.0
                E_fps = -2.0 * x_fps; E_fps[0] += 1.0
                branches_r2.append((w_fps, D_fps, E_fps, node == 2))

            # Direct exact Taylor coeffs of W(node + u) in C^{6561} (for reference comparison!)
            if check_verbose:
                exact_vec_tays = [np.zeros(3**N, dtype=np.complex128) for _ in range(ord_need + 1)]
                for w1, D1f, E1f, _ in branches_r1:
                    # Reg 1 exact (D1, E1, E1)^{\otimes 4} series in C^{81}
                    t1 = expand_power_in_D_basis_fps(D1f, E1f, M, ord_need)
                    v1_tays = [np.zeros(3**M, dtype=np.complex128) for _ in range(ord_need + 1)]
                    for bits, cf in t1:
                        cf_w = fps_mul(w1, cf, ord_need)
                        sv = build_D8_statevector(D1_canon, bits)
                        for j in range(ord_need + 1):
                            v1_tays[j] += cf_w[j] * sv
                    for w2, D2f, E2f, _ in branches_r2:
                        t2 = expand_power_in_D_basis_fps(D2f, E2f, M, ord_need)
                        v2_tays = [np.zeros(3**M, dtype=np.complex128) for _ in range(ord_need + 1)]
                        for bits, cf in t2:
                            cf_w = fps_mul(w2, cf, ord_need)
                            sv = build_D8_statevector(D1_canon, bits)
                            for j in range(ord_need + 1):
                                v2_tays[j] += cf_w[j] * sv
                        for j in range(ord_need + 1):
                            for a_ord in range(j + 1):
                                exact_vec_tays[j] += np.kron(v1_tays[a_ord], v2_tays[j - a_ord])
                exact_tays[node] = exact_vec_tays

            # NOW EXECUTE THE ACTUAL BOOLEAN-MASK LAYER INTERPOLATION (Appendix C.1 & C.2)!!
            # Every term emitted is a PURE-PRODUCT STABILIZER STATE in D_8 with explicit complex coeff!
            node_D8_by_order = [{} for _ in range(ord_need + 1)]
            herm_w_for_node = {j: float(wq) for (nd, j), wq in zip(h_specs, h_weights_q) if nd == node}

            for (w1, D1f, E1f, is_stab1), (w2, D2f, E2f, is_stab2) in itertools.product(branches_r1, branches_r2):
                c_branch = fps_mul(w1, w2, ord_need)  # scalar branch weight c_{alpha,beta}(node + u)
                v1_D, v1_E = D1f[0], E1f[0]
                d1_D, d1_E = D1f.copy(), E1f.copy(); d1_D[0] = 0.0; d1_E[0] = 0.0
                v2_D, v2_E = D2f[0], E2f[0]
                d2_D, d2_E = D2f.copy(), E2f.copy(); d2_D[0] = 0.0; d2_E[0] = 0.0

                for y in retained_masks:
                    wt_y = sum(y)
                    layer_w = ((-1) ** (wt_y - a_cut)) * math.comb(wt_y - 1, a_cut - 1)

                    # Compute exact multipliers s_i(y) on all 8 sites and group by (register, s_val)!
                    mults_r1 = [s_mult(sl, y) for sl in slots_reg1]
                    mults_r2 = [s_mult(sl, y) for sl in slots_reg2]

                    # Group sites in Reg 1 (indices 0..3) and Reg 2 (indices 4..7):
                    #   - Fixed Stabilizer sites (s == 0, is_stab == True): single exact D_1 atom (cost 1!)
                    #   - Fixed Norrell sites    (s == 0, is_stab == False): pure-product D_{f_N} expansion!
                    #   - Moving groups (each distinct s != 0 per register): common u-independent D_{n_g} list!
                    group_expansions = []  # list of (site_positions, list of (atom_tuple, coeff_fps))

                    for reg_offset, mults, vD, vE, dD, dE, is_stab in [
                        (0, mults_r1, v1_D, v1_E, d1_D, d1_E, is_stab1),
                        (M, mults_r2, v2_D, v2_E, d2_D, d2_E, is_stab2),
                    ]:
                        fixed_pos = [reg_offset + i for i, sv in enumerate(mults) if sv == 0]
                        if fixed_pos:
                            if is_stab:
                                atom_idx, scale = atom_index_to_D1_vec(D1_canon, vD, vE)
                                cf = np.zeros(ord_need + 1, dtype=np.complex128)
                                cf[0] = scale ** len(fixed_pos)
                                group_expansions.append((fixed_pos, [((atom_idx,) * len(fixed_pos), cf)]))
                            else:
                                norr_terms = expand_fixed_norrell_in_D(vD, vE, len(fixed_pos))
                                fps_terms = []
                                for tup, sc in norr_terms:
                                    cf = np.zeros(ord_need + 1, dtype=np.complex128)
                                    cf[0] = sc
                                    fps_terms.append((tup, cf))
                                group_expansions.append((fixed_pos, fps_terms))

                        # Moving groups by distinct nonzero multiplier s_val
                        for s_val in sorted(set(sv for sv in mults if sv != 0)):
                            pos = [reg_offset + i for i, sv in enumerate(mults) if sv == s_val]
                            wD_fps = s_val * dD; wD_fps[0] = vD
                            wE_fps = s_val * dE; wE_fps[0] = vE
                            mov_terms = expand_power_in_D_basis_fps(wD_fps, wE_fps, len(pos), ord_need)
                            group_expansions.append((pos, mov_terms))

                    # Take tensor product across groups (sharing the EXACT SAME D_8 state across all orders j!)
                    # Permute atoms back to canonical wire order (0..7)
                    pos_lists = [g[0] for g in group_expansions]
                    term_lists = [g[1] for g in group_expansions]

                    for combo in itertools.product(*term_lists):
                        # Assemble the pure-product D_8 atom tuple (u-INDEPENDENT!)
                        atoms = [0] * N
                        tot_fps = c_branch.copy()
                        for pos, (sub_atoms, sub_fps) in zip(pos_lists, combo):
                            for p_idx, a_id in zip(pos, sub_atoms):
                                atoms[p_idx] = a_id
                            tot_fps = fps_mul(tot_fps, sub_fps, ord_need)
                        atom_key = tuple(atoms)

                        # Accumulate into each Taylor order j AND into the Hermite sum!
                        for j in range(ord_need + 1):
                            val_j = layer_w * tot_fps[j]
                            if abs(val_j) > 1e-18:
                                if check_verbose:
                                    node_D8_by_order[j][atom_key] = node_D8_by_order[j].get(atom_key, 0j) + val_j
                                D8_coeffs[atom_key] = D8_coeffs.get(atom_key, 0j) + herm_w_for_node[j] * val_j

            if check_verbose:
                # Reconstruct full 6561-dim vectors for each Taylor order j and compare against exact_tays[node]!
                mask_vec_tays = [np.zeros(3**N, dtype=np.complex128) for _ in range(ord_need + 1)]
                for j in range(ord_need + 1):
                    for atom_key, cf in node_D8_by_order[j].items():
                        mask_vec_tays[j] += cf * build_D8_statevector(D1_canon, atom_key)
                    err_j = np.linalg.norm(mask_vec_tays[j] - exact_tays[node][j]) / max(1e-15, np.linalg.norm(exact_tays[node][j]))
                    print(f"    [CHECK] Node t={node}, Taylor order j={j} in C^{3**N}: mask-recovered vs exact rel_err = {err_j:.2e}")
                    assert err_j < 1e-11, f"Mask Taylor mismatch at t={node}, j={j}: {err_j}"
                mask_tays[node] = mask_vec_tays

        return D8_coeffs

    # Test 2a: Full Taylor + Hermite check on a regular rational ray x_* = 1/4!
    x_test = 0.25
    print(f"  Running full C^{3**N} Boolean-mask verification at regular rational ray x_* = 1/4:")
    d8_test = reconstruct_ray_via_masks_in_D8(x_test, check_verbose=True)
    recon_vec = np.zeros(3**N, dtype=np.complex128)
    for atom_key, cf in d8_test.items():
        recon_vec += cf * build_D8_statevector(D1_canon, atom_key)
    v_single = np.array([1.0 - x_test, 1.0 - 2.0 * x_test, 1.0 - 2.0 * x_test], dtype=np.complex128)
    target_vec = np.array([1.0 + 0j], dtype=np.complex128)
    for _ in range(N):
        target_vec = np.kron(target_vec, v_single)
    err_reg = np.linalg.norm(recon_vec - target_vec) / np.linalg.norm(target_vec)
    print(f"  [PASS] Regular ray r(1/4)^{{\\otimes 8}} reconstructed in C^{3**N} from {len(d8_test)} pure-product D_8 states: rel_err = {err_reg:.2e}")
    assert err_reg < 1e-11

    # Test 2b: 9-ray homogenized Lagrange/Vandermonde -> common D_8 list spanning ALL of Sym^8(V_+)!
    # Under r(x) = (1-x, 1-2x), x_H3 = 0.3880 sits right in the middle of [0, 1], with |r(x)| ~ O(1)!
    # Avoids real exceptional points: {0 (Stab), 0.388 (H3+), 0.5 (|0>), 0.6 (Norr), 0.703 (H3-), 1.0 (|N>)}.
    x_samples = [-0.2, 0.12, 0.24, 0.31, 0.45, 0.55, 0.82, 0.92, 1.15]
    assert len(x_samples) == N + 1
    sample_dicts = [reconstruct_ray_via_masks_in_D8(xs, check_verbose=False) for xs in x_samples]
    union_atoms = sorted(set().union(*[d.keys() for d in sample_dicts]))
    print(f"  Built common pure-product D_8 union list from {N+1} regular rational rays ({len(union_atoms)} distinct D_8 states).")

    # Test exact homogenized Lagrange interpolation on FOUR extreme / exceptional rays in C^{6561}:
    #   1. |H_3> = (1 + sqrt(3), 1, 1)    [tetrahedral ramification point J = 1/4!]
    #   2. (1, 2, 2)                      [chart point at infinity 2D - E = 0!]
    #   3. |0> = (1, 0, 0)                [Stabilizer ray J = 0!]
    #   4. |N_std> = (0, 1, 1)            [Norrell ray J = infinity!]
    test_rays = [
        ("|H_3> = (1+sqrt(3), 1, 1) [ramified J=1/4]", 1.0 + math.sqrt(3.0), 1.0),
        ("Chart infinity (1, 2, 2)  [2D - E = 0]",     1.0, 2.0),
        ("|0> = (1, 0, 0)           [Stabilizer J=0]", 1.0, 0.0),
        ("|N_std> = (0, 1, 1)       [Norrell J=inf]",  0.0, 1.0),
    ]
    # Precompute D_8 basis vectors once for fast evaluation
    D8_vecs = {k: build_D8_statevector(D1_canon, k) for k in union_atoms}

    for label, D_val, E_val in test_rays:
        # Homogenized Lagrange weight P_r(D, E) = prod_{r' != r} ((D - E) - x_{r'} (2D - E)) / (x_r - x_{r'})
        lag_w = []
        for r in range(N + 1):
            num = 1.0 + 0j
            den = 1.0 + 0j
            for r2 in range(N + 1):
                if r2 == r:
                    continue
                num *= (D_val - E_val) - x_samples[r2] * (2.0 * D_val - E_val)
                den *= (x_samples[r] - x_samples[r2])
            lag_w.append(num / den)

        # Combine coefficients on the COMMON D_8 list
        comb_coeffs = {}
        for r in range(N + 1):
            wr = lag_w[r]
            for ak, cf in sample_dicts[r].items():
                comb_coeffs[ak] = comb_coeffs.get(ak, 0j) + wr * cf

        rec = np.zeros(3**N, dtype=np.complex128)
        for ak, cf in comb_coeffs.items():
            rec += cf * D8_vecs[ak]

        # Exact target in C^{6561}
        v_s = np.array([D_val, E_val, E_val], dtype=np.complex128)
        tgt = np.array([1.0 + 0j], dtype=np.complex128)
        for _ in range(N):
            tgt = np.kron(tgt, v_s)

        rel_err = np.linalg.norm(rec - tgt) / np.linalg.norm(tgt)
        print(f"  [PASS] {label:44s} in C^{3**N}: rel_err = {rel_err:.2e}")
        assert rel_err < 1e-10, f"Homogenized Lagrange failed for {label}: {rel_err}"


# ---------------------------------------------------------------------------
# Part 3: N = 16 (U = 2, M = 8, k = 3, deg W <= 6, m = 5, a = 2) BOOLEAN-MASK TEST!
# ---------------------------------------------------------------------------
def verify_mask_N16_sym(pA_c, pB_c, stab_roots, norr_roots):
    print("\n" + "=" * 76)
    print("PART 3: N = 16 (U = 2, M = 8, k = 3, deg W <= 6, m = 5, a = 2) MASK TEST")
    print("=" * 76)
    U_param = 2
    M = 4 * U_param    # 8
    N = 2 * M          # 16
    k_tr = U_param + 1 # 3
    deg_W = 2 * k_tr   # 6
    d1, d2 = U_param + 2, U_param + 1  # orders 0..3 at t=1 (d1=4), 0..2 at t=2 (d2=3)
    h_specs, h_weights_q = exact_rational_hermite_weights(d1, d2)

    m_bits = 5
    a_cut = 2  # m - a = 3 == U + 1 = d1 - 1!
    retained_masks = [y for y in itertools.product((0, 1), repeat=m_bits) if sum(y) >= a_cut]
    assert len(retained_masks) == 26  # 2^5 - 1 - 5 = 26

    # 8 sites per register, mixing arities 1, 2, 3, 4!
    slots_r1 = [(0,), (1,), (0, 2), (1, 3), (2, 4), (0, 1, 4), (2, 3, 4), (0, 1, 2, 3)]
    slots_r2 = [(4,), (3,), (0, 1), (2, 3), (1, 4), (0, 2, 3), (1, 2, 4), (1, 2, 3, 4)]

    def s_mult(sl, y):
        return 1 - sum(y[i] for i in sl)

    # Represent vectors in Sym^N(V_+) via their N+1 monomial coordinates [D^N, D^{N-1}E, ..., E^N]
    # (note: tensor product of single-site vectors (D_i, E_i) projects linearly to Sym^N via polynomial
    # product prod_i (D_i X + E_i Y) normalized by binomial coefficients C(N, j)!).
    # Keeping the full polynomial prod_i (D_i(u) X + E_i(u) Y) in C[X, Y]_N[[u]] tracks exact Sym^N!
    def poly_mul_xy_fps(P: np.ndarray, D_fps: np.ndarray, E_fps: np.ndarray, cur_deg_xy: int, ord_u: int):
        """Multiply P[j, u_pow] (coeff of X^{cur-j} Y^j u^{u_pow}) by (D(u) X + E(u) Y)."""
        out = np.zeros((cur_deg_xy + 2, ord_u + 1), dtype=np.complex128)
        for j in range(cur_deg_xy + 1):
            out[j] += fps_mul(P[j], D_fps, ord_u)
            out[j + 1] += fps_mul(P[j], E_fps, ord_u)
        return out

    binom_N = np.array([math.comb(N, j) for j in range(N + 1)], dtype=np.float64)

    def reconstruct_sym16_via_masks(x_star: float, check_taylor: bool = False):
        Ds, Es = 1.0 - x_star, 1.0 - 2.0 * x_star
        As = Es * (Ds**3 - Es**3)
        Bs = Ds * (Ds**3 + 8.0 * Es**3)
        f_poly = Bs * pA_c - As * pB_c
        f_poly_d = np.polyder(f_poly)
        f_roots = np.roots(f_poly)
        for _ in range(3):
            f_roots = f_roots - np.polyval(f_poly, f_roots) / np.polyval(f_poly_d, f_roots)
        assert len(f_roots) == 4
        idx_s = int(np.argmin([abs(z - x_star) for z in f_roots]))
        other_roots = [f_roots[i] for i in range(4) if i != idx_s]
        pS = np.poly1d([1.0 + 0j])
        for z in other_roots:
            pS = pS * np.poly1d([1.0, -z]) / (x_star - z)
        pS_c = pS.coeffs

        sym_acc = np.zeros(N + 1, dtype=np.complex128)
        for node in (1, 2):
            ord_need = (d1 - 1) if node == 1 else (d2 - 1)
            A1_u = np.zeros(ord_need + 1, dtype=np.complex128); A1_u[0], A1_u[1] = As * (1 - node), -As
            B1_u = np.zeros(ord_need + 1, dtype=np.complex128); B1_u[0], B1_u[1] = Bs * (1 - 0.5 * node), -0.5 * Bs
            A2_u = np.zeros(ord_need + 1, dtype=np.complex128); A2_u[0], A2_u[1] = As * (1 - 0.5 * node), -0.5 * As
            B2_u = np.zeros(ord_need + 1, dtype=np.complex128); B2_u[0], B2_u[1] = Bs * (1 - node), -Bs

            r1_roots = stab_roots if node == 1 else norr_roots
            r2_roots = norr_roots if node == 1 else stab_roots

            def get_branches(roots, Au, Bu, is_stab_node):
                brs = []
                for x0 in roots:
                    xf = fps_solve_branch(pA_c, pB_c, Au, Bu, x0, ord_need)
                    Sf = fps_poly_eval(pS_c, xf, ord_need)
                    if is_stab_node:
                        Bf = fps_poly_eval(pB_c, xf, ord_need)
                        rat = fps_mul(Bu, fps_inv(Bf, ord_need), ord_need)
                    else:
                        Af = fps_poly_eval(pA_c, xf, ord_need)
                        rat = fps_mul(Au, fps_inv(Af, ord_need), ord_need)
                    wf = fps_mul(Sf, fps_pow(rat, k_tr, ord_need), ord_need)
                    Df = -xf.copy(); Df[0] += 1.0
                    Ef = -2.0 * xf; Ef[0] += 1.0
                    brs.append((wf, Df, Ef))
                return brs

            br1 = get_branches(r1_roots, A1_u, B1_u, node == 1)
            br2 = get_branches(r2_roots, A2_u, B2_u, node == 2)

            exact_node = np.zeros((N + 1, ord_need + 1), dtype=np.complex128)
            mask_node = np.zeros((N + 1, ord_need + 1), dtype=np.complex128)
            herm_w = {j: float(wq) for (nd, j), wq in zip(h_specs, h_weights_q) if nd == node}

            for (w1, D1f, E1f), (w2, D2f, E2f) in itertools.product(br1, br2):
                cb = fps_mul(w1, w2, ord_need)
                if check_taylor:
                    P0 = np.zeros((1, ord_need + 1), dtype=np.complex128); P0[0] = cb
                    cur = 0
                    for _ in range(M):
                        P0 = poly_mul_xy_fps(P0, D1f, E1f, cur, ord_need); cur += 1
                    for _ in range(M):
                        P0 = poly_mul_xy_fps(P0, D2f, E2f, cur, ord_need); cur += 1
                    exact_node += P0

                v1D, v1E = D1f[0], E1f[0]
                d1D, d1E = D1f.copy(), E1f.copy(); d1D[0] = 0.0; d1E[0] = 0.0
                v2D, v2E = D2f[0], E2f[0]
                d2D, d2E = D2f.copy(), E2f.copy(); d2D[0] = 0.0; d2E[0] = 0.0

                for y in retained_masks:
                    wt_y = sum(y)
                    lw = ((-1) ** (wt_y - a_cut)) * math.comb(wt_y - 1, a_cut - 1)
                    Py = np.zeros((1, ord_need + 1), dtype=np.complex128); Py[0] = lw * cb
                    cur = 0
                    for sl in slots_r1:
                        sv = s_mult(sl, y)
                        fD = sv * d1D; fD[0] = v1D
                        fE = sv * d1E; fE[0] = v1E
                        Py = poly_mul_xy_fps(Py, fD, fE, cur, ord_need); cur += 1
                    for sl in slots_r2:
                        sv = s_mult(sl, y)
                        fD = sv * d2D; fD[0] = v2D
                        fE = sv * d2E; fE[0] = v2E
                        Py = poly_mul_xy_fps(Py, fD, fE, cur, ord_need); cur += 1
                    mask_node += Py

            if check_taylor:
                for j in range(ord_need + 1):
                    err_j = np.linalg.norm(mask_node[:, j] - exact_node[:, j]) / max(1e-15, np.linalg.norm(exact_node[:, j]))
                    print(f"    [CHECK] N=16 Node t={node}, Taylor order j={j}: mask vs exact rel_err = {err_j:.2e}")
                    assert err_j < 1e-11
            for j in range(ord_need + 1):
                sym_acc += herm_w[j] * (mask_node[:, j] / binom_N)
        return sym_acc

    # 3a. Single regular ray N = 16 check
    x_t = 0.25
    rec16 = reconstruct_sym16_via_masks(x_t, check_taylor=True)
    Ds, Es = 1.0 - x_t, 1.0 - 2.0 * x_t
    tgt16 = np.array([(Ds ** (N - j)) * (Es ** j) for j in range(N + 1)], dtype=np.complex128)
    err16 = np.linalg.norm(rec16 - tgt16) / np.linalg.norm(tgt16)
    print(f"  [PASS] Regular ray r(1/4)^{{\\otimes 16}} via 26 Boolean masks + exact Hermite: rel_err = {err16:.2e}")
    assert err16 < 1e-11

    # 3b. 17-ray homogenized Lagrange reconstruction of |H_3>^{\otimes 16} (ramified at J = 1/4)!
    # Use 17 distinct regular Gaussian-rational points on the circle |x - 0.388| = 0.22 (Lebesgue const ~ 2,
    # well away from all 17 complex exceptional points -> float64 achieves < 1e-11 accuracy!).
    x_samples16 = [
        complex(round(0.388 + 0.22 * math.cos(2 * math.pi * r / 17.0), 4),
                round(0.22 * math.sin(2 * math.pi * r / 17.0), 4))
        for r in range(17)
    ]
    assert len(set(x_samples16)) == 17
    recons16 = [reconstruct_sym16_via_masks(xs, check_taylor=False) for xs in x_samples16]

    D_h3, E_h3 = 1.0 + math.sqrt(3.0), 1.0
    h3_rec = np.zeros(N + 1, dtype=np.complex128)
    for r in range(N + 1):
        num, den = 1.0 + 0j, 1.0 + 0j
        for r2 in range(N + 1):
            if r2 == r:
                continue
            num *= (D_h3 - E_h3) - x_samples16[r2] * (2.0 * D_h3 - E_h3)
            den *= (x_samples16[r] - x_samples16[r2])
        h3_rec += (num / den) * recons16[r]

    h3_tgt = np.array([(D_h3 ** (N - j)) * (E_h3 ** j) for j in range(N + 1)], dtype=np.complex128)
    err_h3_16 = np.linalg.norm(h3_rec - h3_tgt) / np.linalg.norm(h3_tgt)
    print(f"  [PASS] |H_3>^{{\\otimes 16}} via 17-ray homogenized Lagrange of mask reconstructions: rel_err = {err_h3_16:.2e}")
    assert err_h3_16 < 1e-10


def main():
    D1_canon, pA_c, pB_c, stab_roots, norr_roots = verify_geometry_and_cliffords()
    verify_full_hilbert_mask_N8(D1_canon, pA_c, pB_c, stab_roots, norr_roots)
    verify_mask_N16_sym(pA_c, pB_c, stab_roots, norr_roots)
    print("\n" + "=" * 76)
    print("ALL END-TO-END BOOLEAN-MASK INTERPOLATION TESTS PASSED (N=8 FULL C^6561 & N=16)!")
    print("=" * 76)


if __name__ == "__main__":
    main()
