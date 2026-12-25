# Phase 1 Self-Contained Proof Specification: Pure-Product Stabilizer Rank of Qutrit $\operatorname{Sym}^n(V_+)$ and $|H_3\rangle$, Tang Prop. 6 Pure-Product Closure, and Ternary Pair-Code Seeding Obstruction

- **Phase:** Phase 1 (Gate 2 — Deliverable 1)
- **Date:** 2026-12-25
- **Workspace:** `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/vplus_tetrahedral_phase1/`
- **Scope:** Complete, self-contained mathematical proofs for every claim in Phase 1 (zero "by analogy with Tang" handwaving), paired with executable verification scripts and machine-readable certificates.

---

## 0. Executive Summary & Honest Retraction of Overnight `< 0.3980` / `< 0.4045` Numbers

### What Gate 2 Audit Caught in the Overnight Certificates
Our Gate 2 integrality audit caught **two genuine mathematical errors** in the overnight script `probe_tang_prop6/certify_vplus_fast.py` (and `certify_vplus_clean.py` / `test_vplus_shuffle.py`):
1. **Fractional singleton Jensen bug (`+0.00127` in exponent $b$):** `certify_vplus_fast.py` assigned a fractional density $\rho_1 \approx 0.2506$ to $k = 1$ singletons and charged the log-expectation $\rho_1 x \ln q_S$. By strict convexity of $z \mapsto q_S^z$, $\mathbb{E}[q_S^Z] = q_S^{\rho_1 x m}$ holds *only* when $Z = \rho_1 x m$ deterministically for every mask of weight $x m$, which is impossible for $\rho_1 \notin \mathbb{Z}$ without conditioning on a random subset and paying the hypergeometric/tilted-Bernoulli penalty.
2. **Non-integer bit-copy counts in single-pool shuffles:** `certify_vplus_fast.py` allowed continuous $c_k = k \rho_k$ (e.g. $c_2 = 6.4288$, $c_6 = 2.1702$, $c_{14} = 2.1448$) inside uniform 1-pool shuffle conditioning, whereas a uniform 1-pool shuffle with zero leftover slots requires exact integer bit-copy multiplicities $c_k \in \mathbb{Z}_{\ge 1}$.

Because of those two bugs, the overnight numbers `< 0.3980` (combined) and `< 0.4045` (standalone) are **retracted** as unproved/non-realizable. (In fact, $0.397723$ and $0.404120$ are the non-realizable continuous $t=0$ lower floors; no realizable exact-integer layout on $4S + 4N$ can cross them.)

### Certified Rigorous Replacement Theorems (100% Exact-Integer-Copy, Zero Gap on $(0, 1]$)
Replacing the buggy pools with **mutually independent exact-integer-copy pools** — specifically $k=1$ drawn **without replacement**, an independent random-partition pair pool `RS-pairs(1/2, 7, 6)` proved strongly concave by an elementary 4-line AM-GM Lemma 12, uniform integer-$c_k$ higher pools, discrete independent pools, and a random-arity Norrell harmonic tail capped at $K_{\max} = 5{,}000$ — we prove and certify in 50-digit `mpmath.iv` with **zero unverified gap on $(0, 1]$**:

| Theorem | Norrell Input $p_N$ | Shuffle Architecture | Certified Pure-Product Bound $\gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+))$ | Margin vs. Tang Prop. 7 (`0.418896`) | 50-Digit `iv` Boxes | Standalone Check Runtime |
|---|---|---|---:|---:|---:|---:|
| **Theorem 1A (Primary Combined)** | Tang Prop. 6 (`0.389886729`) | `k=1` w/o repl + `RS-pairs(1/2,7,6)` + `c6=2, c14=2` + tail | **`< 0.3993`** (base 2: `< 0.632876`) | **`-0.0196`** | **316** | `2.26 s` |
| **Theorem 1B (Primary Standalone)** | Hunt R2 Rung 1 (`0.401531`) | `k=1` w/o repl + `RS-pairs(1/2,7,6)` + `c7=2, c16=2` + tail | **`< 0.4061`** (base 2: `< 0.643654`) | **`-0.0128`** | **276** | `2.21 s` |
| **Theorem 2A (Zero-Lemma-12 Combined)** | Tang Prop. 6 (`0.389886729`) | Pure 1-pool (`c2=6, c6=2, c14=2`, **zero $(A,B)$ split**) | **`< 0.3998`** (base 2: `< 0.633669`) | **`-0.0191`** | **267** | `1.69 s` |
| **Theorem 2B (Zero-Lemma-12 Standalone)** | Hunt R2 Rung 1 (`0.401531`) | Pure 1-pool (`c2=6, c6=2, c14=2`, **zero $(A,B)$ split**) | **`< 0.4062`** (base 2: `< 0.643812`) | **`-0.0127`** | **245** | `1.78 s` |

Because $|H_3\rangle = (1 + \sqrt{3}, 1, 1)^\top \in V_+$, every bound above immediately gives $\gamma(H_3) \le \gamma_{\mathrm{prod}}(H_3) \le \gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+))$, breaking the `0.40` barrier for $|H_3\rangle$ both with `RS-pairs` (`< 0.3993`) and even with **zero $(A,B)$ split / zero Lemma 12** (`< 0.3998`).

In addition, we prove two secondary theorems:
- **Theorem 3 (Pure-Product Closure of Tang Prop. 6):** Every leaf of Tang et al.'s Proposition 6 recursion lies in the 4-atom single-qutrit product stabilizer dictionary $D_n = \{u_0, u_1, u_\omega, u_{\omega^2}\}^{\otimes n}$, proving $\gamma_N^{\mathrm{prod}} \le \frac{1}{2}\log_3 y_0 < 0.389886729$.
- **Theorem 4 (Ternary Pair-Code Seeding Obstruction):** Convex Reduction ($Y_{(0,1)} = Y_{(0,2)} = 0$), Exact Balance Rigidity + Parseval Variance Floor ($\mathbb{E}[(n_1 - n_2)^2] \ge \frac{2d}{3}$), and **zero-float exact rational Farkas dual certificates** in Python `fractions.Fraction` proving $Z_{C^\perp}^{\mathrm{pair}}(y_0)/y_0^{2d} \ge 1.061687 > 1$ for every integer $d \in [3, 22]$ plus $d \in \{24, 28\}$ (verified in `2.19 s`, stdlib-only).

---

## 1. Tetrahedral Geometry of $V_+$, Pure-Product Dictionary $D_n$, and the Degree-4 Map $J$

### 1.1 Parity-Even Subspace $V_+$ and 4-Atom Product Dictionary $D_n$
Let $\omega = e^{2\pi i/3}$ on $\mathbb{C}^3$ with computational basis $|0\rangle, |1\rangle, |2\rangle$. Define the swap unitary $X_{12} = |0\rangle\langle 0| + |1\rangle\langle 2| + |2\rangle\langle 1|$. Its $+1$ eigenspace is the 2-dimensional **parity-even subspace**
$$V_+ := \bigl\{(D, E, E)^\top : D, E \in \mathbb{C}\bigr\} \subset \mathbb{C}^3, \qquad \dim V_+ = 2.$$
Its symmetric $n$-th tensor power $\operatorname{Sym}^n(V_+) \subset (\mathbb{C}^3)^{\otimes n}$ has dimension $n + 1$ and is spanned by the symmetric pure tensor powers $\{(D, E, E)^{\otimes n} : (D, E) \in \mathbb{C}^2\}$.

Define the **4-atom single-qutrit stabilizer dictionary** inside $V_+$:
$$D_1 := \bigl\{u_0,\; u_1,\; u_\omega,\; u_{\omega^2}\bigr\},$$
where (unnormalized / normalized ray representatives):
$$u_0 = |0\rangle = (1, 0, 0)^\top, \quad u_1 = \tfrac{1}{\sqrt{3}}(1, 1, 1)^\top, \quad u_\omega = \tfrac{1}{\sqrt{3}}(1, \omega, \omega)^\top, \quad u_{\omega^2} = \tfrac{1}{\sqrt{3}}(1, \omega^2, \omega^2)^\top.$$
Define the **$n$-qutrit pure-product stabilizer dictionary** $D_n := D_1^{\otimes n} \subset (\mathbb{C}^3)^{\otimes n}$ (every element of $D_n$ is a tensor product of single-qutrit stabilizer states). For any subspace $W \subset (\mathbb{C}^3)^{\otimes n}$, define its **pure-product common-list rank** $\chi_{\mathrm{prod}}(W)$ as the minimum cardinality $|\mathcal{L}|$ of a subset $\mathcal{L} \subset D_n$ such that $W \subset \operatorname{span}_{\mathbb{C}}(\mathcal{L})$, and define
$$R(n) := \chi_{\mathrm{prod}}\bigl(\operatorname{Sym}^n(V_+)\bigr), \qquad \gamma_{\mathrm{prod}}\bigl(\operatorname{Sym}^n(V_+)\bigr) := \limsup_{n \to \infty} \frac{\log_3 R(n)}{n}.$$
For any single state $|\psi\rangle \in V_+$, $|\psi\rangle^{\otimes n} \in \operatorname{Sym}^n(V_+)$, so $\chi(|\psi\rangle^{\otimes n}) \le \chi_{\mathrm{prod}}(|\psi\rangle^{\otimes n}) \le R(n)$ and hence $\gamma(|\psi\rangle) \le \gamma_{\mathrm{prod}}(|\psi\rangle) \le \gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+))$.

**Submultiplicativity of $R(n)$:** For all $n_1, n_2 \ge 1$, $\operatorname{Sym}^{n_1+n_2}(V_+) \subset \operatorname{Sym}^{n_1}(V_+) \otimes \operatorname{Sym}^{n_2}(V_+)$. Taking the tensor product $\mathcal{L}_{n_1} \otimes \mathcal{L}_{n_2} \subset D_{n_1 + n_2}$ of optimal lists gives
$$R(n_1 + n_2) \le R(n_1) R(n_2).$$
Also $V_+ = \operatorname{span}(u_0, u_1)$, so $R(n) \le 2^n$ (finite for all $n$, with $\gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+)) \le \log_3 2 \approx 0.6309$).

### 1.2 Single-Qutrit Clifford Preservation of $V_+$ and $D_1$
Let $F_3 = \frac{1}{\sqrt{3}} \begin{pmatrix} 1 & 1 & 1 \\ 1 & \omega & \omega^2 \\ 1 & \omega^2 & \omega \end{pmatrix}$ be the qutrit Fourier gate and $P = \operatorname{diag}(1, \omega, \omega)$ be the diagonal qutrit phase gate ($P = S_3^{\text{sym}}$, since $P |0\rangle = |0\rangle$ and $P |1\rangle = \omega|1\rangle, P |2\rangle = \omega|2\rangle$ — a Clifford gate equal to $Z^0 \cdot \operatorname{diag}(1, \omega, \omega) = \omega^{q^2}$ for $q \in \mathbb{F}_3$!).

**Lemma 1.1 (Clifford Closure on $V_+$ and $D_1$).** *The four single-qutrit Clifford gates $\mathcal{G}_4 := \{U_0 = I,\; U_1 = F_3,\; U_2 = P F_3,\; U_3 = P^2 F_3\}$ satisfy:*
1. *Every $U_\beta \in \mathcal{G}_4$ maps $V_+$ onto $V_+$.*
2. *Every $U_\beta \in \mathcal{G}_4$ permutes the 4 stabilizer rays $D_1$ (up to global phases). Consequently, $U_\beta^{\otimes f}(D_f) = D_f$ for every $f \ge 1$.*
3. *Acting on the standard Norrell ray $|N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{2}}(|1\rangle + |2\rangle) = \frac{1}{\sqrt{2}}(0, 1, 1)^\top \in V_+$, the four images $\{U_\beta |N_{\mathrm{std}}\rangle : \beta = 0, 1, 2, 3\}$ are precisely the 4 simple zeros of $B(D, E) = D(D^3 + 8 E^3)$.*

*Proof.* Directly on $(D, E, E)^\top$:
- $F_3 (D, E, E)^\top = \frac{1}{\sqrt{3}}(D + 2E,\; D - E,\; D - E)^\top \in V_+$ (since $\omega + \omega^2 = -1$!).
- $P^k (D, E, E)^\top = (D, \omega^k E, \omega^k E)^\top \in V_+$ for $k \in \{0, 1, 2\}$.
Hence every $U_\beta \in \mathcal{G}_4$ preserves $V_+$. Checking the action on the 4 stabilizer rays $D_1 = \{u_0, u_1, u_\omega, u_{\omega^2}\}$:
- $U_0 = I$: fixes $(u_0, u_1, u_\omega, u_{\omega^2})$.
- $U_1 = F_3$: $F_3(1,0,0) = u_1$; $F_3(1,1,1) = \sqrt{3} u_0$; $F_3(1,\omega,\omega) = \frac{1}{\sqrt{3}}(1+2\omega, 1-\omega, 1-\omega) \propto (1, \omega^2, \omega^2) = u_{\omega^2}$ (since $\frac{1-\omega}{1+2\omega} = \frac{1-\omega}{\omega - \omega^2} = \frac{1-\omega}{\omega(1-\omega)} = \omega^2$!); $F_3(1,\omega^2,\omega^2) \propto u_\omega$. Thus $F_3$ induces the permutation $(0\;1)(2\;3)$ on $D_1$.
- $P$: fixes $u_0$ and cycles $u_1 \to u_\omega \to u_{\omega^2} \to u_1$. Hence $P F_3$ induces $[2, 0, 1, 3]$ and $P^2 F_3$ induces $[3, 0, 2, 1]$ on $D_1$ (verified numerically to $10^{-15}$ in `test_mask_end_to_end.py`).
Finally, acting on $|N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{2}}(0, 1, 1)^\top$ ($D = 0, E = 1$):
- $U_0 |N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{2}}(0, 1, 1)^\top$: zero of $D = 0$.
- $U_1 |N_{\mathrm{std}}\rangle = F_3 \frac{1}{\sqrt{2}}(0, 1, 1)^\top = \frac{1}{\sqrt{6}}(2, -1, -1)^\top$: $D = -2E \implies D^3 + 8 E^3 = 0$.
- $U_2 |N_{\mathrm{std}}\rangle = P F_3 |N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{6}}(2, -\omega, -\omega)^\top$: $D = -2\omega^2 E \implies D^3 + 8 E^3 = 0$.
- $U_3 |N_{\mathrm{std}}\rangle = P^2 F_3 |N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{6}}(2, -\omega^2, -\omega^2)^\top$: $D = -2\omega E \implies D^3 + 8 E^3 = 0$. $\square$

### 1.3 The Degree-4 Tetrahedral Rational Map $J = [A : B]$ and Exact Ramification Locus
Define the two homogeneous quartic polynomials on $V_+ \cong \mathbb{C}^2$:
$$A(D, E) := E(D^3 - E^3), \qquad B(D, E) := D(D^3 + 8 E^3).$$
- The zero locus $V(A) \subset \mathbb{P}(V_+)$ consists of the **4 simple zeros** $[1:0], [1:1], [1:\omega], [1:\omega^2]$ — precisely the 4 stabilizer rays $D_1$!
- The zero locus $V(B) \subset \mathbb{P}(V_+)$ consists of the **4 simple zeros** $[0:1], [-2:1], [-2\omega^2:1], [-2\omega:1]$ — precisely the 4 Clifford-equivalent Norrell rays $\mathcal{G}_4 |N_{\mathrm{std}}\rangle$!
- $V(A) \cap V(B) = \emptyset$: if $E=0$ then $B = D^4 \neq 0$; if $D^3 = E^3 \neq 0$ then $B = 9 D E^3 \neq 0$.

Thus $J([D:E]) := [A(D, E) : B(D, E)] : \mathbb{P}^1 \to \mathbb{P}^1$ is a well-defined **degree-4** rational morphism (the classical Klein tetrahedral quotient $\mathbb{P}^1 / A_4$ restricted to the $(A, B)$ pair).

**Lemma 1.2 (Exact Wronskian & Ramification Locus of $J$).**
*The Wronskian of $(A, B)$ factors identically as*
$$W(A, B) := \frac{\partial A}{\partial D}\frac{\partial B}{\partial E} - \frac{\partial A}{\partial E}\frac{\partial B}{\partial D} = -4\bigl(D^6 - 20 D^3 E^3 - 8 E^6\bigr) = -4\bigl(D^3 - (1+\sqrt{3})^3 E^3\bigr)\bigl(D^3 - (1-\sqrt{3})^3 E^3\bigr).$$
*Proof.* Direct expansion:
$$\partial_D A = 3 D^2 E, \quad \partial_E A = D^3 - 4 E^3, \quad \partial_D B = 4 D^3 + 8 E^3, \quad \partial_E B = 24 D E^2.$$
Hence
$$W(A, B) = (3 D^2 E)(24 D E^2) - (D^3 - 4 E^3)(4 D^3 + 8 E^3) = 72 D^3 E^3 - (4 D^6 - 8 D^3 E^3 - 32 E^6) = -4(D^6 - 20 D^3 E^3 - 8 E^6).$$
Since $(1 \pm \sqrt{3})^3 = 1 \pm 3\sqrt{3} + 9 \pm 3\sqrt{3} = 10 \pm 6\sqrt{3}$, their sum is $20$ and their product is $100 - 108 = -8$, giving the exact factorization. $\square$

**Corollary 1.3 (Exact Critical Values and $|H_3\rangle$).**
*The ramification locus of $J$ consists of exactly 6 simple ramification points ($e = 2$ each, satisfying Riemann–Hurwitz $2 \cdot 4 - 2 = 6$): the 3 rays $[1+\sqrt{3} : \omega^k]$ and 3 rays $[1-\sqrt{3} : \omega^k]$ ($k \in \{0, 1, 2\}$), lying over the 3 critical values $J_{\mathrm{crit}} = \{1/4,\; \omega/4,\; \omega^2/4\}$. In particular:*
1. *$|H_3\rangle = (1 + \sqrt{3}, 1, 1)^\top$ sits at $J = 1/4$, where $4 A(D, E) - B(D, E) = -(D^2 - 2DE - 2E^2)^2$ has two double roots $D/E = 1 \pm \sqrt{3}$.*
2. *Both target fibres $J = 0$ (Stabilizer, $A = 0$) and $J = \infty$ (Norrell, $B = 0$) are **strictly unramified**, with 4 distinct simple roots each.*

### 1.4 The $\mathrm{SL}_2(\mathbb{Z})$ Affine Chart $r(x)$
To keep all 4 Stabilizer roots, all 4 Norrell roots, and $|H_3\rangle$ finite (no root at $x = \infty$), we introduce the $\mathrm{SL}_2(\mathbb{Z})$ affine chart
$$r(x) := (D(x), E(x), E(x))^\top = (1 - x,\; 1 - 2x,\; 1 - 2x)^\top, \qquad x \in \mathbb{C}.$$
Its inverse on $\mathbb{C}^2 \setminus \{2D - E = 0\}$ is exact:
$$\lambda(D, E) := 2D - E, \qquad x(D, E) := \frac{D - E}{2D - E}, \qquad (D, E) = \lambda(D, E) \cdot \bigl(1 - x(D, E),\; 1 - 2 x(D, E)\bigr).$$
The point at chart infinity ($x = \infty$) corresponds to the ray $[D:E] = [1:2]$, where $A(1, 2) = 2(1 - 8) = -14 \neq 0$ and $B(1, 2) = 1(1 + 64) = 65 \neq 0$, giving the **regular** value $J([1:2]) = -14/65 \notin \{0, \infty\} \cup J_{\mathrm{crit}}$.
Define the univariate quartics $p_A(x) := A(1-x, 1-2x)$ and $p_B(x) := B(1-x, 1-2x)$:
- $\deg p_A = 4$ with leading coefficient $-14 \neq 0$; its 4 distinct simple roots are $x \in \{1/2, 0, \frac{1-\omega}{2-\omega}, \frac{1-\omega^2}{2-\omega^2}\}$, with $\min |p_A'(x)| = 0.25 > 0$.
- $\deg p_B = 4$ with leading coefficient $+65 \neq 0$; its 4 distinct simple roots are $x \in \{1, 3/5, \frac{1+2\omega^2}{1+4\omega^2}, \frac{1+2\omega}{1+4\omega}\}$, with $\min |p_B'(x)| \approx 0.96 > 0$.
- $|H_3\rangle = (1+\sqrt{3}, 1, 1)^\top$ lies at the finite interior real coordinate $x_{H_3} = \frac{\sqrt{3}}{1 + 2\sqrt{3}} \approx 0.38796295$.

Define the **finite exceptional set** $\Sigma \subset \mathbb{C}$ (cardinality $|\Sigma| = 17$):
$$\Sigma := V(p_A) \cup V(p_B) \cup \bigl\{x : J(r(x)) \in J_{\mathrm{crit}}\bigr\} \cup \bigl\{x : J(r(x)) = -14/65\bigr\}.$$
(Four Stabilizer roots, four Norrell roots, six ramification roots, and the three finite roots in the fibre of chart infinity $[1:2]$ — $4 + 4 + 6 + 3 = 17$ points total.) For every **regular point** $x_* \in \mathbb{C} \setminus \Sigma$, the fibre $J^{-1}(J(r(x_*)))$ consists of 4 distinct finite points $\{x_*, x^{(2)}, x^{(3)}, x^{(4)}\} \subset \mathbb{C}$.

---

## 2. Degree-4 Trace Formula and 2-Node Hermite Interpolation

Fix an integer parameter $U \ge 1$ and set
$$M := 4 U, \qquad N := 2 M = 8 U, \qquad k := U + 1.$$
Fix any regular target point $x_* \in \mathbb{C} \setminus \Sigma$, and abbreviate $A_* := p_A(x_*) \neq 0$, $B_* := p_B(x_*) \neq 0$.

### 2.1 Fibre Selector Polynomial $S_{x_*}(x)$
Since $x_* \notin \Sigma$, the quartic polynomial $f_*(x) := B_* p_A(x) - A_* p_B(x)$ has degree 4 (leading coefficient $-14 B_* - 65 A_* \neq 0$ because $J(r(x_*)) \neq -14/65$) and 4 distinct simple roots $x_*, x^{(2)}, x^{(3)}, x^{(4)}$. Define the degree-3 Lagrange selector polynomial
$$S_{x_*}(x) := \prod_{j=2}^{4} \frac{x - x^{(j)}}{x_* - x^{(j)}}, \qquad \deg S_{x_*} = 3, \qquad S_{x_*}(x_*) = 1, \quad S_{x_*}(x^{(j)}) = 0 \;\;(j = 2, 3, 4).$$

### 2.2 Two-Register Moving Fibres and Exact Degree-Bound Lemma
For $t \in \mathbb{C}$, define two linear trajectories in $(A, B)$-space:
$$\begin{aligned}
A_1(t) &:= A_*(1 - t), & B_1(t) &:= B_*\!\left(1 - \tfrac{1}{2} t\right), \\
A_2(t) &:= A_*\!\left(1 - \tfrac{1}{2} t\right), & B_2(t) &:= B_*(1 - t).
\end{aligned}$$
Notice the exact zero crossings at $t = 0, 1, 2$:
- At $t = 0$: $(A_1(0), B_1(0)) = (A_2(0), B_2(0)) = (A_*, B_*)$ (both registers sit at the target fibre $J = A_*/B_*$).
- At $t = 1$: Register 1 hits $A_1(1) = 0, B_1(1) = \frac{1}{2} B_* \neq 0$ (**Stabilizer fibre** $J = 0$); Register 2 hits $A_2(1) = \frac{1}{2} A_* \neq 0, B_2(1) = 0$ (**Norrell fibre** $J = \infty$).
- At $t = 2$: Register 1 hits $A_1(2) = -A_* \neq 0, B_1(2) = 0$ (**Norrell fibre** $J = \infty$); Register 2 hits $A_2(2) = 0, B_2(2) = -B_* \neq 0$ (**Stabilizer fibre** $J = 0$).

For $r \in \{1, 2\}$ and generic $t \in \mathbb{C}$, let $\{x_{r,1}(t), x_{r,2}(t), x_{r,3}(t), x_{r,4}(t)\}$ be the 4 roots of the quartic
$$F_r(x, t) := B_r(t) p_A(x) - A_r(t) p_B(x) = 0.$$
Whenever $F_r(\cdot, t)$ has degree 4 with simple roots, define the single-register trace vector in $\operatorname{Sym}^M(V_+)$:
$$T_r(t) := \sum_{i=1}^{4} S_{x_*}\!\bigl(x_{r,i}(t)\bigr) \cdot \left(\frac{B_r(t)}{p_B(x_{r,i}(t))}\right)^{k} r\bigl(x_{r,i}(t)\bigr)^{\otimes M}.$$
Note that on the fibre $F_r(x, t) = 0$, we have the algebraic identity
$$\frac{B_r(t)}{p_B(x_{r,i}(t))} = \frac{A_r(t)}{p_A(x_{r,i}(t))}$$
whenever both denominators are nonzero! Therefore:
- Near a **Stabilizer node** ($A_r(t_0) = 0, B_r(t_0) \neq 0$, where $p_B(x_{r,i}(t_0)) \neq 0$), we use the pole-free form $\bigl(B_r(t) / p_B(x_{r,i}(t))\bigr)^k$.
- Near a **Norrell node** ($B_r(t_0) = 0, A_r(t_0) \neq 0$, where $p_A(x_{r,i}(t_0)) \neq 0$), we use the identical pole-free form $\bigl(A_r(t) / p_A(x_{r,i}(t))\bigr)^k$.

**Lemma 2.1 (Exact Polynomiality and Degree Bound — Adaptation of Tang Lemma 11 to $V_+$).**
*For every regular $x_* \in \mathbb{C} \setminus \Sigma$ and $M = 4U$, $k = U + 1$:*
1. *Each register trace $T_r(t)$ ($r \in \{1, 2\}$) extends from generic $t$ to a **vector-valued polynomial in $t$** of degree at most $k = U + 1$.*
2. *The bilinear 2-register trace*
   $$W(t) := T_1(t) \otimes T_2(t) \in (\mathbb{C}^3)^{\otimes N}[t]$$
   *is a vector-valued polynomial in $t$ of degree at most $2 k = 2 U + 2$, satisfying $W(0) = r(x_*)^{\otimes N}$.*

*Proof (self-contained via the Residue Theorem on $\mathbb{P}^1$).*
Fix $r \in \{1, 2\}$ and any generic $t$ (where $F_r(\cdot, t)$ has 4 simple finite roots, $B_r(t) \neq 0$, and leading coefficient $\ell_r(t) := -14 B_r(t) - 65 A_r(t) \neq 0$). For any coordinate $j \in \{0, \dots, 3^M - 1\}$ of $r(x)^{\otimes M} = (1-x, 1-2x, 1-2x)^{\otimes M}$, the entry is a univariate polynomial $Q_j(x)$ of degree $\le M = 4U$. Multiplying by $S_{x_*}(x)$ (degree $3$) gives a polynomial $P_j(x) := S_{x_*}(x) Q_j(x)$ of degree at most
$$\deg P_j \le M + 3 = 4 U + 3 = 4 k - 1.$$
Consider the meromorphic 1-form on $\mathbb{P}^1 = \mathbb{C} \cup \{\infty\}$:
$$\eta(x) := \frac{P_j(x) \cdot B_r(t)^k}{p_B(x)^k} \cdot \frac{F_r'(x, t)}{F_r(x, t)}\,dx.$$
At each simple root $x_{r, i}(t)$ of $F_r(x, t) = 0$, the residue of $\eta(x)$ is $P_j(x_{r,i}(t)) (B_r(t)/p_B(x_{r,i}(t)))^k$, so the sum of residues over the 4 roots of $F_r(x, t) = 0$ is precisely $T_{r, j}(t)$. The only other possible poles of $\eta(x)$ on $\mathbb{P}^1$ are:
1. **At $x = \infty$:** $\deg P_j \le 4k - 1$, $\deg(p_B^k) = 4k$, and $F_r'(x, t)/F_r(x, t) = \frac{4}{x} + O(x^{-2})$. Hence $\eta(x) = O(x^{-2})\,dx$ as $x \to \infty$, so $\operatorname{Res}_{x=\infty} \eta(x) = 0$.
2. **At the 4 fixed simple roots $z_1, z_2, z_3, z_4$ of $p_B(x) = 0$:** Since $p_A(z_m) \neq 0$, near $x = z_m$ we write $F_r(x, t) = B_r(t) p_A(x)\bigl(1 - \frac{A_r(t)}{B_r(t)}\frac{p_B(x)}{p_A(x)}\bigr)$ and take its logarithmic derivative:
   $$\frac{F_r'(x, t)}{F_r(x, t)} = \frac{p_A'(x)}{p_A(x)} - \sum_{s=1}^{\infty} \frac{1}{s}\left(\frac{A_r(t)}{B_r(t)}\right)^s \frac{d}{dx}\!\left(\frac{p_B(x)}{p_A(x)}\right)^s.$$
   Because $z_m$ is a simple zero of $p_B(x)$, $\frac{d}{dx}\bigl(p_B(x)^s / p_A(x)^s\bigr)$ vanishes to order $s - 1$ at $z_m$, so after dividing by $p_B(x)^k$ every term with $s \ge k + 1$ is holomorphic at $z_m$ and has zero residue! Only the $k + 1$ terms $0 \le s \le k$ can contribute a nonzero residue, with $t$-dependence $B_r(t)^k (A_r(t)/B_r(t))^s = B_r(t)^{k - s} A_r(t)^s$.

By the Residue Theorem on $\mathbb{P}^1$,
$$T_{r, j}(t) = -\sum_{m=1}^{4} \operatorname{Res}_{x = z_m} \eta(x) = \sum_{s=0}^{k} c_{r, j, s}\, B_r(t)^{k - s} A_r(t)^s,$$
where every $c_{r, j, s} \in \mathbb{C}$ is independent of $t$. Since $A_r(t)$ and $B_r(t)$ are linear in $t$, every $T_{r, j}(t)$ is a polynomial in $t$ of degree at most $k = U + 1$, hence $W(t) = T_1(t) \otimes T_2(t)$ is a polynomial in $t$ of degree at most $2k = 2U + 2$. At $t = 0$, $F_r(x, 0) = f_*(x)$, $S_{x_*}$ selects only $x_*$, and $B_r(0)/p_B(x_*) = 1$, giving $W(0) = r(x_*)^{\otimes N}$. $\square$

### 2.3 Exact 2-Node Hermite Interpolation at $t \in \{1, 2\}$
Since $\deg W(t) \le 2U + 2$, $W(t)$ is uniquely determined by $2U + 3$ Hermite conditions at the two distinct nodes $t = 1$ and $t = 2$:
- At $t = 1$: Taylor coefficients $W^{[j]}(1) := \frac{1}{j!} W^{(j)}(1)$ for $j = 0, 1, \dots, U + 1$ ($d_1 := U + 2$ conditions).
- At $t = 2$: Taylor coefficients $W^{[j]}(2) := \frac{1}{j!} W^{(j)}(2)$ for $j = 0, 1, \dots, U$ ($d_2 := U + 1$ conditions).

Total conditions: $d_1 + d_2 = 2U + 3 = \deg W + 1$. By uniqueness of Hermite interpolation (explicitly, the $(2U+3) \times (2U+3)$ confluent Vandermonde matrix at $t = 1, 2$ has nonzero determinant $(2 - 1)^{d_1 d_2} = 1$), there exist unique **exact rational weights** $h_{1, j} \in \mathbb{Q}$ ($0 \le j \le U+1$) and $h_{2, j} \in \mathbb{Q}$ ($0 \le j \le U$) — independent of $x_*$! — such that
$$r(x_*)^{\otimes N} = W(0) = \sum_{j=0}^{U+1} h_{1, j}\, W^{[j]}(1) + \sum_{j=0}^{U} h_{2, j}\, W^{[j]}(2).$$
(Concrete verified examples from `test_mask_end_to_end.py`: for $U = 1$ ($N = 8$, $\deg W \le 4$), $h_{1} = [8, 4, 4]$, $h_{2} = [-7, 2]$; for $U = 2$ ($N = 16$, $\deg W \le 6$), $h_{1} = [40, 24, 16, 8]$, $h_2 = [-39, 18, -4]$.)

### 2.4 Analytic Implicit Function Theorem at $t \in \{1, 2\}$ (No Puiseux Series)
Fix $t_0 \in \{1, 2\}$ and write $t = t_0 + u$.
- At $t_0 = 1$: $F_1(x, 1) = \frac{1}{2} B_* p_A(x)$ and $F_2(x, 1) = -\frac{1}{2} A_* p_B(x)$.
- At $t_0 = 2$: $F_1(x, 2) = A_* p_B(x)$ and $F_2(x, 2) = -B_* p_A(x)$.

Because $p_A(x)$ and $p_B(x)$ both have **4 distinct simple finite roots** (Section 1.4, $p_A'(z) \neq 0$ on $V(p_A)$ and $p_B'(z) \neq 0$ on $V(p_B)$) and $A_*, B_* \neq 0$, we have $\frac{\partial F_r}{\partial x}(z, t_0) \neq 0$ at every root $z$ of $F_r(x, t_0) = 0$. By the **Analytic Implicit Function Theorem**, each of the 4 roots $x_{r, \alpha}(t_0 + u)$ ($\alpha \in \{0, 1, 2, 3\}$) is a **holomorphic function of $u$** in a neighborhood of $u = 0$ (ordinary integer power series in $u$, ZERO fractional powers / Puiseux branches!):
$$r\bigl(x_{r, \alpha}(t_0 + u)\bigr) = v_{r, \alpha} + d_{r, \alpha}(u), \qquad d_{r, \alpha}(0) = 0,$$
where:
- At the Stabilizer register ($A_r(t_0) = 0$): $v_{r, \alpha} \propto u_\alpha \in D_1$ (the 4 stabilizer atoms!).
- At the Norrell register ($B_r(t_0) = 0$): $v_{r, \beta} \propto U_\beta |N_{\mathrm{std}}\rangle$ (the 4 Clifford-equivalent Norrell rays!).
- The scalar trace prefactor $w_r^{(\alpha)}(t_0 + u) := S_{x_*}(x_{r,\alpha}(t_0 + u)) \cdot \bigl(B_r/p_B \text{ or } A_r/p_A\bigr)^k$ is holomorphic at $u = 0$ (pole-free, since $p_B \neq 0$ on $V(p_A)$ and $p_A \neq 0$ on $V(p_B)$).

Expanding $W(t_0 + u) = \sum_{\alpha=0}^{3} \sum_{\beta=0}^{3} W_{\alpha, \beta}(t_0 + u)$ over the **$4 \times 4 = 16$ branch pairs**, each branch is
$$W_{\alpha, \beta}(t_0 + u) = w_{\alpha, \beta}(t_0 + u) \cdot \bigl(v_{1, \alpha} + d_{1, \alpha}(u)\bigr)^{\otimes M} \otimes \bigl(v_{2, \beta} + d_{2, \beta}(u)\bigr)^{\otimes M},$$
with holomorphic scalar prefactor $w_{\alpha, \beta}(t_0 + u) := w_1^{(\alpha)}(t_0 + u) w_2^{(\beta)}(t_0 + u)$.

---

## 3. Boolean-Mask Derivative Recovery (Tang Appendix C Proved End-to-End for $V_+$)

We now prove how to express the Taylor coefficients $[u^j] W_{\alpha, \beta}(t_0 + u)$ for ALL $j \in \{0, 1, \dots, U + 1\}$ simultaneously using only masks of Hamming weight $|y| \ge a$.

### 3.1 The 5-Line Boolean-Layer Identity
**Lemma 3.1 (Boolean-Layer Identity).** *Let $m \ge a \ge 1$ be integers, and let $P(y_1, \dots, y_m)$ be any polynomial (with coefficients in any complex vector space $E$) of total degree $\deg P \le m - a$. Then*
$$P(0, \dots, 0) = \sum_{y \in \{0, 1\}^m:\; |y| \ge a} (-1)^{|y| - a} \binom{|y| - 1}{a - 1} P(y).$$
*Proof.* By linearity it suffices to check every monomial $P(y) = \prod_{i \in S} y_i$ with $S \subset [m]$ and $s := |S| \le m - a$. Using the upper-negation identity $(-1)^{w - a}\binom{w - 1}{a - 1} = \binom{-a}{w - a}$, setting $r := w - a$, and rewriting $\binom{m - s}{w - s} = \binom{m - s}{m - w} = \binom{m - s}{(m - a) - r}$ (which vanishes automatically whenever $w < s$):
$$\sum_{y \supseteq S:\; |y| \ge a} (-1)^{|y|-a}\binom{|y|-1}{a-1} = \sum_{r=0}^{m-a} \binom{-a}{r}\binom{m - s}{(m - a) - r} = [z^{m - a}]\Bigl((1 + z)^{-a}(1 + z)^{m - s}\Bigr) = \binom{m - a - s}{m - a}.$$
Since $0 \le s \le m - a$, we have $0 \le m - a - s \le m - a$, so $\binom{m - a - s}{m - a}$ equals $1$ if $s = 0$ and $0$ if $1 \le s \le m - a$, matching $P(0, \dots, 0) = \mathbf{1}_{s = 0}$ identically. $\square$

### 3.2 Slot-Multiplier Polynomial $P_{\alpha, \beta, j}(y)$ and Exact Degree Check
Choose integers $m > a \ge 1$ satisfying the **exact degree budget**
$$m - a = U + 1.$$
Define the mask cutoff $x_0 := a / m \in (0, 1)$. Then
$$U = (1 - x_0) m - 1, \qquad M = 4 U = 4(1 - x_0) m - 4, \qquad N = 2 M = 8(1 - x_0) m - 8.$$
For each site $i \in \{1, \dots, M\}$ in Register $r \in \{1, 2\}$, assign a finite multiset (slot list) $I_{r, i} = (b_1, \dots, b_{k_{r, i}})$ of bit indices $b_\ell \in \{1, \dots, m\}$ with arity $k_{r, i} \in \{0, 1, \dots, K_{\max}\}$ (where $K_{\max} = 5{,}000$ is a fixed constant independent of $m$), and define the linear-in-$y$ **site multiplier**
$$s_{r, i}(y) := 1 - \sum_{\ell=1}^{k_{r, i}} y_{b_\ell} \in \mathcal{A} := \bigl\{1, 0, -1, -2, \dots, 1 - K_{\max}\bigr\}.$$
Notice that:
- $s_{r, i}(\mathbf{0}) = 1$ for every site $(r, i)$.
- $s_{r, i}(y) = 0$ **if and only if** $\sum_{\ell=1}^{k_{r,i}} y_{b_\ell} = 1$ (exact unique-hit condition!).
- For any fixed $y \in \{0, 1\}^m$, define the mask-modulated branch series
  $$\widetilde{W}_{\alpha, \beta}(t_0 + u;\; y) := w_{\alpha, \beta}(t_0 + u) \cdot \left(\bigotimes_{i=1}^{M} \bigl(v_{1,\alpha} + s_{1, i}(y)\, d_{1,\alpha}(u)\bigr)\right) \otimes \left(\bigotimes_{i=1}^{M} \bigl(v_{2,\beta} + s_{2, i}(y)\, d_{2,\beta}(u)\bigr)\right).$$

**Lemma 3.2 (Boolean Degree Preservation with Scalar Trace Series).**
*For every $j \in \{0, 1, \dots, U + 1\}$, the Taylor coefficient $P_{\alpha, \beta, j}(y) := [u^j] \widetilde{W}_{\alpha, \beta}(t_0 + u;\; y)$ is a polynomial in $(y_1, \dots, y_m)$ of total degree at most $j \le U + 1 = m - a$, satisfying $P_{\alpha, \beta, j}(\mathbf{0}) = [u^j] W_{\alpha, \beta}(t_0 + u)$.*

*Proof.* Expand $w_{\alpha, \beta}(t_0 + u) = \sum_{p \ge 0} c_p u^p$ (whose coefficients $c_p$ are **independent of $y$**!) and $d_{r, \gamma}(u) = \sum_{q \ge 1} d_{r, \gamma, q} u^q$ (note the sum starts at $q = 1$ because $d_{r, \gamma}(0) = 0$!). In the product over all $2M$ sites, every factor of $s_{r, i}(y)$ (which has degree $\le 1$ in $y$) is paired with a factor of $d_{r, \gamma}(u)$, which carries a power of $u$ of degree $\ge 1$. Therefore, any term contributing to $[u^j]$ uses at most $j$ factors of $s_{r, i}(y)$ (since $p \ge 0$ and each $s$-factor costs $\ge 1$ in $u$-degree), so its total degree in $y$ is at most $j \le U + 1 = m - a$. Evaluating at $y = \mathbf{0}$ sets $s_{r, i}(\mathbf{0}) = 1$ everywhere, recovering $W_{\alpha, \beta}(t_0 + u)$. $\square$

Applying Lemma 3.1 to $P_{\alpha, \beta, j}(y)$ immediately yields the **exact Boolean-mask reconstruction** for every $j \in \{0, \dots, U + 1\}$:
$$[u^j] W_{\alpha, \beta}(t_0 + u) = \sum_{y \in \{0, 1\}^m:\; |y| \ge a} (-1)^{|y| - a} \binom{|y| - 1}{a - 1} [u^j] \widetilde{W}_{\alpha, \beta}(t_0 + u;\; y).$$

### 3.3 Structure of Each Retained Mask Term and $u$-Independent Common $D_N$-List
Fix a node $t_0 \in \{1, 2\}$, branch pair $(\alpha, \beta) \in \{0, 1, 2, 3\}^2$, and retained mask $y \in \{0, 1\}^m$ ($|y| \ge a$).
For each register $r \in \{1, 2\}$, partition its $M$ sites by the exact value of $s_{r, i}(y) \in \mathcal{A}$:
- **Pinned sites ($s_{r, i}(y) = 0$):** At these sites, $v_{r, \gamma} + 0 \cdot d_{r, \gamma}(u) = v_{r, \gamma}$ is **constant in $u$**!
  - Let $f_S(y)$ be the number of sites with $s_{r, i}(y) = 0$ in the Stabilizer register ($r = 1$ at $t_0 = 1$, $r = 2$ at $t_0 = 2$). Up to a global scalar, these $f_S(y)$ sites form the single pure-product stabilizer state $u_\alpha^{\otimes f_S(y)} \in D_{f_S(y)}$ (pure-product rank **1**!).
  - Let $f_N(y)$ be the number of sites with $s_{r, i}(y) = 0$ in the Norrell register ($r = 2$ at $t_0 = 1$, $r = 1$ at $t_0 = 2$). Up to a global scalar, these $f_N(y)$ sites form $U_\beta^{\otimes f_N(y)} |N_{\mathrm{std}}\rangle^{\otimes f_N(y)}$. By Lemma 1.1(2), $U_\beta^{\otimes f_N}(D_{f_N}) = D_{f_N}$, so its pure-product decomposition in $D_{f_N(y)}$ has size **exactly** $\chi_{\mathrm{prod}}(|N_{\mathrm{std}}\rangle^{\otimes f_N(y)}) \le C_N 3^{p_N f_N(y)}$.
- **Moving groups ($s \in \mathcal{A} \setminus \{0\}$):** For each register $r \in \{1, 2\}$ and each nonzero multiplier $s \in \mathcal{A} \setminus \{0\} = \{1, -1, -2, \dots, 1 - K_{\max}\}$, let $G_{r, s}(y) := \{i \in [M] : s_{r, i}(y) = s\}$ and $n_{r, s}(y) := |G_{r, s}(y)|$.
  - Every site in $G_{r, s}(y)$ carries the **identical** single-qutrit curve $\psi_{r, \gamma, s}(u) := v_{r, \gamma} + s \cdot d_{r, \gamma}(u) \in V_+[[u]]$.
  - Hence the tensor product over $G_{r, s}(y)$ is $\psi_{r, \gamma, s}(u)^{\otimes n_{r, s}(y)} \in \operatorname{Sym}^{n_{r, s}(y)}(V_+)[[u]]$.
  - Because $\operatorname{Sym}^n(V_+)$ is a closed linear subspace of $(\mathbb{C}^3)^{\otimes n}$, **every Taylor coefficient** $[u^q]\bigl(\psi_{r, \gamma, s}(u)^{\otimes n_{r, s}(y)}\bigr)$ ($q \ge 0$) lies inside $\operatorname{Sym}^{n_{r, s}(y)}(V_+)$, and is therefore spanned by the **single $u$-independent optimal pure-product list** $\mathcal{L}_{n_{r, s}(y)} \subset D_{n_{r, s}(y)}$ of cardinality $R(n_{r, s}(y))$!
- **Tensor product across all groups (simultaneous for ALL Taylor orders $j = 0, \dots, U+1$!):**
  Because multiplying by the scalar power series $w_{\alpha, \beta}(t_0 + u)$ and extracting $[u^j]$ via the Leibniz rule only takes linear combinations of tensor products of Taylor coefficients from the moving groups (while pinned sites stay fixed!), **every Taylor coefficient $[u^j] \widetilde{W}_{\alpha, \beta}(t_0 + u; y)$ for ALL $j \in \{0, \dots, U+1\}$** lies in the linear span of the single pure-product list
  $$\mathcal{L}(t_0, \alpha, \beta, y) \subset D_N$$
  obtained by tensoring:
  - $\{u_\alpha^{\otimes f_S(y)}\}$ (size $1$),
  - $U_\beta^{\otimes f_N(y)}(\mathcal{L}_N(f_N(y)))$ (size $\le C_N 3^{p_N f_N(y)}$),
  - $\mathcal{L}_{n_{r, s}(y)}$ for each $(r, s) \in \{1, 2\} \times (\mathcal{A} \setminus \{0\})$ with $n_{r, s}(y) > 0$.

  Its exact cardinality satisfies:
  $$|\mathcal{L}(t_0, \alpha, \beta, y)| \le C_N 3^{p_N f_N(y)} \prod_{\substack{r \in \{1, 2\},\; s \in \mathcal{A}\setminus\{0\} \\ n_{r, s}(y) > 0}} R\bigl(n_{r, s}(y)\bigr),$$
  where the number of moving groups is at most **$K_0 := 2 |\mathcal{A} \setminus \{0\}| = 2 K_{\max} = 10{,}000$** (a **fixed constant** independent of $m, U, N$!), every moving group obeys **$n_{r, s}(y) \le M = N / 2$** deterministically, and $\sum_{r, s} n_{r, s}(y) = N - f_S(y) - f_N(y)$.

---

## 4. Homogenized Lagrange Bridge to ALL Rays in $V_+$ (Including $|H_3\rangle$ and Ramification Points)

Notice that the construction in Sections 2–3 works for any **regular** point $x_* \in \mathbb{C} \setminus \Sigma$, producing a pure-product list $\mathcal{L}_{x_*} \subset D_N$ spanning $r(x_*)^{\otimes N}$. Crucially, $|H_3\rangle = (1 + \sqrt{3}, 1, 1)^\top$ lies in the **exceptional** set $\Sigma$ (ramification point $J = 1/4$). We now bridge to **all** of $\operatorname{Sym}^N(V_+)$ — including $|H_3\rangle$, all 6 ramification rays, chart infinity $(1, 2, 2)^\top$, Stabilizer rays, and Norrell rays — at cost only a linear factor $(N + 1)$ and **zero** exponent loss.

**Lemma 4.1 (Homogenized Lagrange / Vandermonde Basis Bridge).**
*Choose any $N + 1$ distinct regular rational points $x_0, x_1, \dots, x_N \in \mathbb{Q} \setminus \Sigma$. Then:*
1. *The $N + 1$ pure symmetric tensors $r(x_0)^{\otimes N}, \dots, r(x_N)^{\otimes N}$ form a linear basis of $\operatorname{Sym}^N(V_+)$.*
2. *For EVERY vector $(D, E, E)^\top \in V_+$ (including $|H_3\rangle$ at $J = 1/4$, chart infinity $(1, 2, 2)^\top$ where $2D - E = 0$, and every point of $\Sigma$),*
   $$(D, E, E)^{\otimes N} = \sum_{r=0}^{N} \left(\prod_{\substack{0 \le r' \le N \\ r' \neq r}} \frac{(D - E) - x_{r'}(2D - E)}{x_r - x_{r'}}\right) r(x_r)^{\otimes N}.$$
3. *Consequently, the union $\mathcal{L}_N := \bigcup_{r=0}^{N} \mathcal{L}_{x_r} \subset D_N$ spans all of $\operatorname{Sym}^N(V_+)$ and satisfies $R(N) \le \sum_{r=0}^{N} |\mathcal{L}_{x_r}|$.*

*Proof.* Set $\lambda := 2D - E$ and $\mu := D - E$. Then $(D, E) = (\lambda - \mu,\; \lambda - 2\mu)$, so $(D, E, E)^{\otimes N}$ is a homogeneous polynomial of degree $N$ in $(\lambda, \mu)$ with coefficients in $\operatorname{Sym}^N(V_+)$, while $r(x_r)^{\otimes N}$ is its evaluation at $(\lambda, \mu) = (1, x_r)$. By the homogenized univariate Lagrange interpolation identity on the $N + 1$ distinct points $x_0, \dots, x_N$:
$$P(\lambda, \mu) = \sum_{r=0}^{N} \left(\prod_{r' \neq r} \frac{\mu - x_{r'} \lambda}{x_r - x_{r'}}\right) P(1, x_r)$$
holds identically as a polynomial identity in $\mathbb{C}[\lambda, \mu]$ (check at $\lambda = 1$: it reduces to standard degree-$N$ Lagrange interpolation at $x_0, \dots, x_N$; by homogeneity of degree $N$ it holds for all $(\lambda, \mu) \in \mathbb{C}^2$, including $\lambda = 0$!). Since every $\mathcal{L}_{x_r} \subset D_N$, their union lies strictly inside $D_N$. $\square$

*(Executable verification: `test_mask_end_to_end.py` executes this exact homogenized Lagrange bridge over the union common $D_8$-list in full $\mathbb{C}^{6561}$, reconstructing $|H_3\rangle^{\otimes 8}$ to `rel_err = 1.15e-12`, chart infinity $(1,2,2)^{\otimes 8}$ to `6.32e-13`, $|0\rangle^{\otimes 8}$ to `7.46e-12`, and $|N_{\mathrm{std}}\rangle^{\otimes 8}$ to `2.41e-13`, as well as $|H_3\rangle^{\otimes 16}$ at $N = 16$ via 17-ray Lagrange to `7.58e-12`.)*

---

## 5. Exact-Integer-Copy Shuffle Architecture, 4-Line AM-GM Lemma 12, and $\limsup$ Closure

### 5.1 Random Slot Distribution on Exact Integer Multiples $m = D \cdot \ell$
Fix $b \in \mathbb{Q} \cap (p_N, 1)$, cutoff $x_0 = \frac{1}{5000}$, cap $K_{\max} = 5{,}000$, and exact rational pool densities satisfying $\rho_{\mathrm{tot}}^{(S)}, \rho_{\mathrm{tot}}^{(N)} \le \frac{39991}{10000} < \frac{39992}{10000} = 4(1 - x_0)$. Let $D \in \mathbb{Z}_{\ge 1}$ be the integrality period (the $\mathrm{lcm}$ of $5000$, $4$ if `RS-pairs` is used, and all pool density denominators; $D \in \{70{,}000, 210{,}000\}$ across our 4 certificates).

For every integer $m = D \cdot \ell$ ($\ell \ge 1$):
- $a = x_0 m \in \mathbb{Z}_{\ge 1}$, $U = (1 - x_0)m - 1 \in \mathbb{Z}_{\ge 1}$, and $M = 4U = 4(1 - x_0) m - 4 \ge \rho_{\mathrm{tot}} m + 3$ (because $(4(1-x_0) - 3.9991) m = 10^{-4} m \ge 7 > 4$ for every $\ell \ge 1$!).
- Any leftover $M - \rho_{\mathrm{tot}} m \ge 3$ sites in a register are assigned arity $0$ ($s_i(y) \equiv 1 \in \mathcal{A}$, cost factor $1$, zero log contribution).
- At each node $t_0 \in \{1, 2\}$, the Stabilizer register and Norrell register are filled using **mutually independent** random slot pools as follows:

1. **Pool 1 (Stabilizer $k = 1$ without replacement, density $\rho_1 \in \mathbb{Q} \cap (0, 1)$):** Take 1 copy of the $m$ mask bits, shuffle uniformly at random, assign the first $\rho_1 m$ bits to $\rho_1 m$ arity-1 Stabilizer sites, and discard the remaining $(1 - \rho_1)m$ slots.
2. **Pool 2 (Primary theorems only — Stabilizer `RS-pairs(1/2, 7, 6)`, density $13/4 = 3.25$):** Draw a uniform random partition $[m] = A \sqcup B$ with $|A| = |B| = m/2$. Take $7$ copies of every bit in $A$ ($S_A m = \frac{7}{2} m$ slots) and $6$ copies of every bit in $B$ ($S_B m = 3 m$ slots). Independently shuffle the $A$-slots and the $B$-slots uniformly at random, then pair them into:
   - $d_{AB} m = 3 m$ cross-pairs $(A_i, B_i)$, and
   - $d_{AA} m = \frac{1}{4} m$ same-group pairs $(A_{2j-1}, A_{2j})$,
   consuming all $3.5 m + 3.0 m$ slots with **zero waste** across $3.25 m$ arity-2 Stabilizer sites.
3. **Pool 3 (Uniform exact-integer higher Stabilizer pools $(k, c_k)$ with $c_k \in \mathbb{Z}_{\ge 1}$, density $c_k / k$):** For each $(k, c_k)$ (e.g. $(6, 2), (14, 2)$ in Theorem 1A; $(2, 6), (6, 2), (14, 2)$ in Pure-1-Pool), take $c_k$ copies of all $m$ bits, shuffle uniformly at random, and deal into $\frac{c_k}{k} m$ arity-$k$ sites with **zero waste**.
4. **Pool 4 (Discrete independent Stabilizer & Norrell pools $(k, \rho_k)$):** Each of the $\rho_k m$ sites independently draws $k$ bit indices i.i.d. uniformly from $[m]$ (with replacement).
5. **Pool 5 (Random-arity Norrell harmonic tail $(M_N, K_{\max} = 5000, \rho_{tN})$):** Each of the $\rho_{tN} m$ independent Norrell sites independently draws an arity $K \in \{M_N, \dots, K_{\max}\}$ from the exact probability distribution
   $$p_k := \frac{M_N - 1}{k(k - 1)} \quad (M_N \le k < K_{\max}), \qquad p_{K_{\max}} := \sum_{k=K_{\max}}^{\infty} \frac{M_N - 1}{k(k - 1)} = \frac{M_N - 1}{K_{\max} - 1},$$
   and then draws $K$ bit indices i.i.d. uniformly from $[m]$.

### 5.2 Exact Log-Expectation Upper Bounds for Every Pool
Fix any mask $y \in \{0, 1\}^m$ of Hamming weight $|y| = x m$ ($x \in [x_0, 1]$), and set $q_S := 3^{-b}$, $q_N := 3^{p_N - b}$. Because all pools are **mutually independent** given $y$, the expectation factorizes exactly:
$$\mathbb{E}\bigl[q_S^{f_S(y)} q_N^{f_N(y)}\bigr] = \prod_{\text{pool } P} \mathbb{E}\bigl[q_P^{Z_P(y)}\bigr].$$
We bound each pool factor rigorously:

- **Pool 1 ($k = 1$ without replacement):** Let $X_1, \dots, X_m \stackrel{\text{iid}}{\sim} \mathrm{Bern}(x)$. Conditioned on $\sum X_r = x m$, $(X_1, \dots, X_m)$ is identical in law to a uniform permutation of $y$. Since $x m$ is a mode of $\mathrm{Bin}(m, x)$, $\mathbb{P}(\sum X_r = x m) \ge \frac{1}{m+1}$. For any $V_1 > 0$, nonnegativity of $q_S^{Z_1} V_1^{\sum X_r}$ gives
  $$\mathbb{E}\bigl[q_S^{Z_1}\bigr] \le (m + 1) V_1^{-x m} \mathbb{E}_{\mathrm{iid}}\bigl[q_S^{Z_1} V_1^{\sum X_r}\bigr] = (m + 1) \exp\!\Bigl(m\bigl[\rho_1 \ln(1 - x + q_S V_1 x) + (1 - \rho_1)\ln(1 - x + V_1 x) - x \ln V_1\bigr]\Bigr).$$
- **Pool 3 (Uniform exact-integer $(k, c_k)$ shuffle):** Identical exponential tilting on $c_k m$ i.i.d. $\mathrm{Bern}(x)$ slots (mode probability $\ge \frac{1}{c_k m + 1}$): for any $V > 0$, each arity-$k$ group scores $q_S$ iff exactly one of its $k$ slots is $1$, so
  $$\mathbb{E}\bigl[q_S^{Z_{k, c_k}}\bigr] \le (c_k m + 1) \exp\!\Bigl(m \cdot \frac{c_k}{k}\Bigl[\ln\!\bigl((1 - x + V x)^k - k(1 - q_S) V x (1 - x)^{k-1}\bigr) - k x \ln V\Bigr]\Bigr).$$
- **Pool 4 (Discrete independent site of arity $k$):** Exact value $\bigl(1 - (1 - q) k x (1 - x)^{k-1}\bigr)^{\rho_k m}$ (no conditioning prefactor!).
- **Pool 5 (Random-arity Norrell harmonic tail, $K_{\max} = 5{,}000$):** For one tail site,
  $$\mathbb{E}\bigl[q_N^{\mathbf{1}_{s=0}}\bigr] = 1 - (1 - q_N) \sum_{k=M_N}^{K_{\max}} p_k \, k x (1 - x)^{k-1}.$$
  **Tail-Cap Monotonicity Check:** $\frac{(k+1)(1-x)}{k} \le 1 \iff k \ge \frac{1}{x} - 1$. Since $x \ge x_0 = \frac{1}{5000}$ and $K_{\max} = 5{,}000 \ge \lceil 1/x_0 \rceil - 1$, we have $K_{\max} x (1-x)^{K_{\max}-1} \ge k x (1-x)^{k-1}$ for **all $k \ge K_{\max}$** and **all $x \in [x_0, 1]$**. Hence
  $$\sum_{k=M_N}^{K_{\max}} p_k k x (1-x)^{k-1} \ge \sum_{k=M_N}^{\infty} \frac{M_N - 1}{k(k-1)} k x (1-x)^{k-1} = (M_N - 1) x \sum_{j=M_N - 1}^{\infty} \frac{(1-x)^j}{j} = (M_N - 1) x \left(-\ln x - \sum_{j=1}^{M_N - 2} \frac{(1-x)^j}{j}\right).$$
  Applying $\ln(1 - w) \le -w$ (valid for all $w < 1$) and raising to the $\rho_{tN} m$ power yields:
  $$\ln \mathbb{E}\bigl[q_N^{Z_{\mathrm{tail}}}\bigr] \le -m \cdot (1 - q_N) \rho_{tN} (M_N - 1) x \left(-\ln x - \sum_{j=1}^{M_N - 2} \frac{(1-x)^j}{j}\right).$$
  Notice this avoids both any infinite-arity rounding error and any Jensen reversal!

### 5.3 Pool 2 (`RS-pairs(1/2, 7, 6)`) and the Elementary 4-Line AM-GM Lemma 12
Given $y$ of weight $x m$, let $k_A = u \cdot \frac{m}{2}$ and $k_B = v \cdot \frac{m}{2}$ be the random weights in the uniform half-split $(A, B)$, parametrized by $u(t) = x + \frac{1}{2} t$, $v(t) = x - \frac{1}{2} t$ for $t \in (-t_{\lim}, t_{\lim})$ with $t_{\lim} = 2\min(x, 1-x)$.
By the standard binomial-entropy bound $\frac{1}{m+1} e^{m H_e(p)} \le \binom{m}{pm} \le e^{m H_e(p)}$:
$$\mathbb{P}(k_A, k_B) = \frac{\binom{m/2}{u m/2} \binom{m/2}{v m/2}}{\binom{m}{x m}} \le (m + 1) \exp\!\Bigl(-m\bigl[\tfrac{1}{2} D(u \| x) + \tfrac{1}{2} D(v \| x)\bigr]\Bigr).$$
Conditioned on $(u, v)$, applying exponential tilting with $(V, W)$ to the $S_A m = \frac{7}{2} m$ i.i.d. $\mathrm{Bern}(u)$ slots and $S_B m = 3 m$ i.i.d. $\mathrm{Bern}(v)$ slots (mode probabilities $\ge \frac{1}{(3.5m+1)(3m+1)}$) and summing over at most $m + 1$ integer values of $k_A$ gives
$$\mathbb{E}\bigl[q_S^{Z_2}\bigr] \le (m + 1)^2 (3.5 m + 1)(3 m + 1) \exp\!\Bigl(m \sup_{t \in [-t_{\lim}, t_{\lim}]} G_2(x, t;\; V, W)\Bigr),$$
where (writing $P_{AB}(u, v) := (1-u)(1-v) + q_S V u(1-v) + q_S W (1-u)v + V W u v$ and $P_{AA}(u) := (1-u)^2 + 2 q_S V u(1-u) + V^2 u^2$):
$$G_2(x, t;\; V, W) := 3 \ln P_{AB}(u, v) + \tfrac{1}{4}\ln P_{AA}(u) - \tfrac{7}{2} u \ln V - 3 v \ln W - \tfrac{1}{2} D(u \| x) - \tfrac{1}{2} D(v \| x).$$

**Lemma 5.1 (4-Line AM-GM Strong Concavity — Lemma 12 for `RS-pairs(1/2, 7, 6)`).**
*Fix $q \in (0, 1)$, $x \in (0, 1)$, and $V, W \ge q$ such that*
$$c_{\mathrm{AA}}(q, V) := \frac{1}{8} - \frac{1 - q}{4(1 + q)} \max\!\left(V, \frac{1}{V}\right) > 0.$$
*Then for every $t \in (-t_{\lim}, t_{\lim})$,*
$$\frac{\partial^2}{\partial t^2} G_2(x, t;\; V, W) \le -\frac{2\, c_{\mathrm{AA}}(q, V)}{x(1 - x)} < 0.$$
*Consequently, for EVERY interior reference point $t_0 \in (-t_{\lim}, t_{\lim})$,*
$$\sup_{t \in [-t_{\lim}, t_{\lim}]} G_2(x, t;\; V, W) \le G_2(x, t_0;\; V, W) + \frac{x(1 - x)}{4\, c_{\mathrm{AA}}(q, V)} \bigl(\partial_t G_2(x, t_0;\; V, W)\bigr)^2.$$

*Proof.* Differentiate each term of $G_2$ twice in $t$ ($u' = \frac{1}{2}$, $v' = -\frac{1}{2}$; linear terms vanish):
1. **$AB$-pairs are strictly concave:** Since $u v = x^2 - \frac{1}{4} t^2$ and $V, W \ge q$,
   $$P_{AB}''(t) = -\frac{1}{2}(1 - q V - q W + V W) = -\frac{1}{2}\bigl[(V - q)(W - q) + (1 - q^2)\bigr] < 0.$$
   Hence $(\ln P_{AB})'' = (P_{AB}'' P_{AB} - (P_{AB}')^2)/P_{AB}^2 \le P_{AB}'' / P_{AB} < 0$.
2. **$AA$-pairs bounded by AM-GM:** Write $P_{AA}(u) = A u^2 + B u + 1$ with $A = 1 - 2 q V + V^2 = (V - q)^2 + (1 - q^2) > 0$ and $B = 2(q V - 1)$. Exact algebra gives
   $$P_{AA}'' P_{AA} - (P_{AA}')^2 = (4 A - B^2) - 2 A P_{AA} = 4 V^2(1 - q^2) - 2 A P_{AA}(u) \le 4 V^2(1 - q^2).$$
   By AM-GM, $4 V u(1 - u) \le (1 - u + V u)^2$, so $P_{AA}(u) = (1 - u + V u)^2 - 2(1-q) V u(1-u) \ge \frac{1+q}{2}(1 - u + V u)^2$. Also $(1 - u + V u)^2 \ge \min(1, V)^2$, hence $(1 - u + V u)^4 \ge 4 V u(1-u) \min(1, V)^2$. Therefore
   $$\frac{d^2}{du^2} \ln P_{AA}(u) \le \frac{4 V^2 (1 - q^2)}{\frac{(1+q)^2}{4} \cdot 4 V u(1-u) \min(1, V)^2} = \frac{4(1 - q)}{1 + q} \max\!\left(V, \frac{1}{V}\right) \cdot \frac{1}{u(1 - u)}.$$
   Multiplying by $d_{AA} (u')^2 = \frac{1}{4} \cdot \frac{1}{4} = \frac{1}{16}$ gives $\partial_t^2 [\frac{1}{4} \ln P_{AA}(u(t))] \le \frac{1-q}{4(1+q)}\max(V, 1/V) \cdot \frac{1}{u(1-u)}$.
3. **Hypergeometric KL curvature:** $\partial_t^2\bigl[-\frac{1}{2} D(u\|x) - \frac{1}{2} D(v\|x)\bigr] = -\frac{1}{8 u(1-u)} - \frac{1}{8 v(1-v)}$.
4. **Sum + convexity of $z \mapsto \frac{1}{z(1-z)}$:** Combining (1)–(3) and noting $\frac{1}{8} > c_{\mathrm{AA}} > 0$ gives
   $$\partial_t^2 G_2 \le -c_{\mathrm{AA}}\left(\frac{1}{u(1-u)} + \frac{1}{v(1-v)}\right) \le -\frac{2 c_{\mathrm{AA}}}{x(1-x)},$$
   where the last step is Jensen's inequality on convex $z \mapsto \frac{1}{z(1-z)}$ at $\frac{u + v}{2} = x$.
Finally, by Taylor's theorem with Lagrange remainder and continuity up to $\pm t_{\lim}$, $G_2(t) \le G_2(t_0) + G_2'(t_0)(t - t_0) - \frac{C}{2}(t - t_0)^2 \le G_2(t_0) + \frac{(G_2'(t_0))^2}{2 C}$ with $C = \frac{2 c_{\mathrm{AA}}}{x(1-x)}$. $\square$

*(Remark: Setting $t_0(x) = \lambda_0 x(1-x)$ with $|\lambda_0| < 2$ guarantees $u_0(x), v_0(x) \in (0, 1)$ on all of $(0, 1)$, and $H_e(x) - \frac{1}{2} D(u_0\|x) - \frac{1}{2} D(v_0\|x) = \frac{1}{2} H_e(u_0) + \frac{1}{2} H_e(v_0)$ cancels $H_e(x)$ identically!)*

### 5.4 Zero-Gap Verification on $(0, 1]$ and $\limsup$ Closure (No Quantifier Circularity)
Let $\Psi(x; b)$ denote the sum of $H_e(x)$ plus the exact upper bounds from Pools 1–5 (with piecewise rational trial parameters on $[x_{\mathrm{ana}}, x_{\mathrm{hi}}]$). We certify $\Psi(x; b) < 0$ across **all $x \in (0, 1]$** in three gapless regions:
- **Region 1 ($x \in (0, x_{\mathrm{ana}}]$):** Taking $V = W = 1$ in Pools 1–3 (using $u v = x^2 - t^2/4 \le x^2 \implies P_{AB}(u, v; 1, 1) \le 1 - 2 c_S x(1-x)$ for every $t$), dropping $P_{AA}$ and discrete pools ($\le 0$), and using $H_e(x) \le x(\ln(1/x) + 1)$ gives
  $$\Phi(x; b) \le x\Bigl[-(\alpha_{\mathrm{tail}} - 1)\ln\frac{1}{x} + 1 - \beta_{\mathrm{lin}} + \alpha_{\mathrm{tail}} H_{M_N - 2}\Bigr],$$
  where $\alpha_{\mathrm{tail}} = \rho_{tN}(M_N - 1)(1 - q_N) > 1$ and $\beta_{\mathrm{lin}} = (1 - q_S)\bigl[\rho_1 + 6 \mathbf{1}_{\mathrm{RS}}(1 - x_{\mathrm{ana}}) + \sum_{(k,c)} c(1 - x_{\mathrm{ana}})^{k-1}\bigr]$. Since $\alpha_{\mathrm{tail}} > 1$, the bracket is strictly increasing in $x$; checking it is strictly $< 0$ at $x = x_{\mathrm{ana}}$ in 50-digit `mpmath.iv` proves $\Phi(x; b) < 0$ for all $x \in (0, x_{\mathrm{ana}}]$.
- **Region 2 ($x \in [x_{\mathrm{ana}}, 99/100]$):** Certified gaplessly by $< 320$ rational boxes using 50-digit forward-mode interval automatic differentiation (`IvDual`) with exact cancellation-free `d_entropy` and monotonic `d_tail_xS` ($\frac{d}{dx}[x S(x)] = S(x) - (1-x)^{M_N-2}$), taking $\min(\Psi(X).b,\; \Psi(x_m).b + \frac{w}{2}\max|\Psi'(X)|) < -1.6 \times 10^{-8} < 0$.
- **Region 3 ($x \in [99/100, 1]$):** Dropping all pools except Pool 1 at $V_1 = 1$ leaves $H_e(x) + \rho_1 \ln(1 - (1 - q_S)x)$, which is strictly decreasing on $[1/2, 1]$. Checking its value at $x = 99/100$ is strictly $< -0.034 < 0$ in 50-digit `mpmath.iv` covers all $x \in [99/100, 1]$.

In particular, on the compact retained-mask domain $[x_0, 1] \subset [x_{\mathrm{ana}}, 1]$, we obtain an explicit uniform negative gap
$$\sup_{x \in [x_0, 1]} \Phi_{\mathrm{capped}}(x; b) \le -\delta_0 < 0 \qquad (\delta_0 \ge 1.6 \times 10^{-8}).$$

**Theorem 5.2 (Exact $\limsup$ Closure — Zero Circularity).**
*If $\sup_{x \in [x_0, 1]} \Phi_{\mathrm{capped}}(x; b) \le -\delta_0 < 0$ for a certified exact-integer-copy layout with period $D$ and finite cap $K_{\max}$, then $\gamma^* := \gamma_{\mathrm{prod}}(\operatorname{Sym}^n(V_+)) \le b$.*

*Proof.* Suppose for contradiction that $\gamma^* > b$. Set $\eta := \frac{\delta_0}{16(1 - x_0)\ln 3} > 0$. By definition of $\gamma^* = \limsup_{n \to \infty} \frac{\log_3 R(n)}{n}$, there exists a finite constant $C_\eta < \infty$ such that $R(n) \le C_\eta 3^{(\gamma^* + \eta) n}$ for **all** $n \ge 1$. Since $\gamma^* + \eta > b$ strictly, we have $q_S(\gamma^* + \eta) < q_S(b)$ and $q_N(\gamma^* + \eta) < q_N(b)$, so **pointwise for every mask $y$ and every slot draw**,
$$q_S(\gamma^* + \eta)^{f_S(y)} q_N(\gamma^* + \eta)^{f_N(y)} \le q_S(b)^{f_S(y)} q_N(b)^{f_N(y)}.$$
Now fix any integer $\ell \ge 1$, set $m = D \ell$ and $N_\ell = 8(1 - x_0) m - 8$. By Sections 2–4, taking the expectation of the union list size over our random slot allocation (and choosing one deterministic slot assignment achieving at most the expectation, via Markov's inequality) gives
$$\begin{aligned}
R(N_\ell) &\le (N_\ell + 1) \cdot 2 \cdot 16 \cdot C_N \cdot C_\eta^{K_0} \cdot \sum_{|y| \ge x_0 m} \mathbb{E}\bigl[3^{(\gamma^* + \eta)(N_\ell - f_S(y) - f_N(y)) + p_N f_N(y)}\bigr] \\
&\le 32(N_\ell + 1) C_N C_\eta^{K_0} \cdot 3^{(\gamma^* + \eta) N_\ell} \cdot \sum_{k = x_0 m}^{m} \binom{m}{k} \mathbb{E}\bigl[q_S(b)^{f_S} q_N(b)^{f_N} \mid |y| = k\bigr] \\
&\le 32(N_\ell + 1) C_N C_\eta^{K_0} \cdot \mathrm{poly}(m) \cdot e^{-\delta_0 m} \cdot 3^{(\gamma^* + \eta) N_\ell},
\end{aligned}$$
where $K_0 = 2 K_{\max} = 10{,}000$ and $C_N, C_\eta^{K_0}$ are **fixed finite constants independent of $\ell$**, and $\mathrm{poly}(m) \le 12 m (m+1)^5 \prod_{(k,c)}(c m + 1) = O(m^9)$. Since $N_\ell < 8(1 - x_0) m$, we have $\eta N_\ell < \frac{\delta_0}{2 \ln 3} m$, so
$$e^{-\delta_0 m} \cdot 3^{(\gamma^* + \eta) N_\ell} = 3^{\gamma^* N_\ell + \eta N_\ell - \frac{\delta_0}{\ln 3} m} \le 3^{\gamma^* N_\ell - \frac{\delta_0}{2 \ln 3} m} \le 3^{(\gamma^* - \eta) N_\ell}.$$
For all sufficiently large $\ell$, $32(N_\ell + 1) C_N C_\eta^{K_0} \mathrm{poly}(m) \le 3^{\frac{1}{2}\eta N_\ell}$, whence $R(N_\ell) \le 3^{(\gamma^* - \frac{1}{2}\eta) N_\ell}$. Finally, for any sufficiently large integer $N$, write $N = N_\ell + r$ with $0 \le r < \Delta N := 8(1 - x_0) D$ (fixed!). By submultiplicativity $R(N) \le R(N_\ell) R(r) \le (\max_{0 \le r < \Delta N} R(r)) \cdot 3^{(\gamma^* - \frac{1}{2}\eta)(N - r)}$, yielding $\limsup_{N \to \infty} \frac{\log_3 R(N)}{N} \le \gamma^* - \frac{1}{2}\eta < \gamma^*$, a contradiction. Therefore $\gamma^* \le b$. $\square$

*(Strict inequality $\gamma^* < b$ follows immediately because our certified $\delta_0 > 0$ also holds at $b - \varepsilon$ for sufficiently small $\varepsilon > 0$ by continuity of $\Psi$ in $b$.)*

---

## 6. Proof of Secondary Results

### 6.1 Theorem 3: Tang et al. Proposition 6 Is Pure-Product Strictly Over the 4-Atom Dictionary $D_n$
In Tang et al. (`arXiv:2612.26983v1`, Section 4.1, Proposition 6, & Appendix H.1), $|N_{\mathrm{std}}\rangle^{\otimes 2m}$ is decomposed recursively using the quadratic form $q(s, t) := s^2 + t^2 \pmod 3$ on $\mathbb{F}_3^2$, the three indicator states $F_j(s, t) := \mathbf{1}_{q(s, t) = j}$ ($j \in \{0, 1, 2\}$), and the invertible linear map $R(s, t) := (s + t,\; s - t) \in \mathrm{SL}_2(\mathbb{F}_3)$ ($\det R = -2 \equiv 1 \pmod 3$).

**Theorem 3 (Pure-Product Closure of Tang Prop. 6 over $D_n$).**
*Every stabilizer leaf generated by Tang et al.'s Proposition 6 recursion (for both even $n = 2m$ and odd $n = 2m + 1$) belongs strictly to the 4-atom single-qutrit product stabilizer dictionary $D_n = \{u_0, u_1, u_\omega, u_{\omega^2}\}^{\otimes n}$. In particular,*
$$\gamma_N^{\mathrm{prod}} \le \frac{1}{2}\log_3 y_0 = 0.389886728063618\ldots < 0.389886729,$$
*where $y_0 \in (2, 3)$ is the unique positive root of $y^3 = 3y + 6$.*

*Proof.* On a single pair $(s, t) \in \mathbb{F}_3^2$:
1. $F_2(s, t) = \mathbf{1}_{s^2 + t^2 \equiv 2 \pmod 3} = \mathbf{1}_{s \neq 0}\mathbf{1}_{t \neq 0} = 2 |N_{\mathrm{std}}\rangle^{\otimes 2}$ (since $x^2 \in \{0, 1\} \pmod 3$).
2. $F_0(s, t) = \mathbf{1}_{s^2 + t^2 \equiv 0 \pmod 3} = \delta_{s, 0}\delta_{t, 0} = u_0 \otimes u_0 \in D_2$.
3. $F_1(s, t) = \mathbf{1}_{s^2 + t^2 \equiv 1 \pmod 3} = F_2(s + t, s - t) = F_2(R(s, t))$ (because $(s+t)^2 + (s-t)^2 = 2(s^2 + t^2) \equiv 2 \pmod 3 \iff s^2 + t^2 \equiv 1 \pmod 3$).

For any linear code $C \le \mathbb{F}_3^m$ with dual $C^\perp \le \mathbb{F}_3^m$, Tang's Fourier-code identity expands $F_2^{\otimes m}$ as
$$|C^\perp|\, F_2^{\otimes m}(s, t) = \sum_{a \in C^\perp} \omega^{-2 \sum_{i=1}^m a_i} \bigotimes_{i=1}^m \Bigl(\sum_{s_i, t_i \in \mathbb{F}_3} \omega^{a_i(s_i^2 + t_i^2)} |s_i, t_i\rangle\Bigr) - |C^\perp| \sum_{c \in C \setminus \{0\}} \bigotimes_{i=1}^m F_{(2 - c_i) \bmod 3}(s_i, t_i).$$
- **Fourier leaves ($a \in C^\perp$):** For every $a_i \in \{0, 1, 2\}$, the single-qutrit factor $\sum_{x \in \mathbb{F}_3} \omega^{a_i x^2} |x\rangle = \sqrt{3}\, u_{\omega^{a_i}} \in \mathbb{C} \cdot D_1$ has **zero linear phase $b_i x$** and **zero cross-term $s_i t_i$**! Thus every Fourier leaf lies strictly in $D_{2m}$.
- **Recursive $F_0$ and $F_1$ branches ($c \in C \setminus \{0\}$):** Every $c_i = 2$ site terminates at $F_0 = u_0 \otimes u_0 \in D_2$; every $c_i = 0$ site remains $F_2$; every $c_i = 1$ site becomes $F_1(s_i, t_i) = F_2(R(s_i, t_i))$.
- **Arbitrary recursion depth $d \ge 0$:** By induction on $d$, $q(R^d(s, t)) \equiv 2^d(s^2 + t^2) \pmod 3$ (the $+2st$ and $-2st$ cross-terms cancel identically modulo 3 at every step!) and $R^d(s, t) = (0, 0) \iff (s, t) = (0, 0)$ (since $\det R \equiv 1 \pmod 3$). Consequently, applying $R^d$ to any leaf at depth $d$ gives:
  - $F_0(R^d(s, t)) = \delta_{(s, t), (0, 0)} = u_0 \otimes u_0 \in D_2$, and
  - $\omega^{a \cdot q(R^d(s, t))} = \omega^{(a \cdot 2^d \bmod 3) s^2} \otimes \omega^{(a \cdot 2^d \bmod 3) t^2} \in \mathbb{C} \cdot D_2$.
  Thus **every leaf at every recursion depth lies strictly in $D_{2m}$**!
- **Odd copy count $n = 2m + 1$:** Expanding the single leftover factor $|N_{\mathrm{std}}\rangle = \frac{1}{\sqrt{2}}(\sqrt{3}\, u_1 - u_0)$ uses only $u_0, u_1 \in D_1$ (multiplying list size by $2$, matching Tang's constant $12/\sqrt{y_0} < 8$). $\square$

---

### 6.2 Theorem 4: Ternary Pair-Code Seeding Obstruction (Convex Reduction, Balance Rigidity, Parseval Floor, and Zero-Float Exact Rational Farkas Duals)

Consider any ternary linear code $C = \ker(H) \le \mathbb{F}_3^d$ with dual $C^\perp = \operatorname{row}(H)$ used as a multi-coordinate seed inside Tang et al.'s pair-code recursion. By the Complete MacWilliams Identity on the coordinate weight $w(0) = y,\; w(1) = 1,\; w(2) = y$ whose $\mathbb{F}_3$-DFT is
$$f(0) = 2 y + 1, \qquad f(1) = -(y - 1)\omega, \qquad f(2) = -(y - 1)\omega^2,$$
a seed $H$ improves the recursion exponent below $y_0$ ($y_0^3 = 3y_0 + 6$) if and only if its pair-code partition function satisfies $Z_H^{\mathrm{pair}}(y_0) < y_0^{2d}$, where
$$Z_H^{\mathrm{pair}}(y) := |C^\perp| \sum_{x \in C} y^{d - n_1(x)} = \sum_{u \in C^\perp} \prod_{i=1}^{d} f(u_i) = \sum_{(p, q) \in I_d} c_{(p, q)}(y)\, Y_{(p, q)}.$$
Here $I_d := \{(p, q) \in \mathbb{Z}_{\ge 0}^2 : p \le q,\; p + q \le d\}$, $Y_{(p, q)} := |\{u \in C^\perp : (n_1(u), n_2(u)) = (p, q)\}|$ (noting $Y_{(p, q)} = Y_{(q, p)}$ by $u \leftrightarrow -u$), and
$$c_{(p, q)}(y) := \operatorname{mult}(p, q) \cdot (2y + 1)^{d - p - q} (-(y - 1))^{p + q} \tau(p - q), \qquad \operatorname{mult}(p, q) = \begin{cases} 1 & p = q, \\ 2 & p < q, \end{cases} \quad \tau(r) = \begin{cases} 1 & 3 \mid r, \\ -1/2 & 3 \nmid r. \end{cases}$$
(Tang et al.'s seed $H = [1\;\;1]$ at $d = 2$ has $Y_{(0,0)} = 1, Y_{(0,2)} = 1$, giving $Z_{[1,1]}^{\mathrm{pair}}(y) = (2y+1)^2 - (y-1)^2 = 3y^2 + 6y = y_0^4$ identically at $y = y_0$.)

**Theorem 4A (Convex Reduction Theorem).**
*Let $d \ge 1$ be the minimal length of a ternary linear code $C = \ker(H) \le \mathbb{F}_3^d$ satisfying $Z_H^{\mathrm{pair}}(y_0) < y_0^{2d}$ (if any exists). Then $C^\perp$ contains neither a weight-1 codeword nor a weight-2 `(1, 1)` codeword:*
$$Y_{(0, 1)} = 0 \qquad \text{and} \qquad Y_{(0, 2)} = 0.$$

*Proof.*
1. **Eliminating $Y_{(0, 1)} > 0$:** Without loss of generality $e_1 = (1, 0, \dots, 0) \in C^\perp$. Partitioning $C^\perp$ into cosets of $\langle e_1 \rangle$ and summing over $\lambda \in \mathbb{F}_3$ gives $\sum_{\lambda \in \mathbb{F}_3} f(u_1 + \lambda) = (2y_0 + 1) - (y_0 - 1)(\omega + \omega^2) = 3 y_0$, independent of $u_1$. Deleting coordinate $1$ yields a length-$(d-1)$ code $H'$ with $Z_H^{\mathrm{pair}}(y_0) / y_0^{2d} = (3/y_0) \cdot Z_{H'}^{\mathrm{pair}}(y_0) / y_0^{2(d-1)}$. Since $y_0 < 3$, $3/y_0 > 1$, so $Z_{H'}^{\mathrm{pair}}(y_0) < y_0^{2(d-1)}$, contradicting minimality of $d$.
2. **Eliminating $Y_{(0, 2)} > 0$:** Without loss of generality $v = (1, 1, 0, \dots, 0) \in C^\perp$. Summing over cosets of $\langle v \rangle$:
   - If $u_1 = u_2$: $\sum_{\lambda \in \mathbb{F}_3} f(u_1 + \lambda)^2 = (2y_0 + 1)^2 - (y_0 - 1)^2 = 3 y_0^2 + 6 y_0 = y_0^4$.
   - If $u_1 \neq u_2$: $\sum_{\lambda \in \mathbb{F}_3} f(u_1 + \lambda) f(u_2 + \lambda) = f(0)f(1) + f(1)f(2) + f(2)f(0) = (2y_0+1)(y_0-1) + (y_0-1)^2 = 3 y_0(y_0 - 1)$.
   Let $C_0^\perp := \{u \in C^\perp : u_1 = u_2\}/\langle v \rangle \le \mathbb{F}_3^{d-2}$ (code $H_0$) and $C_{\mathrm{proj}}^\perp := \pi_{3..d}(C^\perp) \le \mathbb{F}_3^{d-2}$ (code $H_{\mathrm{proj}}$).
   - If $C_0^\perp = C_{\mathrm{proj}}^\perp$, then $Z_H^{\mathrm{pair}}(y_0)/y_0^{2d} = Z_{H_0}^{\mathrm{pair}}(y_0)/y_0^{2(d-2)}$, contradicting minimality of $d$.
   - Otherwise $[C_{\mathrm{proj}}^\perp : C_0^\perp] = 3$, and rewriting the coset sum over $C_0^\perp$ and $C_{\mathrm{proj}}^\perp \setminus C_0^\perp$ using $y_0^4 - 3y_0(y_0-1) = 9 y_0$ yields the **exact convex combination**:
     $$\frac{Z_H^{\mathrm{pair}}(y_0)}{y_0^{2d}} = \frac{9}{y_0^3} \cdot \frac{Z_{H_0}^{\mathrm{pair}}(y_0)}{y_0^{2(d-2)}} + \frac{3(y_0 - 1)}{y_0^3} \cdot \frac{Z_{H_{\mathrm{proj}}}^{\mathrm{pair}}(y_0)}{y_0^{2(d-2)}},$$
     where both weights are strictly positive ($\frac{9}{y_0^3} \approx 0.6888$, $\frac{3(y_0-1)}{y_0^3} \approx 0.3112$) and sum identically to $\frac{3y_0 + 6}{y_0^3} = 1$. Hence at least one of $H_0, H_{\mathrm{proj}}$ satisfies $Z^{\mathrm{pair}}(y_0) < y_0^{2(d-2)}$, contradicting minimality of $d$. $\square$

**Theorem 4B (Exact Balance Rigidity and Parseval Variance Floor).**
*Let $G \in \mathbb{F}_3^{k \times d}$ be a generator matrix for $C = \ker(H) \le \mathbb{F}_3^d$ with columns $g_1, \dots, g_d \in \mathbb{F}_3^k$. For each projective line $[v] = \{v, -v\} \subset \mathbb{F}_3^k \setminus \{0\}$, let $a_v, b_v$ be the counts of columns equal to $+v$ and $-v$. Then*
$$\mathbb{E}_{c \in C}\bigl[(n_1(c) - n_2(c))^2\bigr] = \frac{2}{3} \sum_{[v] \in \mathbb{P}(\mathbb{F}_3^k)} (a_v - b_v)^2.$$
*In particular:*
1. *($C$ is identically balanced, $n_1(c) = n_2(c)$ for all $c \in C$) $\iff$ ($a_v = b_v$ for every $[v]$, i.e., nonzero columns partition into opposite pairs $(g, -g)$).*
2. *Whenever $Y_{(0, 1)} = Y_{(0, 2)} = 0$, there are no zero columns and $\min(a_v, b_v) = 0$ for every $[v]$, so*
   $$\mathbb{E}_{c \in C}\bigl[(n_1(c) - n_2(c))^2\bigr] = \frac{2}{3} \sum_{[v]} (a_v + b_v)^2 \ge \frac{2}{3} \sum_{[v]} (a_v + b_v) = \frac{2 d}{3}.$$

*Proof.* Write $\chi_{\mathrm{odd}}(s) := \frac{1}{i\sqrt{3}}(\omega^s - \omega^{-s}) \in \{0, +1, -1\}$ for $s \in \{0, 1, 2\}$, so $n_1(x^\top G) - n_2(x^\top G) = \sum_{j=1}^d \chi_{\mathrm{odd}}(x^\top g_j)$. Squaring and averaging over $x \in \mathbb{F}_3^k$ using character orthogonality $\mathbb{E}_x[\omega^{x^\top w}] = \mathbf{1}_{w = 0}$ gives
$$\mathbb{E}_x\bigl[(n_1 - n_2)^2\bigr] = -\frac{1}{3} \sum_{j, \ell=1}^d \mathbb{E}_x\bigl[\omega^{x^\top(g_j + g_\ell)} + \omega^{-x^\top(g_j + g_\ell)} - \omega^{x^\top(g_j - g_\ell)} - \omega^{-x^\top(g_j - g_\ell)}\bigr] = \frac{2}{3} \sum_{j, \ell=1}^d \bigl(\mathbf{1}_{g_j = g_\ell} - \mathbf{1}_{g_j = -g_\ell}\bigr).$$
Zero columns cancel ($\mathbf{1}_{0=0} - \mathbf{1}_{0=-0} = 0$), and grouping nonzero columns by $[v]$ gives $\frac{2}{3}\sum_{[v]}(a_v - b_v)^2$. Since $g_j = 0 \iff e_j \in C^\perp$ ($Y_{(0,1)} > 0$) and $g_j = -g_\ell$ ($j \neq \ell$) $\iff e_j + e_\ell \in C^\perp$ ($Y_{(0,2)} > 0$), $Y_{(0,1)} = Y_{(0,2)} = 0$ forces all columns nonzero and $\min(a_v, b_v) = 0$ for every $[v]$, yielding $\sum_{[v]} (a_v - b_v)^2 = \sum_{[v]} m_v^2 \ge \sum_{[v]} m_v = d$. $\square$

**Theorem 4C (Zero-Float Exact Rational Farkas Dual Obstruction for $d \in \{3, \dots, 22\} \cup \{24, 28\}$).**
*For every ternary linear code $C = \ker(H) \le \mathbb{F}_3^d$ with $Y_{(0,1)} = Y_{(0,2)} = 0$, the complete weight enumerator $Y \in \mathbb{R}_{\ge 0}^{|I_d|}$ satisfies $Y_{(0,0)} = 1$ and the MacWilliams nonnegativity inequalities $(M_{\mathrm{int}} Y)_i = |C^\perp| X_i \ge 0$ for all $i \in I_d$, where $M_{\mathrm{int}} \in \mathbb{Z}^{|I_d| \times |I_d|}$ is the exact-integer Complete Krawtchouk matrix computed in $\mathbb{Z}[\omega]$.*
*Consequently, for ANY nonnegative dual vector $\lambda \in \mathbb{Q}_{\ge 0}^{|I_d|}$ and exact rational bracket $y_{\mathrm{lo}} < y_0 < y_{\mathrm{hi}}$ (verified via $y_{\mathrm{lo}}^3 - 3y_{\mathrm{lo}} - 6 < 0 < y_{\mathrm{hi}}^3 - 3y_{\mathrm{hi}} - 6$) with exact rational lower bounds $c_j^- \le c_j(y_0)$:*
$$\Bigl(\forall j \in I_d \setminus \{(0,0),(0,1),(0,2)\}:\; c_j^- - \sum_i \lambda_i M_{\mathrm{int}}[i][j] \ge 0\Bigr) \implies Z_H^{\mathrm{pair}}(y_0) \ge c_0^- - \sum_i \lambda_i M_{\mathrm{int}}[i][0] =: D_{\mathrm{obj}}(\lambda).$$
*Proof.* Multiply each primal inequality $\sum_j M_{\mathrm{int}}[i][j] Y_j \ge 0$ by $\lambda_i \ge 0$ and subtract from $Z_H^{\mathrm{pair}}(y_0) \ge \sum_j c_j^- Y_j$:
$$Z_H^{\mathrm{pair}}(y_0) \ge \sum_{j \in I_d} c_j^- Y_j - \sum_{i \in I_d} \lambda_i \sum_{j \in I_d} M_{\mathrm{int}}[i][j] Y_j = \bigl(c_0^- - \sum_i \lambda_i M_{\mathrm{int}}[i][0]\bigr) \cdot 1 + \sum_{j \text{ free}} \underbrace{\bigl(c_j^- - \sum_i \lambda_i M_{\mathrm{int}}[i][j]\bigr)}_{\ge 0} \underbrace{Y_j}_{\ge 0} \ge D_{\mathrm{obj}}(\lambda). \quad \square$$

Using `certify_pair_code_duals.py` and the stdlib-only zero-float verifier `verify_pair_code_duals_standalone.py`, we have constructed and verified explicit sparse rational vectors $\lambda \in \mathbb{Q}_{\ge 0}^{|I_d|}$ in `pair_code_farkas_duals.json` certifying $D_{\mathrm{obj}}(\lambda) / y_{\mathrm{hi}}^{2d} > 1$ for **all 22 lengths $d \in \{3, 4, \dots, 22, 24, 28\}$** (minimum ratio `1.061687 > 1` at $d=3$, `1.143231` at $d=13$, `1.126811` at $d=22$, `1.115307` at $d=24$, `1.109360` at $d=28$; verified in `2.19 s` with zero floats and zero third-party packages). Combined with Theorem 4A (and trivial direct check for $d = 1, 2$), **no ternary linear pair-code seed of length $d \le 22$ (nor minimal seed at $d \in \{24, 28\}$) can beat Tang Prop. 6's `0.389886729`**.

*(Honest scope boundary: As noted in `REPORT.md`, the certified LP ratio slowly decreases from `1.1432` at $d = 13$ to `1.1094` at $d = 28$; whether the LP remains $> 1$ for all $d \to \infty$ remains open.)*

---

## 7. Executable Verification Cross-Reference

All mathematical steps in this proof specification are backed by executable scripts in `/Users/chrishunt/Claude-COTW/projects/on-device-research-lab/missions/p-vs-np/vplus_tetrahedral_phase1/`:
1. **`test_mask_end_to_end.py`:** End-to-end execution of Sections 1–4 — Clifford permutation check on $D_1$, Wronskian & ramification check, full $\mathbb{C}^{6561}$ ($3^8$) $N = 8$ Boolean-mask reconstruction (`rel_err <= 3.51e-14` vs exact Taylor, `7.85e-14` on regular ray $r(1/4)^{\otimes 8}$ from 2,368 pure-product $D_8$ states, `1.15e-12` on $|H_3\rangle^{\otimes 8}$ via 9-ray homogenized Lagrange from the common $D_8$ list), and $N = 16$ Boolean-mask + 17-ray Lagrange test (`7.58e-12` on $|H_3\rangle^{\otimes 16}$).
2. **`certify_vplus_compact.py` + `vplus_compact_certificate.json` + `verify_vplus_compact_standalone.py`:** End-to-end generation and independent 50-digit `mpmath.iv` verification of Theorems 1A (`< 0.3993`, 316 boxes), 1B (`< 0.4061`, 276 boxes), 2A (`< 0.3998`, 267 boxes), and 2B (`< 0.4062`, 245 boxes) with zero gap on $(0, 1]$ and $K_{\max} = 5{,}000$.
3. **`certify_pair_code_duals.py` + `pair_code_farkas_duals.json` + `verify_pair_code_duals_standalone.py`:** Zero-float exact `fractions.Fraction` Farkas dual certification of Theorem 4C across all 22 lengths $d \in \{3, \dots, 22\} \cup \{24, 28\}$ (verified in `2.19 s`, stdlib only).

