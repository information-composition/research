"""Independent exact-arithmetic adversarial stress verifier for Information
Composition Release 007, "Finite quantum catalysts give no exact advantage
in positive classical statistical comparison".

Independent cross-family cold-room verification suite (`python -I -B`).
Strictly exact integer / `Fraction` / exact quadratic-field arithmetic:
  - 0 float literals, 0 complex literals
  - 0 float()/complex()/evalf()/N() calls
  - 0 numerical library imports (stdlib `ast`, `fractions`, `itertools`,
    `pathlib`, `sys` only)

Stress-tests every hardest seam of the manuscript:
  [Seam 0] Self-AST zero-float & zero-numerical-import purity check.
  [Seam 1] §3.3 & §4.3: Synchronized proportional guard interpolation around
           tangency zeros across multiple scales + global slope-jump convexity,
           and exact multivariate Bernstein logistic quotient (14) global
           degree-independent boundedness.
  [Seam 2] §5 (Hardest Seam #1): Noncommuting free auxiliary harmonic word
           isolation (18), (21), (22) and non-orthogonal metric splitting
           (24)-(29) with k = 6 hypotheses (3 noncommuting relative
           denominators + apex + anchor + noncommuting spectator) on:
             * 3x3 irreducible noncommuting blocks over Q and Q(sqrt(2)),
             * 4x4 reducible/multiplicity noncommuting blocks (C^2 x C^2) with
               non-scalar 2x2 metric operators N_f and N_f^{1/2},
             * Exact TNI and exact TP diagnostic equivalence (29)
               (Delta_T^beta = 0 <=> delta_T = 0) without spectator
               classicalization.
  [Seam 3] §6 (Hardest Seam #2): Newton hull Newt(fg) = Newt(f) + Newt(g) (30)
           over Q[Z^2] and two-level measure group ring (Q[Z^3])[Z^2] under
           deliberate interior sign cancellations, plus simultaneous finite
           cyclic lattice absorption (33) across k = 5 hypotheses (all 5 mass
           polynomials and all 26 active subsets |L| >= 2).
  [Seam 4] §7 (Hardest Seam #3): Pooled algebra & Petz cocycle commutator (40)
           stationary-state invariance on selected non-global sectors U_*,
           unused external flag scalar-charge extension, exact multiplicative-
           character e^lambda convolution (42)-(43) under projection
           collisions, and full multi-pair Minkowski erosion (39)-(46) at both
           n = 4 (6 pairs) and n = 5 (10 pairs) in Z^2.
  [Seam 5] §8.2 (Theorem 2): Noncommuting, non-orthogonal singular quantum
           catalysts on k = 5 subspaces (three non-orthogonal 2D planes in C^3
           with pairwise 1D intersections and trivial triple intersection,
           nested 1D line, and full 3D space, tensored with noncommuting 2x2
           quantum memory), exact Anderson-Trapp Schur-complement shorting on
           all nerve faces, and exact preservation of both N(R) = N(tau) and
           the 5x5 support-inclusion preorder (plus strict necessity of both
           maximal faces and principal upsets).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import itertools
from pathlib import Path
import sys


# ============================================================================
# 0. Self-auditing AST purity check (zero floats, zero numerical libraries)
# ============================================================================

FORBIDDEN_MODULES = frozenset({
    "math",
    "cmath",
    "decimal",
    "random",
    "numpy",
    "scipy",
    "sympy",
    "mpmath",
    "torch",
    "jax",
})

FORBIDDEN_CALL_NAMES = frozenset({
    "float",
    "complex",
    "evalf",
    "N",
})


def verify_zero_float_ast(source_path: Path) -> dict[str, int]:
    source = source_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(source_path))
    float_literals = 0
    complex_literals = 0
    forbidden_calls = 0
    forbidden_imports = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_literals += 1
            elif isinstance(node.value, complex):
                complex_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module is not None:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    forbidden_imports += 1
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in FORBIDDEN_CALL_NAMES:
                forbidden_calls += 1
            elif isinstance(func, ast.Attribute) and func.attr in FORBIDDEN_CALL_NAMES:
                forbidden_calls += 1

    assert float_literals == 0, f"Found {float_literals} float literals!"
    assert complex_literals == 0, f"Found {complex_literals} complex literals!"
    assert forbidden_calls == 0, f"Found {forbidden_calls} forbidden calls!"
    assert forbidden_imports == 0, f"Found {forbidden_imports} forbidden imports!"
    return {
        "float_literals": float_literals,
        "complex_literals": complex_literals,
        "forbidden_calls": forbidden_calls,
        "forbidden_imports": forbidden_imports,
    }


# ============================================================================
# Exact algebraic field & linear algebra primitives (Q and Q(sqrt(2)))
# ============================================================================

class QSqrt2:
    """Exact element a + b*sqrt(2) in Q(sqrt(2)) with a, b in Q."""

    __slots__ = ("a", "b")

    def __init__(self, a: int | Fraction = 0, b: int | Fraction = 0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    @staticmethod
    def coerce(x: "int | Fraction | QSqrt2") -> "QSqrt2":
        if isinstance(x, QSqrt2):
            return x
        return QSqrt2(x, 0)

    def __add__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        o = QSqrt2.coerce(other)
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __radd__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        return self.__add__(other)

    def __sub__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        o = QSqrt2.coerce(other)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __rsub__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        o = QSqrt2.coerce(other)
        return QSqrt2(o.a - self.a, o.b - self.b)

    def __neg__(self) -> "QSqrt2":
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        o = QSqrt2.coerce(other)
        return QSqrt2(
            self.a * o.a + 2 * self.b * o.b,
            self.a * o.b + self.b * o.a,
        )

    def __rmul__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        return self.__mul__(other)

    def inv(self) -> "QSqrt2":
        norm = self.a * self.a - 2 * self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(2))")
        return QSqrt2(self.a / norm, -self.b / norm)

    def __truediv__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        return self * QSqrt2.coerce(other).inv()

    def __rtruediv__(self, other: "int | Fraction | QSqrt2") -> "QSqrt2":
        return QSqrt2.coerce(other) * self.inv()

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Fraction, QSqrt2)):
            o = QSqrt2.coerce(other)
            return self.a == o.a and self.b == o.b
        return False

    def is_positive(self) -> bool:
        """Exact sign test for a + b*sqrt(2) > 0 without any floating point."""
        if self.a == 0 and self.b == 0:
            return False
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > 2 * self.b * self.b
        # self.a < 0 and self.b > 0
        return 2 * self.b * self.b > self.a * self.a

    def __repr__(self) -> str:
        return f"({self.a} + {self.b}*sqrt2)"


Scalar = Fraction | QSqrt2
Matrix = list[list[Scalar]]


def to_q_matrix(rows: list[list[int | Fraction]]) -> list[list[Fraction]]:
    return [[Fraction(x) for x in r] for r in rows]


def mat_zeros(m: int, n: int, zero: Scalar = Fraction(0)) -> Matrix:
    return [[zero for _ in range(n)] for _ in range(m)]


def mat_eye(n: int, one: Scalar = Fraction(1), zero: Scalar = Fraction(0)) -> Matrix:
    out = mat_zeros(n, n, zero)
    for i in range(n):
        out[i][i] = one
    return out


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale(c: Scalar, a: Matrix) -> Matrix:
    return [[c * x for x in row] for row in a]


def mat_transpose(a: Matrix) -> Matrix:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    m = len(a)
    k = len(a[0])
    assert k == len(b)
    n = len(b[0])
    zero = a[0][0] - a[0][0]
    out = mat_zeros(m, n, zero)
    for i in range(m):
        for r in range(k):
            air = a[i][r]
            if air == zero:
                continue
            for j in range(n):
                out[i][j] = out[i][j] + air * b[r][j]
    return out


def mat_trace(a: Matrix) -> Scalar:
    zero = a[0][0] - a[0][0]
    acc = zero
    for i in range(len(a)):
        acc = acc + a[i][i]
    return acc


def mat_eq(a: Matrix, b: Matrix) -> bool:
    if len(a) != len(b) or len(a[0]) != len(b[0]):
        return False
    return all(a[i][j] == b[i][j] for i in range(len(a)) for j in range(len(a[0])))


def mat_commutator(a: Matrix, b: Matrix) -> Matrix:
    return mat_sub(mat_mul(a, b), mat_mul(b, a))


def mat_is_zero(a: Matrix) -> bool:
    zero = a[0][0] - a[0][0]
    return all(x == zero for row in a for x in row)


def mat_kron(a: Matrix, b: Matrix) -> Matrix:
    ma, na = len(a), len(a[0])
    mb, nb = len(b), len(b[0])
    zero = a[0][0] - a[0][0]
    out = mat_zeros(ma * mb, na * nb, zero)
    for i in range(ma):
        for j in range(na):
            for r in range(mb):
                for s in range(nb):
                    out[i * mb + r][j * nb + s] = a[i][j] * b[r][s]
    return out


def mat_inv(a: Matrix) -> Matrix:
    """Exact Gauss-Jordan matrix inverse over Q or Q(sqrt(2))."""
    n = len(a)
    assert n == len(a[0])
    zero = a[0][0] - a[0][0]
    one = zero + 1
    aug = [
        [a[i][j] for j in range(n)] + [one if i == j else zero for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != zero:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in mat_inv")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = one / aug[col][col]
        for c in range(col, 2 * n):
            aug[col][c] = aug[col][c] * inv_p
        for r in range(n):
            if r == col or aug[r][col] == zero:
                continue
            factor = aug[r][col]
            for c in range(col, 2 * n):
                aug[r][c] = aug[r][c] - factor * aug[col][c]
    return [row[n:] for row in aug]


def mat_det(a: Matrix) -> Scalar:
    """Exact determinant via Gaussian elimination over Q or Q(sqrt(2))."""
    n = len(a)
    zero = a[0][0] - a[0][0]
    one = zero + 1
    work = [[a[i][j] for j in range(n)] for i in range(n)]
    det = one
    for col in range(n):
        piv = None
        for r in range(col, n):
            if work[r][col] != zero:
                piv = r
                break
        if piv is None:
            return zero
        if piv != col:
            work[col], work[piv] = work[piv], work[col]
            det = -det
        p = work[col][col]
        det = det * p
        for r in range(col + 1, n):
            if work[r][col] == zero:
                continue
            factor = work[r][col] / p
            for c in range(col, n):
                work[r][c] = work[r][c] - factor * work[col][c]
    return det


def is_positive_scalar(x: Scalar) -> bool:
    if isinstance(x, QSqrt2):
        return x.is_positive()
    return x > 0


def is_symmetric_spd(a: Matrix) -> bool:
    """Exact Sylvester criterion check: symmetric and all leading minors > 0."""
    n = len(a)
    if not mat_eq(a, mat_transpose(a)):
        return False
    for k in range(1, n + 1):
        minor = [[a[i][j] for j in range(k)] for i in range(k)]
        if not is_positive_scalar(mat_det(minor)):
            return False
    return True


def is_symmetric_psd_via_pivots(a: Matrix) -> bool:
    """Exact L D L^T / principal-minor PSD check for rational symmetric matrix."""
    n = len(a)
    if not mat_eq(a, mat_transpose(a)):
        return False
    zero = a[0][0] - a[0][0]
    # All nonempty principal minors >= 0
    for r in range(1, n + 1):
        for idx in itertools.combinations(range(n), r):
            sub = [[a[i][j] for j in idx] for i in idx]
            d = mat_det(sub)
            if d != zero and not is_positive_scalar(d):
                return False
    return True


# ============================================================================
# Seam 1: §3.3 Synchronized Guard Interpolation & §4.3 Bernstein Quotient (14)
# ============================================================================

def test_section3_and_section4_seams() -> None:
    # --- Part 1A: §3.3 Synchronized proportional guard interpolation ---
    # Model convex nonincreasing component g(u) = ((2 - u)_+)^2 on band [0, 2],
    # and a test with TWO input scales (sigma_1 = 1, sigma_2 = 2) and ONE curved
    # output scale (sigma_3 = 3/2) of the SAME class, plus an outer hinge:
    #   F(t) = g(t/1) + 4*g(t/2) - (9/4)*g(t/(3/2)) - 4*(5/2 - t)_+
    # On [0, 2], F(t) == (t - 1)^2 >= 0 (an isolated 2nd-order TANGENCY ZERO at z = 1);
    # on [2, 5/2], F(t) == 2*t - 3 >= 1; on [5/2, 3], F(t) == 7 - 2*t >= 1;
    # on [3, 4], F(t) == (4 - t)^2 >= 0; on [4, inf), F(t) == 0.
    # Notice that an UNSYNCHRONIZED uniform grid with step 1/4 has knots at
    # u_1(1) = 1 and u_2(1) = 1/2 (zero source error) while u_3(1) = 2/3 lies
    # strictly between 1/2 and 3/4 (positive target secant excess), causing
    # F_unsync(1) < 0! By contrast, §3.3's synchronized proportional eps/delta
    # guards preserve F_sync(t) >= 0 EVERYWHERE!
    def g_true(u: Fraction) -> Fraction:
        if u >= 2:
            return Fraction(0)
        return (Fraction(2) - u) ** 2

    z = Fraction(1)
    sigma_1 = Fraction(1)
    sigma_2 = Fraction(2)
    sigma_3 = Fraction(3, 2)

    def eval_test_with_grid(knots: list[Fraction], t_val: Fraction) -> Fraction:
        def interp(u: Fraction) -> Fraction:
            if u >= 2:
                return Fraction(0)
            for idx in range(len(knots) - 1):
                u0, u1 = knots[idx], knots[idx + 1]
                if u0 <= u <= u1:
                    lam = (u - u0) / (u1 - u0)
                    return (1 - lam) * g_true(u0) + lam * g_true(u1)
            raise AssertionError(f"u={u} out of range")

        hinge_out = Fraction(4) * max(Fraction(0), Fraction(5, 2) - t_val)
        return (
            interp(t_val / sigma_1)
            + Fraction(4) * interp(t_val / sigma_2)
            - Fraction(9, 4) * interp(t_val / sigma_3)
            - hinge_out
        )

    # Confirm an unsynchronized uniform grid (step 1/4, missing c3 = 2/3) FAILS at t = 1:
    unsync_grid = [Fraction(k, 4) for k in range(9)]
    assert eval_test_with_grid(unsync_grid, z) < Fraction(0), "Unsynchronized grid should fail at tangency!"

    # Class centers required by §3.3 at zero z = 1:
    c1 = z / sigma_1  # 1
    c2 = z / sigma_2  # 1/2
    c3 = z / sigma_3  # 2/3
    centers = [c2, c3, c1]  # 1/2 < 2/3 < 1
    delta = Fraction(1, 10)  # [9/20, 11/20], [3/5, 7/9? 11/15], [9/10, 11/10] disjoint!
    eps = Fraction(1, 30)    # 0 < eps < delta: secant error on eps-halves << m_far

    # Verify distinct-center delta-guards in the class are pairwise disjoint:
    for idx in range(len(centers) - 1):
        assert centers[idx] * (1 + delta) < centers[idx + 1] * (1 - delta)

    # Verify that for t in near-guard [z*(1-delta), z*(1-eps)] U [z*(1+eps), z*(1+delta)],
    # NONE of u_r = t/sigma_r falls into ANY open eps-guard of the class!
    near_samples = [
        Fraction(9, 10),
        Fraction(14, 15),
        Fraction(29, 30),
        Fraction(31, 30),
        Fraction(16, 15),
        Fraction(11, 10),
    ]
    open_eps_guards = [(c * (1 - eps), c * (1 + eps)) for c in centers]
    for t_val in near_samples:
        for sigma in (sigma_1, sigma_2, sigma_3):
            u_val = t_val / sigma
            for lo, hi in open_eps_guards:
                assert not (lo < u_val < hi), "Foreign eps-guard intrusion!"

    # Build §3.3 synchronized class grid on [0, 2]:
    mandatory_nodes = {Fraction(0), Fraction(2)}
    for c in centers:
        mandatory_nodes.update({c * (1 - eps), c, c * (1 + eps)})
    fine_step = Fraction(1, 120)
    grid_set = set(mandatory_nodes)
    for m_idx in range(0, 241):
        cand = m_idx * fine_step
        if any(lo < cand < hi for lo, hi in open_eps_guards):
            continue
        grid_set.add(cand)
    grid = sorted(grid_set)

    # Verify convexity (nondecreasing slopes) across all knots and outer tail:
    slopes = [
        (g_true(grid[idx + 1]) - g_true(grid[idx])) / (grid[idx + 1] - grid[idx])
        for idx in range(len(grid) - 1)
    ]
    for idx in range(len(slopes) - 1):
        assert slopes[idx] <= slopes[idx + 1], "Convexity violated!"
    assert slopes[-1] <= Fraction(0), "Outer tail slope jump violated!"

    # Verify F_sync(t) >= 0 across [0, 9/2], with exact 0 at tangency z = 1,
    # and exact linear secant interpolation on [z*(1-eps), z] and [z, z*(1+eps)]!
    for num in range(0, 541):
        t_val = Fraction(num, 120)
        f_val = eval_test_with_grid(grid, t_val)
        assert f_val >= Fraction(0), f"Interpolated test negative at t={t_val}: {f_val}"
    assert eval_test_with_grid(grid, z) == Fraction(0)
    t_mid_left = z * (Fraction(1) - eps / 2)
    assert eval_test_with_grid(grid, t_mid_left) == Fraction(1, 2) * eval_test_with_grid(grid, z * (1 - eps))

    # --- Part 1B: §4.3 Multivariate Bernstein logistic quotient (14) ---
    # Test k = 4 hypotheses, independent coordinates alpha_1, alpha_2, alpha_3,
    # alpha_4 = 1 - alpha_1 - alpha_2 - alpha_3.
    # Evaluate at exact rational values E_j = exp(alpha_j) > 0, with INTEGER
    # exponents alpha_1, alpha_2, alpha_3 in Z so E_j = 2^{alpha_j} in Q_{>0}
    # and prod_i (w_m * E_i^{m_i})^{alpha_i} = w_m * prod_{j=1}^3 E_j^{m_j}
    # can be computed directly with exact rational powers!
    n_deg = 3
    binom = [Fraction(1), Fraction(3), Fraction(3), Fraction(1)]

    def f_cube(m1: int, m2: int, m3: int) -> Fraction:
        # Strictly positive rational function on {0,..,n}^3 bounded in [1/2, 7/2]
        return Fraction(1, 2) + Fraction(m1 + 2 * m2 + 3 * m3, 2 * n_deg)

    f_samples = [
        f_cube(m1, m2, m3)
        for m1 in range(n_deg + 1)
        for m2 in range(n_deg + 1)
        for m3 in range(n_deg + 1)
    ]
    f_min = min(f_samples)
    f_max = max(f_samples)

    # Test both central-like and extreme exterior integer exponents (t = 40!)
    exponent_vectors = [
        (1, 0, 0, 0),    # vertex e_1
        (0, 1, 0, 0),    # vertex e_2
        (0, 0, 1, 0),    # vertex e_3
        (0, 0, 0, 1),    # vertex e_4
        (3, -1, -1, 0),  # exterior t = 2
        (41, -15, -13, -12),  # extreme exterior t = 40!
        (-10, 25, -8, -6),    # extreme exterior apex 2, t = 24!
    ]

    for alphas in exponent_vectors:
        assert sum(alphas) == 1
        # Use base 2 so exp(alpha_j * ln 2) = 2^{alpha_j} is exact rational!
        e_vals = [Fraction(2) ** a for a in alphas[:3]]
        z_vals = [ev / (1 + ev) for ev in e_vals]

        # Direct Bernstein polynomial B_n(F)(z(alpha)):
        bernstein_val = Fraction(0)
        # Classical moment table sums Z_{T_c}(alpha) and Z_S(alpha):
        z_tc = Fraction(0)
        z_s = Fraction(0)

        for m1 in range(n_deg + 1):
            for m2 in range(n_deg + 1):
                for m3 in range(n_deg + 1):
                    w_m = binom[m1] * binom[m2] * binom[m3]
                    fv = f_cube(m1, m2, m3)
                    bernstein_val += (
                        fv
                        * w_m
                        * (z_vals[0] ** m1) * ((1 - z_vals[0]) ** (n_deg - m1))
                        * (z_vals[1] ** m2) * ((1 - z_vals[1]) ** (n_deg - m2))
                        * (z_vals[2] ** m3) * ((1 - z_vals[2]) ** (n_deg - m3))
                    )
                    # Table S column m has row entries:
                    # S_j(m) = w_m * 2^{m_j} for j=1..3, and S_4(m) = w_m * 2^0 = w_m.
                    s_col = [
                        w_m * (Fraction(2) ** m1),
                        w_m * (Fraction(2) ** m2),
                        w_m * (Fraction(2) ** m3),
                        w_m,
                    ]
                    t_col = [fv * x for x in s_col]

                    mon_s = Fraction(1)
                    mon_t = Fraction(1)
                    for row_idx in range(4):
                        mon_s *= s_col[row_idx] ** alphas[row_idx]
                        mon_t *= t_col[row_idx] ** alphas[row_idx]
                    z_s += mon_s
                    z_tc += mon_t

        assert z_s == (1 + e_vals[0]) ** n_deg * (1 + e_vals[1]) ** n_deg * (1 + e_vals[2]) ** n_deg
        quotient = z_tc / z_s
        assert bernstein_val == quotient, "Bernstein quotient (14) mismatch!"
        assert f_min <= quotient <= f_max, "Global degree-independent ratio bound violated!"


# ============================================================================
# Seam 2: §5 Noncommuting Free Auxiliary Harmonic & Metric Splitting (k = 6)
# ============================================================================

def build_truncated_free_word_operators(
    letters: tuple[int, ...],
    max_len: int,
    eps: Fraction = Fraction(1, 4),
) -> tuple[list[tuple[int, ...]], dict[tuple[int, ...], int], dict[int, list[list[Fraction]]]]:
    """Construct exact truncated free word basis e_w (|w| <= d) and R_j = I + eps*(C_j + C_j^*)."""
    words: list[tuple[int, ...]] = []
    for length in range(max_len + 1):
        for w in itertools.product(letters, repeat=length):
            words.append(w)
    idx_of = {w: idx for idx, w in enumerate(words)}
    dim_aux = len(words)

    r_ops: dict[int, list[list[Fraction]]] = {}
    for letter in letters:
        c_mat = to_q_matrix([[0] * dim_aux for _ in range(dim_aux)])
        for w, col in idx_of.items():
            if len(w) < max_len:
                nw = (letter,) + w
                row = idx_of[nw]
                c_mat[row][col] = Fraction(1)
        ct_mat = mat_transpose(c_mat)
        r_mat = mat_add(
            mat_eye(dim_aux),
            mat_scale(eps, mat_add(c_mat, ct_mat)),
        )
        r_ops[letter] = r_mat
    return words, idx_of, r_ops


def test_section5_noncommuting_harmonic_and_metric_splitting() -> None:
    # --- Part 2A: Parallel-sum variational uniqueness (18) for m = 4 (k >= 5) ---
    y_mats = [
        to_q_matrix([[4, 1, 0], [1, 3, 1], [0, 1, 5]]),
        to_q_matrix([[5, -1, 1], [-1, 4, 0], [1, 0, 3]]),
        to_q_matrix([[3, 0, -1], [0, 6, 2], [-1, 2, 4]]),
        to_q_matrix([[6, 2, 1], [2, 5, -1], [1, -1, 4]]),
    ]
    for ym in y_mats:
        assert is_symmetric_spd(ym)
    y_invs = [mat_inv(ym) for ym in y_mats]
    sum_inv = y_invs[0]
    for yi in y_invs[1:]:
        sum_inv = mat_add(sum_inv, yi)
    par_sum = mat_inv(sum_inv)

    v_vec = to_q_matrix([[2], [-3], [5]])
    lhs_quad = mat_mul(mat_transpose(v_vec), mat_mul(par_sum, v_vec))[0][0]
    pv = mat_mul(par_sum, v_vec)
    v_opt = [mat_mul(yi, pv) for yi in y_invs]

    # Check sum_j v_opt[j] == v_vec and exact attainment of minimum:
    v_sum = v_opt[0]
    rhs_quad = Fraction(0)
    for j_idx, vj in enumerate(y_opt := v_opt):
        if j_idx > 0:
            v_sum = mat_add(v_sum, vj)
        rhs_quad += mat_mul(mat_transpose(vj), mat_mul(y_mats[j_idx], vj))[0][0]
    assert mat_eq(v_sum, v_vec)
    assert lhs_quad == rhs_quad

    # Perturb v_opt with nonzero delta summing to zero -> strictly larger!
    d0 = to_q_matrix([[Fraction(1, 7)], [Fraction(-2, 7)], [Fraction(3, 7)]])
    deltas = [d0, mat_scale(Fraction(-1, 2), d0), mat_scale(Fraction(-1, 2), d0), mat_zeros(3, 1)]
    pert_quad = Fraction(0)
    for j_idx in range(4):
        vp = mat_add(y_opt[j_idx], deltas[j_idx])
        pert_quad += mat_mul(mat_transpose(vp), mat_mul(y_mats[j_idx], vp))[0][0]
    assert pert_quad > lhs_quad

    # --- Part 2B: Truncated free word resolvent & ordered word isolation (21)-(22) ---
    # Test on 3x3 non-commuting relative operators with 3 relative denominators
    # j in {2, 3, 4} (so |J| = 4, k = 5+ hypotheses!) up to word length d = 3.
    denom_letters = (2, 3, 4)
    d_trunc = 3
    eps = Fraction(1, 4)
    words, idx_of, r_ops = build_truncated_free_word_operators(denom_letters, d_trunc, eps)

    # Noncommuting 3x3 relative operators T_{j,in}, with K invertible/rectangular
    # intertwiner satisfying K^* T_{j,out} = gamma_j T_{j,in} K^*.
    t_in = {
        2: to_q_matrix([[2, 1, 0], [0, 3, 1], [1, 0, 2]]),
        3: to_q_matrix([[3, 0, 1], [1, 2, -1], [0, 1, 4]]),
        4: to_q_matrix([[1, -1, 2], [2, 4, 0], [0, 1, 3]]),
    }
    # Confirm pairwise non-commutativity of T_{2,in}, T_{3,in}, T_{4,in}:
    assert not mat_is_zero(mat_commutator(t_in[2], t_in[3]))
    assert not mat_is_zero(mat_commutator(t_in[3], t_in[4]))
    assert not mat_is_zero(mat_commutator(t_in[2], t_in[4]))

    gammas = {2: Fraction(3, 2), 3: Fraction(5, 4), 4: Fraction(7, 3)}
    k_star = to_q_matrix([[2, -1, 1], [1, 3, 0], [0, 2, 5]])  # invertible 3x3
    k_star_inv = mat_inv(k_star)
    t_out = {
        j: mat_mul(k_star_inv, mat_scale(gammas[j], mat_mul(t_in[j], k_star)))
        for j in denom_letters
    }

    # Verify truncated Neumann series coefficient of (-1)^|w| * r^counts(w) in (21)
    # projected onto <e_w, .> isolates EVERY SINGLE ORDERED WORD w (all 1+3+9+27=40 words!)
    # without symmetrization collisions (e.g. w=(2,3,4) vs (4,3,2) vs (3,2,4))!
    v_test = to_q_matrix([[1], [-2], [3]])
    kv_test = mat_mul(k_star, v_test)
    vac_vec = to_q_matrix([[1 if idx == 0 else 0] for idx in range(len(words))])

    # Group all words of length n' <= 3 by their multiset letter counts (alpha_2, alpha_3, alpha_4):
    by_counts: dict[tuple[int, int, int], list[tuple[int, ...]]] = {}
    for w in words:
        cnt = (w.count(2), w.count(3), w.count(4))
        by_counts.setdefault(cnt, []).append(w)

    def word_prod(t_dict: dict[int, list[list[Fraction]]], w: tuple[int, ...]) -> list[list[Fraction]]:
        acc = mat_eye(3)
        for let in w:
            acc = mat_mul(acc, t_dict[let])
        return acc

    def aux_word_vec(w: tuple[int, ...]) -> list[list[Fraction]]:
        vec = vac_vec
        for let in reversed(w):
            vec = mat_mul(r_ops[let], vec)
        return vec

    checked_ordered_words = 0
    for cnt, same_multiset_words in by_counts.items():
        n_len = sum(cnt)
        # Sum over ALL permutations w' with the same monomial r_2^{c2} r_3^{c3} r_4^{c4}:
        lhs_monomial_blocks = [mat_zeros(3, 1) for _ in range(len(words))]
        rhs_monomial_blocks = [mat_zeros(3, 1) for _ in range(len(words))]
        gamma_mon = (gammas[2] ** cnt[0]) * (gammas[3] ** cnt[1]) * (gammas[4] ** cnt[2])

        for w_perm in same_multiset_words:
            r_vec = aux_word_vec(w_perm)
            lhs_vec = mat_mul(k_star, mat_mul(word_prod(t_out, w_perm), v_test))
            rhs_vec = mat_scale(gamma_mon, mat_mul(word_prod(t_in, w_perm), kv_test))
            for aux_idx in range(len(words)):
                wt = r_vec[aux_idx][0]
                if wt != 0:
                    lhs_monomial_blocks[aux_idx] = mat_add(
                        lhs_monomial_blocks[aux_idx], mat_scale(wt, lhs_vec)
                    )
                    rhs_monomial_blocks[aux_idx] = mat_add(
                        rhs_monomial_blocks[aux_idx], mat_scale(wt, rhs_vec)
                    )

        # Now project onto each ordered word w in same_multiset_words:
        scale_inv = (Fraction(1) / eps) ** n_len
        for w_target in same_multiset_words:
            target_idx = idx_of[w_target]
            extracted_lhs = mat_scale(scale_inv, lhs_monomial_blocks[target_idx])
            extracted_rhs = mat_scale(scale_inv, rhs_monomial_blocks[target_idx])
            direct_lhs = mat_mul(k_star, mat_mul(word_prod(t_out, w_target), v_test))
            direct_rhs = mat_scale(gamma_mon, mat_mul(word_prod(t_in, w_target), kv_test))
            assert mat_eq(extracted_lhs, direct_lhs), f"Fock isolation failed on {w_target}"
            assert mat_eq(extracted_rhs, direct_rhs), f"Fock RHS isolation failed on {w_target}"
            assert mat_eq(extracted_lhs, extracted_rhs), f"Eq (22) failed on {w_target}"
            checked_ordered_words += 1

            # Verify noncommutativity genuinely distinguishes different word orders:
            if len(same_multiset_words) > 1:
                w_other = same_multiset_words[0] if w_target != same_multiset_words[0] else same_multiset_words[1]
                other_lhs = mat_mul(k_star, mat_mul(word_prod(t_out, w_other), v_test))
                assert not mat_eq(direct_lhs, other_lhs), "Words unexpectedly commuted!"

    assert checked_ordered_words == 40  # 1 + 3 + 9 + 27

    # Also verify exact full resolvent equality (21) by exact 36x36 linear solve at d = 2
    # for concrete rational r = (1/11, 2/13, 3/17):
    _, _, r_ops_d2 = build_truncated_free_word_operators(denom_letters, 2, eps)
    dim_d2 = 1 + 3 + 9  # 13
    r_point = {2: Fraction(1, 11), 3: Fraction(2, 13), 4: Fraction(3, 17)}
    op_out = mat_eye(3 * dim_d2)
    op_in = mat_eye(3 * dim_d2)
    for j in denom_letters:
        op_out = mat_add(op_out, mat_scale(r_point[j], mat_kron(t_out[j], r_ops_d2[j])))
        op_in = mat_add(op_in, mat_scale(r_point[j] * gammas[j], mat_kron(t_in[j], r_ops_d2[j])))
    vac_d2 = to_q_matrix([[1 if idx == 0 else 0] for idx in range(dim_d2)])
    lhs_res = mat_mul(
        mat_kron(k_star, mat_eye(dim_d2)),
        mat_mul(mat_inv(op_out), mat_kron(v_test, vac_d2)),
    )
    rhs_res = mat_mul(mat_inv(op_in), mat_kron(kv_test, vac_d2))
    assert mat_eq(lhs_res, rhs_res), "Exact resolvent identity (21) failed!"

    # Also check compressed relative operator identity on proper invariant subspace W:
    # (P_W H_j P_W) (T_j|_W) == P_W H_b P_W even when P_W does NOT commute with H_j or H_b!
    h_b_sub = to_q_matrix([[5, 2, 1], [2, 4, 1], [1, 1, 3]])
    # Build T_sub preserving W = span(e_1, e_2) (upper block-triangular 2+1),
    # while H_b_sub does NOT preserve W, so H_j_sub = H_b_sub * T_sub^{-1} is SPD?
    # Wait: to guarantee H_j_sub > 0 AND T_sub(W) <= W without [P_W, H_b_sub]=0:
    # Pick S_sub_inv on H_b_sub^{-1/2}(W)? Simpler: pick ANY SPD H_j_sub > 0 on C^3,
    # set H_b_sub := H_j_sub * T_sub where T_sub preserves W? Wait: H_b_sub must be
    # symmetric SPD too! Take W = span(e_1, e_2). We want H_j * T = H_b with BOTH H_j, H_b
    # symmetric SPD, [P_W, H_j] != 0, [P_W, H_b] != 0, AND T(W) <= W!
    # Look: T(W) <= W <=> T_{3,1} = T_{3,2} = 0 <=> (H_j^{-1} H_b)_{3,1} = (H_j^{-1} H_b)_{3,2} = 0
    # <=> row 3 of H_j^{-1} is orthogonal to columns 1 and 2 of H_b
    # <=> columns 1 and 2 of H_b are multiples of columns 1 and 2 of H_j!
    # Check! Take H_j = [[4, 1, 1], [1, 3, 1], [1, 1, 5]] > 0 (not commuting with P_W!),
    # and set H_b = H_j * [[2, 1, 1], [1, 3, 1], [0, 0, 2]]? Wait: check symmetry of H_j * T:
    # Let H_j_W = [[4, 1], [1, 3]] > 0, M_W = [[3, 1], [1, 2]] > 0, so T_W = H_j_W^{-1} M_W!
    # Extend first two columns of H_b by [c1, c2] = [1, 1] * T_W so H_b = [[M_W, b_col], [b_col^T, d]]!
    h_j_3 = to_q_matrix([[4, 1, 1], [1, 3, 1], [1, 1, 5]])
    t_w_2 = mat_mul(mat_inv(to_q_matrix([[4, 1], [1, 3]])), to_q_matrix([[5, 2], [2, 4]]))
    row3_w = mat_mul(to_q_matrix([[1, 1]]), t_w_2)[0]
    h_b_3 = to_q_matrix([
        [5, 2, row3_w[0]],
        [2, 4, row3_w[1]],
        [row3_w[0], row3_w[1], 6],
    ])
    assert is_symmetric_spd(h_j_3) and is_symmetric_spd(h_b_3)
    t_3 = mat_mul(mat_inv(h_j_3), h_b_3)
    assert t_3[2][0] == 0 and t_3[2][1] == 0  # W = span(e_1, e_2) is T_3-invariant!
    p_w = to_q_matrix([[1, 0], [0, 1], [0, 0]])  # isometric inclusion W -> C^3
    pw_proj = mat_mul(p_w, mat_transpose(p_w))
    assert not mat_is_zero(mat_commutator(pw_proj, h_j_3))
    assert not mat_is_zero(mat_commutator(pw_proj, h_b_3))
    hj_comp = mat_mul(mat_transpose(p_w), mat_mul(h_j_3, p_w))
    hb_comp = mat_mul(mat_transpose(p_w), mat_mul(h_b_3, p_w))
    t_restricted = mat_mul(mat_transpose(p_w), mat_mul(t_3, p_w))
    assert mat_eq(mat_mul(hj_comp, t_restricted), hb_comp), "Line 399 compression identity failed!"

    # --- Part 2C: §5.4 Metric splitting (24)-(27) on 3x3 irreducible block over Q(sqrt(2)) ---
    # k = 6 hypotheses: apex a = 0, anchor b = 1, THREE noncommuting denominators j in {2,3,4},
    # plus noncommuting spectator i = 5, over exact quadratic field Q(sqrt(2))!
    s2 = QSqrt2(0, 1)  # sqrt(2)
    # Build L_b in M_3(Q(sqrt(2))) symmetric SPD with exact diagonal squares in L_b^2:
    # Take L_b over Q first with row norms 7, 11, 23, then scale by (1 + sqrt(2)/4) > 0!
    q_factor = QSqrt2(1, Fraction(1, 4))
    l_b_3 = mat_scale(
        q_factor,
        [
            [QSqrt2(6), QSqrt2(2), QSqrt2(3)],
            [QSqrt2(2), QSqrt2(9), QSqrt2(6)],
            [QSqrt2(3), QSqrt2(6), QSqrt2(22)],
        ],
    )
    assert is_symmetric_spd(l_b_3)
    hb_in_3 = mat_mul(l_b_3, l_b_3)
    lb_in_inv_3 = mat_inv(l_b_3)
    nf_sqrt_in_3 = [q_factor * QSqrt2(7), q_factor * QSqrt2(11), q_factor * QSqrt2(23)]
    for ell in range(3):
        assert nf_sqrt_in_3[ell] * nf_sqrt_in_3[ell] == hb_in_3[ell][ell]

    # Output 3x3 anchor uses distinct scale factor over Q(sqrt(2)):
    q_factor_out = QSqrt2(Fraction(3, 2), Fraction(-1, 5))
    assert q_factor_out.is_positive()
    l_b_out_3 = mat_scale(
        q_factor_out,
        [
            [QSqrt2(6), QSqrt2(-2), QSqrt2(3)],
            [QSqrt2(-2), QSqrt2(9), QSqrt2(-6)],
            [QSqrt2(3), QSqrt2(-6), QSqrt2(22)],
        ],
    )
    assert is_symmetric_spd(l_b_out_3)
    hb_out_3 = mat_mul(l_b_out_3, l_b_out_3)
    lb_out_inv_3 = mat_inv(l_b_out_3)
    nf_sqrt_out_3 = [q_factor_out * QSqrt2(7), q_factor_out * QSqrt2(11), q_factor_out * QSqrt2(23)]

    # Fixed normalized 3x3 reference tuple (A_hat_2, A_hat_3, A_hat_4) over Q(sqrt(2)),
    # pairwise noncommuting, each SPD with trace/3 == 1:
    ahat_3 = {
        2: [
            [QSqrt2(Fraction(5, 4)), QSqrt2(Fraction(1, 5), Fraction(1, 10)), QSqrt2(0)],
            [QSqrt2(Fraction(1, 5), Fraction(1, 10)), QSqrt2(1), QSqrt2(Fraction(1, 6))],
            [QSqrt2(0), QSqrt2(Fraction(1, 6)), QSqrt2(Fraction(3, 4))],
        ],
        3: [
            [QSqrt2(Fraction(4, 5)), QSqrt2(0), QSqrt2(Fraction(1, 4))],
            [QSqrt2(0), QSqrt2(Fraction(7, 5)), QSqrt2(0, Fraction(1, 8))],
            [QSqrt2(Fraction(1, 4)), QSqrt2(0, Fraction(1, 8)), QSqrt2(Fraction(4, 5))],
        ],
        4: [
            [QSqrt2(1), QSqrt2(Fraction(-1, 6)), QSqrt2(0, Fraction(1, 10))],
            [QSqrt2(Fraction(-1, 6)), QSqrt2(Fraction(9, 8)), QSqrt2(Fraction(1, 7))],
            [QSqrt2(0, Fraction(1, 10)), QSqrt2(Fraction(1, 7)), QSqrt2(Fraction(7, 8))],
        ],
    }
    for j in denom_letters:
        assert is_symmetric_spd(ahat_3[j])
        assert mat_trace(ahat_3[j]) == QSqrt2(3)
    assert not mat_is_zero(mat_commutator(ahat_3[2], ahat_3[3]))
    assert not mat_is_zero(mat_commutator(ahat_3[3], ahat_3[4]))
    assert not mat_is_zero(mat_commutator(ahat_3[2], ahat_3[4]))
    ahat_inv_3 = {j: mat_inv(ahat_3[j]) for j in denom_letters}

    p_col = {0: QSqrt2(2), 1: QSqrt2(1), 2: QSqrt2(3), 3: QSqrt2(2), 4: QSqrt2(5), 5: QSqrt2(4)}
    q_col = {0: QSqrt2(1), 1: QSqrt2(2), 2: QSqrt2(3), 3: QSqrt2(5), 4: QSqrt2(4), 5: QSqrt2(3)}
    gamma_3 = {j: (q_col[j] / q_col[1]) / (p_col[j] / p_col[1]) for j in denom_letters}

    mu_in_3 = {2: QSqrt2(2), 3: QSqrt2(Fraction(3, 2)), 4: QSqrt2(1, Fraction(1, 3))}
    mu_out_3 = {j: gamma_3[j] * mu_in_3[j] for j in denom_letters}

    # Reconstruct H_j = H_b^{1/2} S_j^{-1} H_b^{1/2} where S_j = mu_j * A_hat_j:
    h_in_3: dict[int, Matrix] = {1: hb_in_3}
    h_out_3: dict[int, Matrix] = {1: hb_out_3}
    for j in denom_letters:
        h_in_3[j] = mat_mul(l_b_3, mat_mul(mat_scale(QSqrt2(1) / mu_in_3[j], ahat_inv_3[j]), l_b_3))
        h_out_3[j] = mat_mul(l_b_out_3, mat_mul(mat_scale(QSqrt2(1) / mu_out_3[j], ahat_inv_3[j]), l_b_out_3))
        assert is_symmetric_spd(h_in_3[j]) and is_symmetric_spd(h_out_3[j])

    # Add noncommuting apex (0) and spectator (5) SPD states on input, and exact CP TNI branch:
    h_in_3[0] = [
        [QSqrt2(4), QSqrt2(1), QSqrt2(0, Fraction(1, 2))],
        [QSqrt2(1), QSqrt2(3), QSqrt2(-1)],
        [QSqrt2(0, Fraction(1, 2)), QSqrt2(-1), QSqrt2(5)],
    ]
    h_in_3[5] = [
        [QSqrt2(3), QSqrt2(0, Fraction(1, 3)), QSqrt2(1)],
        [QSqrt2(0, Fraction(1, 3)), QSqrt2(5), QSqrt2(1)],
        [QSqrt2(1), QSqrt2(1), QSqrt2(2)],
    ]
    assert is_symmetric_spd(h_in_3[0]) and is_symmetric_spd(h_in_3[5])

    # Choose scalar multiplicity factor D_scalar in Q(sqrt(2)) small enough for strict TNI:
    d_scalar = QSqrt2(Fraction(1, 5), Fraction(1, 20))
    # K = H_{b,out}^{1/2} (D^* I_3) H_{b,in}^{-1/2}:
    k_op_3 = mat_scale(d_scalar, mat_mul(l_b_out_3, lb_in_inv_3))
    kt_op_3 = mat_transpose(k_op_3)
    # Verify strict TNI: I_3 - K^T K is SPD!
    defect_3 = mat_sub(mat_eye(3, QSqrt2(1), QSqrt2(0)), mat_mul(kt_op_3, k_op_3))
    assert is_symmetric_spd(defect_3), "3x3 branch not strictly TNI!"

    # Check exact consistency of output states under single-input scaling:
    # For anchor & denominators, p_1 * d_scalar^2 = q_1 => adjust q_col ratio or weight w_in:
    # Note p_1 * K H_{1,in} K^T = p_1 * d_scalar^2 * H_{1,out}, so set physical weight
    # p_phys[i] = p_col[i], q_phys[i] = p_col[1] * (d_scalar * d_scalar) * (q_col[i] / q_col[1])!
    scale_pq = (p_col[1] * d_scalar * d_scalar) / q_col[1]
    q_eff = {i: scale_pq * q_col[i] for i in range(6)}
    for i in (0, 5):
        h_out_3[i] = mat_scale(p_col[i] / q_eff[i], mat_mul(k_op_3, mat_mul(h_in_3[i], kt_op_3)))

    # Verify ALL 6 hypothesis prefix equations p_i K H_{i,in} K^T == q_eff_i H_{i,out}:
    for i in range(6):
        lhs_i = mat_scale(p_col[i], mat_mul(k_op_3, mat_mul(h_in_3[i], kt_op_3)))
        rhs_i = mat_scale(q_eff[i], h_out_3[i])
        assert mat_eq(lhs_i, rhs_i), f"3x3 prefix eq failed for state {i}"

    # Now perform §5.4 metric splitting into 3 flags ell in {0, 1, 2} and verify (24)-(27):
    trace_sum_anchor_in = QSqrt2(0)
    for ell in range(3):
        ef = [[QSqrt2(1) if r == ell else QSqrt2(0)] for r in range(3)]
        vf_in = mat_mul(lb_in_inv_3, ef)
        vf_out = mat_mul(lb_out_inv_3, ef)
        nf_in_half = [[nf_sqrt_in_3[ell]]]
        nf_out_half = [[nf_sqrt_out_3[ell]]]
        nf_in_inv_half = [[QSqrt2(1) / nf_sqrt_in_3[ell]]]

        k_tilde = mat_mul(nf_out_half, mat_mul([[d_scalar]], nf_in_inv_half))
        # Check TNI on flag ell: 1 - k_tilde^2 > 0
        assert (QSqrt2(1) - k_tilde[0][0] * k_tilde[0][0]).is_positive()

        u_in = {}
        u_out = {}
        for i in range(6):
            u_in[i] = mat_mul(
                nf_in_half,
                mat_mul(mat_transpose(vf_in), mat_mul(h_in_3[i], mat_mul(vf_in, nf_in_half))),
            )
            u_out[i] = mat_mul(
                nf_out_half,
                mat_mul(mat_transpose(vf_out), mat_mul(h_out_3[i], mat_mul(vf_out, nf_out_half))),
            )
            # Check exact metric-split state equation for ALL 6 hypotheses (including spectator 5!):
            lhs_u = mat_scale(p_col[i], mat_mul(k_tilde, mat_mul(u_in[i], mat_transpose(k_tilde))))
            rhs_u = mat_scale(q_eff[i], u_out[i])
            assert mat_eq(lhs_u, rhs_u), f"Metric-split eq (24) failed for i={i}, ell={ell}"

        trace_sum_anchor_in = trace_sum_anchor_in + mat_trace(u_in[1])

        # Check eqs (25) and (26) for all 3 noncommuting denominators j in {2, 3, 4}:
        for j in denom_letters:
            expect_factor = ahat_inv_3[j][ell][ell]
            kappa_in = expect_factor / mu_in_3[j]
            kappa_out = expect_factor / mu_out_3[j]
            assert kappa_in.is_positive() and kappa_out.is_positive()
            assert mat_eq(u_in[j], mat_scale(kappa_in, u_in[1])), "Eq (25) input failed!"
            assert mat_eq(u_out[j], mat_scale(kappa_out, u_out[1])), "Eq (25) output failed!"
            # Exponentiated form of conserved grade (26): (p_j/p_b)*kappa_in == (q_j/q_b)*kappa_out
            assert (p_col[j] / p_col[1]) * kappa_in == (q_eff[j] / q_eff[1]) * kappa_out, "Eq (26) failed!"

    # Check exact anchor trace completeness (27):
    assert trace_sum_anchor_in == mat_trace(hb_in_3), "Eq (27) anchor trace failed on 3x3!"

    # --- Part 2D: 4x4 Multiplicity Block (d_r = 2, m_r = 2) + Exact TP Diagnostic (28)-(29) ---
    # Construct dense 4x4 rational SPD H_b = L_b^2 where N_1, N_2 are NON-DIAGONAL 2x2
    # rational SPD matrices with exact rational 2x2 square roots N_1^{1/2}, N_2^{1/2}!
    p1_2 = to_q_matrix([[Fraction(9, 25), Fraction(12, 25)], [Fraction(12, 25), Fraction(16, 25)]])
    p2_2 = to_q_matrix([[Fraction(16, 25), Fraction(-12, 25)], [Fraction(-12, 25), Fraction(9, 25)]])
    blk_a = mat_add(mat_scale(Fraction(15), p1_2), mat_scale(Fraction(12), p2_2))
    blk_b = mat_add(mat_scale(Fraction(8), p1_2), mat_scale(Fraction(9), p2_2))
    blk_c = mat_add(mat_scale(Fraction(6), p1_2), mat_scale(Fraction(12), p2_2))

    lb_4 = [
        blk_a[0] + blk_b[0],
        blk_a[1] + blk_b[1],
        blk_b[0] + blk_c[0],
        blk_b[1] + blk_c[1],
    ]
    assert is_symmetric_spd(lb_4)
    hb_4 = mat_mul(lb_4, lb_4)
    lb_4_inv = mat_inv(lb_4)

    nf_sqrt_4 = [
        mat_add(mat_scale(Fraction(17), p1_2), mat_scale(Fraction(15), p2_2)),
        mat_add(mat_scale(Fraction(10), p1_2), mat_scale(Fraction(15), p2_2)),
    ]
    e_isom_4 = [
        to_q_matrix([[1, 0], [0, 1], [0, 0], [0, 0]]),
        to_q_matrix([[0, 0], [0, 0], [1, 0], [0, 1]]),
    ]
    for ell in (0, 1):
        nf_4 = mat_mul(mat_transpose(e_isom_4[ell]), mat_mul(hb_4, e_isom_4[ell]))
        assert mat_eq(mat_mul(nf_sqrt_4[ell], nf_sqrt_4[ell]), nf_4)
        assert not mat_is_zero(mat_commutator(nf_4, to_q_matrix([[1, 0], [0, 2]])))

    # Orthogonal 2x2 rational rotations U_out on multiplicity space C^2 for 2 outputs y in {0, 1}:
    u_rot = [
        to_q_matrix([[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]),
        to_q_matrix([[Fraction(5, 13), Fraction(12, 13)], [Fraction(-12, 13), Fraction(5, 13)]]),
    ]
    refl_v = mat_sub(p1_2, p2_2)  # rational reflection commuting with p1_2, p2_2!

    # Build a 2-input (x in {0,1}) -> 2-output (y in {0,1}), 2-Kraus (nu in {0,1}) EXACT TP
    # 4x4 comparison with k = 6 hypotheses (3 noncommuting 2x2 denominators + apex + anchor + spectator)!
    ahat_2 = {
        2: to_q_matrix([[Fraction(4, 3), Fraction(1, 3)], [Fraction(1, 3), Fraction(2, 3)]]),
        3: to_q_matrix([[Fraction(3, 4), Fraction(-1, 5)], [Fraction(-1, 5), Fraction(5, 4)]]),
        4: to_q_matrix([[Fraction(6, 5), Fraction(2, 7)], [Fraction(2, 7), Fraction(4, 5)]]),
    }
    for j in denom_letters:
        assert is_symmetric_spd(ahat_2[j]) and mat_trace(ahat_2[j]) == Fraction(2)
    assert not mat_is_zero(mat_commutator(ahat_2[2], ahat_2[3]))
    assert not mat_is_zero(mat_commutator(ahat_2[3], ahat_2[4]))
    ahat_2_inv = {j: mat_inv(ahat_2[j]) for j in denom_letters}

    # Physical anchor probabilities p_b(x), q_b(y) and transition weights c_{y|x,nu}^2:
    # Choose c_{y|x,nu} so sum_{y,nu} c_{y|x,nu}^2 == 1 (TP!) and sum_{x,nu} p_b(x)*c^2 == q_b(y)!
    pb = [Fraction(2, 5), Fraction(3, 5)]
    # x=0: (3/5)^2 [y=0,nu=0] + (12/25)^2? Use Pythagorean quadruples:
    # (2/7)^2 + (3/7)^2 + (6/7)^2 = 4/49 + 9/49 + 36/49 = 1!
    # x=0: y=0 gets (2/7)^2 + (3/7)^2 = 13/49, y=1 gets (6/7)^2 + 0 = 36/49.
    # x=1: y=0 gets (6/7)^2 + 0 = 36/49, y=1 gets (2/7)^2 + (3/7)^2 = 13/49.
    c_weights = {
        (0, 0, 0): Fraction(2, 7),
        (0, 0, 1): Fraction(3, 7),
        (1, 0, 0): Fraction(6, 7),
        (1, 0, 1): Fraction(0),
        (0, 1, 0): Fraction(6, 7),
        (0, 1, 1): Fraction(0),
        (1, 1, 0): Fraction(2, 7),
        (1, 1, 1): Fraction(3, 7),
    }
    qb = [
        sum(pb[x] * (c_weights[(y, x, nu)] ** 2) for x in (0, 1) for nu in (0, 1))
        for y in (0, 1)
    ]
    assert sum(qb) == Fraction(1)

    # Set conserved denominator grades: choose p_j(x)/p_b(x) and mu_{j,in}(x) so both inputs x=0,1
    # map to the SAME conserved total charges eta_j on outputs y=0,1!
    # Specifically, p_j(x) = pb[x] * r_in_j[x], mu_{j,in}(x) = r_in_j[x] * base_mu_j,
    # so (p_j(x)/p_b(x)) / mu_{j,in}(x) = 1 / base_mu_j is constant across x in {0, 1}!
    # And q_j(y) = qb[y] * r_out_j[y], mu_{j,out}(y) = r_out_j[y] * base_mu_j!
    # Then gamma_j(x, y) = (q_j(y)/q_b(y)) / (p_j(x)/p_b(x)) = r_out_j[y] / r_in_j[x]
    # == mu_{j,out}(y) / mu_{j,in}(x) for ALL pairs (x, y)!!
    base_mu = {2: Fraction(2), 3: Fraction(3, 2), 4: Fraction(5, 3)}
    r_in = {
        2: [Fraction(1), Fraction(2)],
        3: [Fraction(3, 2), Fraction(1, 2)],
        4: [Fraction(2, 3), Fraction(4, 3)],
    }
    r_out = {
        2: [Fraction(3), Fraction(1, 2)],
        3: [Fraction(1), Fraction(2)],
        4: [Fraction(5, 3), Fraction(1)],
    }

    # Also match joint height E(x)*M_in(x) = E'(y)*M_out(y) = Lambda = 1 with rational weights
    # u = (1/4, 1/4, 1/4, 1/4) on J = {1, 2, 3, 4} using exact 4th powers so E(x), E'(y) in Q!
    # Put p_j(x) = pb[x] * (s_in_j[x]^4) and set r_in[j][x] = s_in_j[x]^4!
    s_in = {
        2: [Fraction(1), Fraction(2)],
        3: [Fraction(3, 2), Fraction(1)],
        4: [Fraction(2), Fraction(1, 2)],
    }
    s_out = {
        2: [Fraction(2), Fraction(1)],
        3: [Fraction(1), Fraction(3, 2)],
        4: [Fraction(1, 2), Fraction(2)],
    }
    for j in denom_letters:
        r_in[j] = [s ** 4 for s in s_in[j]]
        r_out[j] = [s ** 4 for s in s_out[j]]

    # With u_1 = u_2 = u_3 = u_4 = 1/4:
    # prod_{j in J} p_j(x)^{1/4} = pb[x] * s_in[2][x] * s_in[3][x] * s_in[4][x]!
    # Set M_in(x) = [2, 3], M_out(y) = [4, 1], Lambda = 6, so E(x) = Lambda / M_in(x), E'(y) = Lambda / M_out(y):
    m_in_4 = [Fraction(2), Fraction(3)]
    m_out_4 = [Fraction(4), Fraction(1)]
    lam_height = Fraction(6)

    p_tab_4: dict[int, list[Fraction]] = {1: pb}
    q_tab_4: dict[int, list[Fraction]] = {1: qb}
    for j in denom_letters:
        p_tab_4[j] = [pb[x] * r_in[j][x] for x in (0, 1)]
        q_tab_4[j] = [qb[y] * r_out[j][y] for y in (0, 1)]
    p_tab_4[0] = [
        (lam_height / m_in_4[x]) * pb[x] * s_in[2][x] * s_in[3][x] * s_in[4][x]
        for x in (0, 1)
    ]
    q_tab_4[0] = [
        (lam_height / m_out_4[y]) * qb[y] * s_out[2][y] * s_out[3][y] * s_out[4][y]
        for y in (0, 1)
    ]
    p_tab_4[5] = [Fraction(3, 7), Fraction(4, 7)]
    q_tab_4[5] = [Fraction(1, 3), Fraction(2, 3)]

    # Construct input and output 4x4 prefix tuples:
    lb_out_4 = []
    hb_out_4 = []
    lb_out_4_inv = []
    nf_sqrt_out_4 = []
    for y in (0, 1):
        iu = mat_kron(mat_eye(2), u_rot[y])
        iut = mat_transpose(iu)
        lby = mat_mul(iu, mat_mul(lb_4, iut))
        lb_out_4.append(lby)
        hb_out_4.append(mat_mul(lby, lby))
        lb_out_4_inv.append(mat_inv(lby))
        nf_sqrt_out_4.append([
            mat_mul(u_rot[y], mat_mul(nf_sqrt_4[ell], mat_transpose(u_rot[y])))
            for ell in (0, 1)
        ])

    h_in_4: dict[tuple[int, int], list[list[Fraction]]] = {}
    h_out_4: dict[tuple[int, int], list[list[Fraction]]] = {}
    for x in (0, 1):
        h_in_4[(1, x)] = hb_4
        for j in denom_letters:
            mu_jx = base_mu[j] * r_in[j][x]
            sj_inv = mat_kron(mat_scale(Fraction(1) / mu_jx, ahat_2_inv[j]), mat_eye(2))
            h_in_4[(j, x)] = mat_mul(lb_4, mat_mul(sj_inv, lb_4))
        # Noncommuting spectator 5 and apex 0 on input:
        h_in_4[(0, x)] = mat_scale(m_in_4[x], hb_4)
        h_in_4[(5, x)] = mat_add(
            mat_scale(Fraction(2 + x), mat_eye(4)),
            to_q_matrix([
                [1, 1, 0, 1],
                [1, 2, 1, 0],
                [0, 1, 3, -1],
                [1, 0, -1, 2],
            ]),
        )
        assert is_symmetric_spd(h_in_4[(5, x)])

    for y in (0, 1):
        h_out_4[(1, y)] = hb_out_4[y]
        for j in denom_letters:
            mu_jy = base_mu[j] * r_out[j][y]
            sj_inv = mat_kron(mat_scale(Fraction(1) / mu_jy, ahat_2_inv[j]), mat_eye(2))
            h_out_4[(j, y)] = mat_mul(lb_out_4[y], mat_mul(sj_inv, lb_out_4[y]))

    # Multiplicity matrices D_{y|x,nu} = c_{y|x,nu} * V_nu * U_y^T (V_0 = I_2, V_1 = refl_v):
    v_mult = [mat_eye(2), refl_v]
    d_mult: dict[tuple[int, int, int], list[list[Fraction]]] = {}
    k_ops_4: dict[tuple[int, int, int], list[list[Fraction]]] = {}
    for x in (0, 1):
        tp_sum = mat_zeros(4, 4)
        for y in (0, 1):
            for nu in (0, 1):
                cw = c_weights[(y, x, nu)]
                dm = mat_scale(cw, mat_mul(v_mult[nu], mat_transpose(u_rot[y])))
                d_mult[(y, x, nu)] = dm
                kop = mat_mul(
                    lb_out_4[y],
                    mat_mul(mat_kron(mat_eye(2), mat_transpose(dm)), lb_4_inv),
                )
                k_ops_4[(y, x, nu)] = kop
                tp_sum = mat_add(tp_sum, mat_mul(mat_transpose(kop), kop))
        # Confirm EXACT 4x4 TP!
        assert mat_eq(tp_sum, mat_eye(4)), "4x4 multi-branch channel is not exact TP!"

    # Define apex and spectator outputs by actual channel pushforward and check ALL 6 states:
    for y in (0, 1):
        for i in (0, 5):
            acc = mat_zeros(4, 4)
            for x in (0, 1):
                for nu in (0, 1):
                    kop = k_ops_4[(y, x, nu)]
                    acc = mat_add(
                        acc,
                        mat_scale(p_tab_4[i][x], mat_mul(kop, mat_mul(h_in_4[(i, x)], mat_transpose(kop)))),
                    )
            h_out_4[(i, y)] = mat_scale(Fraction(1) / q_tab_4[i][y], acc)

        for i in range(6):
            acc = mat_zeros(4, 4)
            for x in (0, 1):
                for nu in (0, 1):
                    kop = k_ops_4[(y, x, nu)]
                    acc = mat_add(
                        acc,
                        mat_scale(p_tab_4[i][x], mat_mul(kop, mat_mul(h_in_4[(i, x)], mat_transpose(kop)))),
                    )
            assert mat_eq(acc, mat_scale(q_tab_4[i][y], h_out_4[(i, y)])), f"4x4 eq failed for state {i}"

    # Verify 4x4 non-scalar 2x2 metric splitting (24)-(27) AND diagnostic equivalence (28)-(29):
    # Note the dual ranges W_0^flat and W_1^flat are GENUINELY NON-ORTHOGONAL:
    w0_flat = mat_mul(lb_4, e_isom_4[0])
    w1_flat = mat_mul(lb_4, e_isom_4[1])
    assert not mat_is_zero(mat_mul(mat_transpose(w0_flat), w1_flat)), "Dual ranges unexpectedly orthogonal!"

    u_in_4: dict[tuple[int, int, int], list[list[Fraction]]] = {}
    u_out_4: dict[tuple[int, int, int], list[list[Fraction]]] = {}
    for x in (0, 1):
        tr_sum_x = Fraction(0)
        for ell in (0, 1):
            vf = mat_mul(lb_4_inv, e_isom_4[ell])
            nf_h = nf_sqrt_4[ell]
            for i in range(6):
                u_mat = mat_mul(nf_h, mat_mul(mat_transpose(vf), mat_mul(h_in_4[(i, x)], mat_mul(vf, nf_h))))
                u_in_4[(i, x, ell)] = u_mat
            tr_sum_x += mat_trace(u_in_4[(1, x, ell)])
        assert tr_sum_x == mat_trace(hb_4), "4x4 anchor trace completeness (27) failed on input!"
        # Verify spectator row trace is NOT equal to tr(H_5), proving line 468!
        tr_spec_split = mat_trace(u_in_4[(5, x, 0)]) + mat_trace(u_in_4[(5, x, 1)])
        assert tr_spec_split != mat_trace(h_in_4[(5, x)])

    for y in (0, 1):
        tr_sum_y = Fraction(0)
        for ell in (0, 1):
            vf = mat_mul(lb_out_4_inv[y], e_isom_4[ell])
            nf_h = nf_sqrt_out_4[y][ell]
            for i in range(6):
                u_mat = mat_mul(nf_h, mat_mul(mat_transpose(vf), mat_mul(h_out_4[(i, y)], mat_mul(vf, nf_h))))
                u_out_4[(i, y, ell)] = u_mat
            tr_sum_y += mat_trace(u_out_4[(1, y, ell)])
        assert tr_sum_y == mat_trace(hb_out_4[y]), "4x4 anchor trace completeness (27) failed on output!"

    # Verify 2x2 multiplicity Kraus operators K_tilde = N_{f'}^{1/2} D^* N_f^{-1/2} are TP
    # and satisfy ALL 6 state equations (24), proportionality (25), grade conservation (26),
    # and diagnostic signed measure vanishing (29) Delta_T^beta == 0 <=> delta_T == 0!
    delta_t_height = Fraction(0)
    delta_t_full: dict[tuple[Fraction, Fraction, Fraction, Fraction], Fraction] = {}

    for ell in (0, 1):
        nf_in_h = nf_sqrt_4[ell]
        nf_in_invh = mat_inv(nf_in_h)
        for x in (0, 1):
            tp_2x2 = mat_zeros(2, 2)
            for y in (0, 1):
                nf_out_h = nf_sqrt_out_4[y][ell]
                for nu in (0, 1):
                    kt_2 = mat_mul(nf_out_h, mat_mul(mat_transpose(d_mult[(y, x, nu)]), nf_in_invh))
                    tp_2x2 = mat_add(tp_2x2, mat_mul(mat_transpose(kt_2), kt_2))
            assert mat_eq(tp_2x2, mat_eye(2)), "2x2 metric-split Kraus not TP!"

            # Record input contribution to delta_T and Delta_T^beta (using exponentiated likelihoods):
            wt_in = p_tab_4[1][x] * mat_trace(u_in_4[(1, x, ell)])
            ht_in = (
                (p_tab_4[0][x] / (p_tab_4[1][x] * s_in[2][x] * s_in[3][x] * s_in[4][x]))
                * m_in_4[x]
            )
            assert ht_in == lam_height
            delta_t_height += wt_in  # at single height lam_height
            charges_in = tuple(
                (p_tab_4[j][x] / p_tab_4[1][x]) * (ahat_2_inv[j][ell][ell] / (base_mu[j] * r_in[j][x]))
                for j in denom_letters
            )
            key_in = (ht_in,) + charges_in
            delta_t_full[key_in] = delta_t_full.get(key_in, Fraction(0)) + wt_in

        for y in (0, 1):
            nf_out_h = nf_sqrt_out_4[y][ell]
            for i in range(6):
                acc_2 = mat_zeros(2, 2)
                for x in (0, 1):
                    for nu in (0, 1):
                        kt_2 = mat_mul(nf_out_h, mat_mul(mat_transpose(d_mult[(y, x, nu)]), nf_in_invh))
                        acc_2 = mat_add(
                            acc_2,
                            mat_scale(p_tab_4[i][x], mat_mul(kt_2, mat_mul(u_in_4[(i, x, ell)], mat_transpose(kt_2)))),
                        )
                assert mat_eq(acc_2, mat_scale(q_tab_4[i][y], u_out_4[(i, y, ell)])), "4x4 eq (24) failed!"

            wt_out = q_tab_4[1][y] * mat_trace(u_out_4[(1, y, ell)])
            ht_out = (
                (q_tab_4[0][y] / (q_tab_4[1][y] * s_out[2][y] * s_out[3][y] * s_out[4][y]))
                * m_out_4[y]
            )
            assert ht_out == lam_height
            delta_t_height -= wt_out
            charges_out = tuple(
                (q_tab_4[j][y] / q_tab_4[1][y]) * (ahat_2_inv[j][ell][ell] / (base_mu[j] * r_out[j][y]))
                for j in denom_letters
            )
            key_out = (ht_out,) + charges_out
            delta_t_full[key_out] = delta_t_full.get(key_out, Fraction(0)) - wt_out

    assert delta_t_height == Fraction(0), "Matched sector delta_T != 0"
    assert all(v == Fraction(0) for v in delta_t_full.values()), "Eq (29) Delta_T^beta != 0 when delta_T == 0!"

    # --- Part 2E: Multi-raw-block prefix C^4 = C^2_{r1} (+) C^2_{r2} with H_b NOT commuting
    #              with block projections P_{r1}, P_{r2} (dense off-diagonal H_b coupling)! ---
    lb_coupled = to_q_matrix([
        [8, 2, 2, 3],
        [2, 8, 3, 2],
        [2, 3, 14, 4],
        [3, 2, 4, 14],
    ])
    assert is_symmetric_spd(lb_coupled)
    hb_coupled = mat_mul(lb_coupled, lb_coupled)
    lb_coupled_inv = mat_inv(lb_coupled)
    nf_coupled_sqrt = [Fraction(9), Fraction(9), Fraction(15), Fraction(15)]
    for idx_f in range(4):
        assert hb_coupled[idx_f][idx_f] == nf_coupled_sqrt[idx_f] ** 2

    # Confirm H_b does NOT commute with the block projection P_{r1} = diag(1, 1, 0, 0):
    p_r1 = to_q_matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
    assert not mat_is_zero(mat_commutator(hb_coupled, p_r1))

    # Two raw blocks r1, r2 of the SAME normalized type ahat_2 with DISTINCT scales mu_{j,r1} != mu_{j,r2}:
    mu_r1_in = {2: Fraction(1), 3: Fraction(2), 4: Fraction(3)}
    mu_r2_in = {2: Fraction(2), 3: Fraction(4), 4: Fraction(6)}  # factor 2 larger
    # Choose physical shift gamma_j = 2 so ONLY r1_in -> r2_out is compatible (and r2_in -> 0)!
    p_mb = {0: Fraction(1), 1: Fraction(1), 2: Fraction(1), 3: Fraction(1), 4: Fraction(1), 5: Fraction(1)}
    q_mb = {0: Fraction(1, 16), 1: Fraction(1, 16), 2: Fraction(1, 8), 3: Fraction(1, 8), 4: Fraction(1, 8), 5: Fraction(1, 16)}
    # Here q_j/q_b = 2, p_j/p_b = 1 => gamma_j = 2 for j in {2, 3, 4}!
    # Thus mu_{j, r2_out} = 2 * mu_{j, r1_in} matches when output uses the SAME scales (mu_r1, mu_r2)!
    h_mb_in: dict[int, list[list[Fraction]]] = {1: hb_coupled}
    for j in denom_letters:
        sj_inv_4 = [
            [ahat_2_inv[j][0][0] / mu_r1_in[j], ahat_2_inv[j][0][1] / mu_r1_in[j], Fraction(0), Fraction(0)],
            [ahat_2_inv[j][1][0] / mu_r1_in[j], ahat_2_inv[j][1][1] / mu_r1_in[j], Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), ahat_2_inv[j][0][0] / mu_r2_in[j], ahat_2_inv[j][0][1] / mu_r2_in[j]],
            [Fraction(0), Fraction(0), ahat_2_inv[j][1][0] / mu_r2_in[j], ahat_2_inv[j][1][1] / mu_r2_in[j]],
        ]
        h_mb_in[j] = mat_mul(lb_coupled, mat_mul(sj_inv_4, lb_coupled))
    h_mb_in[0] = mat_scale(Fraction(2), hb_coupled)
    h_mb_in[5] = to_q_matrix([
        [5, 1, 1, 0],
        [1, 4, 0, 1],
        [1, 0, 6, 2],
        [0, 1, 2, 5],
    ])
    assert is_symmetric_spd(h_mb_in[5])

    # Intertwiner B: H_out -> H_in sends ONLY r2_out -> r1_in with scalar d_12 = 1/4:
    d_12 = Fraction(1, 4)
    b_inter = to_q_matrix([
        [0, 0, d_12, 0],
        [0, 0, 0, d_12],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    # Verify B S_{j,out} == gamma_j S_{j,in} B for all j in {2, 3, 4}:
    for j in denom_letters:
        sj_4 = [
            [ahat_2[j][0][0] * mu_r1_in[j], ahat_2[j][0][1] * mu_r1_in[j], Fraction(0), Fraction(0)],
            [ahat_2[j][1][0] * mu_r1_in[j], ahat_2[j][1][1] * mu_r1_in[j], Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), ahat_2[j][0][0] * mu_r2_in[j], ahat_2[j][0][1] * mu_r2_in[j]],
            [Fraction(0), Fraction(0), ahat_2[j][1][0] * mu_r2_in[j], ahat_2[j][1][1] * mu_r2_in[j]],
        ]
        assert mat_eq(mat_mul(b_inter, sj_4), mat_scale(Fraction(2), mat_mul(sj_4, b_inter)))

    k_mb = mat_mul(lb_coupled, mat_mul(mat_transpose(b_inter), lb_coupled_inv))
    # Verify strict TNI on C^4:
    assert is_symmetric_spd(mat_sub(mat_eye(4), mat_mul(mat_transpose(k_mb), k_mb)))

    # Pushforward output states on C^4 (note r1_out receives 0 from this branch; in a 2-branch
    # sector a second input x2 supplies r1_out! Test full 2-input -> 1-output sector):
    # Input x_a (gamma = 2) routes r1_in -> r2_out; Input x_b (gamma = 1) routes r1_in -> r1_out & r2_in -> r2_out!
    b_id = mat_scale(Fraction(1, 4), mat_eye(4))
    k_mb_b = mat_mul(lb_coupled, mat_mul(mat_transpose(b_id), lb_coupled_inv))
    assert is_symmetric_spd(mat_sub(mat_eye(4), mat_mul(mat_transpose(k_mb_b), k_mb_b)))

    p_mb_b = {0: Fraction(1), 1: Fraction(1), 2: Fraction(2), 3: Fraction(2), 4: Fraction(2), 5: Fraction(1)}
    q_mb_tot = {
        i: (p_mb[1] * (d_12 ** 2) + p_mb_b[1] * Fraction(1, 16)) * (Fraction(2) if i in denom_letters else Fraction(1))
        for i in range(6)
    }
    # Wait: on r1_out, only x_b contributes (weight 1/16); on r2_out, BOTH x_a and x_b contribute (1/16 + 1/16 = 1/8)!
    # Weight x_a on r1_in and x_b ONLY on r1_in -> r1_out (B_b = diag(1/4, 1/4, 0, 0)) so output is exact H_mb_in!
    b_only_r1 = to_q_matrix([
        [d_12, 0, 0, 0],
        [0, d_12, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    k_mb_only_r1 = mat_mul(lb_coupled, mat_mul(mat_transpose(b_only_r1), lb_coupled_inv))
    assert is_symmetric_spd(mat_sub(mat_eye(4), mat_mul(mat_transpose(k_mb_only_r1), k_mb_only_r1)))

    h_mb_out: dict[int, list[list[Fraction]]] = {}
    q_mb_exact = {0: Fraction(1, 16), 1: Fraction(1, 16), 2: Fraction(1, 8), 3: Fraction(1, 8), 4: Fraction(1, 8), 5: Fraction(1, 16)}
    for i in range(6):
        if i in (1, 2, 3, 4):
            h_mb_out[i] = h_mb_in[i]
        else:
            sum_out = mat_add(
                mat_scale(p_mb[i], mat_mul(k_mb, mat_mul(h_mb_in[i], mat_transpose(k_mb)))),
                mat_scale(p_mb_b[i], mat_mul(k_mb_only_r1, mat_mul(h_mb_in[i], mat_transpose(k_mb_only_r1)))),
            )
            h_mb_out[i] = mat_scale(Fraction(1) / q_mb_exact[i], sum_out)

        lhs_chk = mat_add(
            mat_scale(p_mb[i], mat_mul(k_mb, mat_mul(h_mb_in[i], mat_transpose(k_mb)))),
            mat_scale(p_mb_b[i], mat_mul(k_mb_only_r1, mat_mul(h_mb_in[i], mat_transpose(k_mb_only_r1)))),
        )
        assert mat_eq(lhs_chk, mat_scale(q_mb_exact[i], h_mb_out[i])), f"Coupled 4x4 eq failed for i={i}"

    # Verify metric-split scalar equations (24)-(27) hold on ALL 4 flags f in {0,1,2,3}
    # despite dense off-diagonal H_b coupling between raw blocks r1={0,1} and r2={2,3}!
    u_mb_in = {}
    u_mb_out = {}
    for f_idx in range(4):
        ef = [[Fraction(1) if r == f_idx else Fraction(0)] for r in range(4)]
        vf = mat_mul(lb_coupled_inv, ef)
        nfh = nf_coupled_sqrt[f_idx]
        for i in range(6):
            u_mb_in[(i, f_idx)] = nfh * mat_mul(mat_transpose(vf), mat_mul(h_mb_in[i], vf))[0][0] * nfh
            u_mb_out[(i, f_idx)] = nfh * mat_mul(mat_transpose(vf), mat_mul(h_mb_out[i], vf))[0][0] * nfh

    assert sum(u_mb_in[(1, f_idx)] for f_idx in range(4)) == mat_trace(hb_coupled)
    # Output flags f'=0,1 (block r1) receive ONLY from x_b's f=0,1;
    # Output flags f'=2,3 (block r2) receive ONLY from x_a's f=0,1!
    for ell in (0, 1):
        kt_b = nf_coupled_sqrt[ell] * d_12 / nf_coupled_sqrt[ell]
        kt_a = nf_coupled_sqrt[2 + ell] * d_12 / nf_coupled_sqrt[ell]
        assert kt_b ** 2 < Fraction(1) and kt_a ** 2 < Fraction(1)
        for i in range(6):
            assert p_mb_b[i] * (kt_b ** 2) * u_mb_in[(i, ell)] == q_mb_exact[i] * u_mb_out[(i, ell)]
            assert p_mb[i] * (kt_a ** 2) * u_mb_in[(i, ell)] == q_mb_exact[i] * u_mb_out[(i, 2 + ell)]


# ============================================================================
# Seam 3: §6 Newton Hull & Finite Cyclic Lattice Absorption (k = 5, Z^2)
# ============================================================================

Point2D = tuple[int, int]


def cross_2d(o: Point2D, a: Point2D, b: Point2D) -> int:
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def convex_hull_vertices_2d(points: set[Point2D]) -> list[Point2D]:
    """Exact integer Andrew monotone-chain strict extreme vertices (no collinear midpoints)."""
    pts = sorted(points)
    if len(pts) <= 1:
        return pts
    lower: list[Point2D] = []
    for p in pts:
        while len(lower) >= 2 and cross_2d(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper: list[Point2D] = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross_2d(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    # Collinear case (all points on a 1D line): lower[:-1] + upper[:-1] can be [p0, pn]
    if not hull:
        return [pts[0], pts[-1]] if pts[0] != pts[-1] else [pts[0]]
    return sorted(set(hull))


def minkowski_sum(a: set[Point2D], b: set[Point2D]) -> set[Point2D]:
    return {(x[0] + y[0], x[1] + y[1]) for x in a for y in b}


def minkowski_erosion(u: set[Point2D], b: set[Point2D]) -> set[Point2D]:
    """Exact selection erosion U (-) B = {T : T - s in U for every s in B} (eq. of line 48)."""
    assert len(b) > 0
    b_list = list(b)
    b0 = b_list[0]
    candidates = {(t[0] + b0[0], t[1] + b0[1]) for t in u}
    return {
        t for t in candidates
        if all((t[0] - s[0], t[1] - s[1]) in u for s in b_list)
    }


def poly_mul_q(
    f: dict[Point2D, Fraction],
    g: dict[Point2D, Fraction],
) -> dict[Point2D, Fraction]:
    out: dict[Point2D, Fraction] = {}
    for ga, ca in f.items():
        if ca == 0:
            continue
        for gb, cb in g.items():
            if cb == 0:
                continue
            gt = (ga[0] + gb[0], ga[1] + gb[1])
            nv = out.get(gt, Fraction(0)) + ca * cb
            if nv == 0:
                out.pop(gt, None)
            else:
                out[gt] = nv
    return out


def solve_barycentric_integer_combo(d: Point2D, vertices: list[Point2D]) -> tuple[int, list[Point2D]]:
    """Find exact integer n >= 1 and b_1,..,b_n in vertices with n*d = b_1 + ... + b_n."""
    m = len(vertices)
    if d in vertices:
        return 1, [d]
    # Caratheodory in Z^2: at most 3 vertices needed!
    # Check 2-vertex segments first:
    for i in range(m):
        for j in range(i + 1, m):
            v1, v2 = vertices[i], vertices[j]
            if cross_2d(v1, v2, d) == 0:
                dx = v2[0] - v1[0]
                dy = v2[1] - v1[1]
                lam = Fraction(d[0] - v1[0], dx) if dx != 0 else Fraction(d[1] - v1[1], dy)
                if Fraction(0) <= lam <= Fraction(1):
                    n = lam.denominator
                    k2 = lam.numerator
                    k1 = n - k2
                    combo = [v1] * k1 + [v2] * k2
                    assert sum(p[0] for p in combo) == n * d[0]
                    assert sum(p[1] for p in combo) == n * d[1]
                    return n, combo
    # Check 3-vertex triangles via exact Cramer's rule over Q:
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                v1, v2, v3 = vertices[i], vertices[j], vertices[k]
                det = cross_2d(v1, v2, v3)
                if det == 0:
                    continue
                l2 = Fraction((d[0] - v1[0]) * (v3[1] - v1[1]) - (d[1] - v1[1]) * (v3[0] - v1[0]), det)
                l3 = Fraction((v2[0] - v1[0]) * (d[1] - v1[1]) - (v2[1] - v1[1]) * (d[0] - v1[0]), det)
                l1 = Fraction(1) - l2 - l3
                if l1 >= 0 and l2 >= 0 and l3 >= 0:
                    # LCM of denominators:
                    n = l1.denominator
                    for lv in (l2, l3):
                        # exact integer lcm via gcd
                        a_n, b_n = n, lv.denominator
                        while b_n:
                            a_n, b_n = b_n, a_n % b_n
                        n = (n // a_n) * lv.denominator
                    k1 = int(l1 * n)
                    k2 = int(l2 * n)
                    k3 = int(l3 * n)
                    assert k1 + k2 + k3 == n
                    combo = [v1] * k1 + [v2] * k2 + [v3] * k3
                    assert sum(p[0] for p in combo) == n * d[0]
                    assert sum(p[1] for p in combo) == n * d[1]
                    return n, combo
    raise ValueError(f"Point {d} not in conv({vertices})")


def cyclic_absorption_set(d_set: set[Point2D], b_vertices: list[Point2D]) -> set[Point2D]:
    """Construct exact finite cyclic dummy set S from §6.1 so D + S <= B + S."""
    s_total: set[Point2D] = {(0, 0)}
    b_set = set(b_vertices)
    for d in sorted(d_set):
        n, b_seq = solve_barycentric_integer_combo(d, b_vertices)
        sd: set[Point2D] = {(0, 0)}
        sx, sy = 0, 0
        for j in range(1, n):
            sx = j * d[0] - sum(b_seq[l][0] for l in range(j))
            sy = j * d[1] - sum(b_seq[l][1] for l in range(j))
            sd.add((sx, sy))
        # Verify cyclic identity d + S_d <= B + S_d:
        assert minkowski_sum({d}, sd).issubset(minkowski_sum(b_set, sd))
        s_total = minkowski_sum(s_total, sd)
    assert minkowski_sum(d_set, s_total).issubset(minkowski_sum(b_set, s_total))
    return s_total


def test_section6_newton_hull_and_cyclic_absorption() -> None:
    # Build k = 5 hypotheses on lattice Gamma = Z^2 with deliberate interior sign cancellations!
    c_supp: set[Point2D] = {(0, 0), (1, 0), (0, 1)}
    # Equal helper weights 1/3 on C so (1 - z_x) * (1 + z_x + z_y) cancels or consider
    # f_cancel(z) = z^{(0,0)} - 2*z^{(1,0)} + z^{(2,0)} + z^{(0,2)}
    # and h_pos(z) = (1/4)*z^{(0,0)} + (1/2)*z^{(1,0)} + (1/4)*z^{(2,0)}?
    # Look! (1 - z_x) * (1 + z_x) = 1 - z_x^2: the interior grade (1, 0) VANISHES COMPLETELY!
    f_signed = {
        (0, 0): Fraction(1),
        (1, 0): Fraction(-1),
        (0, 1): Fraction(2),
        (1, 1): Fraction(-2),
    }
    h_pos = {
        (0, 0): Fraction(1, 3),
        (1, 0): Fraction(1, 3),
        (0, 1): Fraction(1, 3),
    }
    fg = poly_mul_q(f_signed, h_pos)
    # Note interior cancellation at (1, 0): f(0,0)*h(1,0) + f(1,0)*h(0,0) = 1/3 - 1/3 = 0!
    assert (1, 0) not in fg, "Expected interior sign cancellation at (1, 0)!"
    # YET Newt(f * h) == Newt(f) + Newt(h) (eq. (30)) holds identically!
    verts_fg = convex_hull_vertices_2d(set(fg.keys()))
    verts_sum = convex_hull_vertices_2d(minkowski_sum(set(f_signed.keys()), set(h_pos.keys())))
    assert verts_fg == verts_sum, "Eq (30) Newt(fg) = Newt(f) + Newt(g) failed!"
    for v in verts_sum:
        assert v in fg and fg[v] != 0

    # Also test two-level group ring (Q[Z^3])[Z^2] representing eq. (32) across continuum rays:
    # Coefficient at each external grade a in Z^2 is a signed measure in Q[Z^3].
    f_meas: dict[Point2D, dict[tuple[int, int, int], Fraction]] = {
        (0, 0): {(1, 0, -1): Fraction(1), (0, 0, 0): Fraction(-1)},
        (1, 0): {(1, 0, -1): Fraction(-1), (0, 0, 0): Fraction(1)},
        (0, 2): {(2, 1, 0): Fraction(3), (-1, 0, 2): Fraction(-3)},
    }
    n_meas_ray1: dict[Point2D, dict[tuple[int, int, int], Fraction]] = {
        (0, 0): {(0, 1, 1): Fraction(1, 3)},
        (1, 0): {(0, 1, 1): Fraction(1, 3)},
        (0, 1): {(3, -1, 0): Fraction(1, 3)},
    }
    n_meas_ray2: dict[Point2D, dict[tuple[int, int, int], Fraction]] = {
        (0, 0): {(5, 2, -1): Fraction(1, 5), (1, 1, 1): Fraction(2, 15)},
        (1, 0): {(-2, 4, 3): Fraction(1, 3)},
        (0, 1): {(0, 0, 7): Fraction(1, 3)},
    }

    def mul_two_level(
        fm: dict[Point2D, dict[tuple[int, int, int], Fraction]],
        nm: dict[Point2D, dict[tuple[int, int, int], Fraction]],
    ) -> dict[Point2D, dict[tuple[int, int, int], Fraction]]:
        res: dict[Point2D, dict[tuple[int, int, int], Fraction]] = {}
        for ga, ma in fm.items():
            for gc, mc in nm.items():
                gt = (ga[0] + gc[0], ga[1] + gc[1])
                bucket = res.setdefault(gt, {})
                for la, wa in ma.items():
                    for lc, wc in mc.items():
                        lt = (la[0] + lc[0], la[1] + lc[1], la[2] + lc[2])
                        nv = bucket.get(lt, Fraction(0)) + wa * wc
                        if nv == 0:
                            bucket.pop(lt, None)
                        else:
                            bucket[lt] = nv
                if not bucket:
                    res.pop(gt, None)
        return res

    prod1 = mul_two_level(f_meas, n_meas_ray1)
    prod2 = mul_two_level(f_meas, n_meas_ray2)
    # Ray 1 has accidental interior cancellation at (1, 0); Ray 2 does NOT!
    assert (1, 0) not in prod1
    assert (1, 0) in prod2
    # YET BOTH rays have the EXACT SAME external Newton hull vertices P_L!
    v_pl = convex_hull_vertices_2d(minkowski_sum(set(f_meas.keys()), c_supp))
    assert convex_hull_vertices_2d(set(prod1.keys())) == v_pl
    assert convex_hull_vertices_2d(set(prod2.keys())) == v_pl

    # Now run simultaneous finite cyclic absorption (33) for k = 5 hypotheses:
    # 5 row-mass deficit supports supp(f_i) and all 26 subsets L <= [5] (|L| >= 2),
    # obeying the monotonicity A_pi <= A_L whenever pi <= L!
    a_phys: set[Point2D] = {(0, 0), (1, 0), (0, 1), (1, 1)}
    pair_supports: dict[tuple[int, int], set[Point2D]] = {
        (0, 1): {(0, 0), (1, 0)},
        (0, 2): {(0, 1)},
        (0, 3): {(1, 0), (1, 1)},
        (0, 4): set(),  # completely neutral pair -> empty support omitted as in line 549!
        (1, 2): {(0, 0), (0, 1)},
        (1, 3): {(1, 0), (1, 1)},
        (1, 4): {(0, 0), (1, 0)},
        (2, 3): {(0, 1), (1, 0), (1, 1)},
        (2, 4): {(0, 1)},
        (3, 4): {(1, 0), (1, 1)},
    }
    subset_supports: dict[tuple[int, ...], set[Point2D]] = {}
    for r_sz in range(2, 6):
        for sub in itertools.combinations(range(5), r_sz):
            acc_s: set[Point2D] = set()
            for p_sub in itertools.combinations(sub, 2):
                acc_s |= pair_supports[p_sub]
            subset_supports[sub] = acc_s

    mass_supports: dict[int, set[Point2D]] = {
        i: {(0, 0), (1, 1)} for i in range(5)
    }

    # Build ONE unified finite cyclic dummy set S absorbing ALL 5 + 26 constraints (33):
    s_unified: set[Point2D] = {(0, 0)}
    v_mass: dict[int, list[Point2D]] = {}
    for i in range(5):
        lhs_i = minkowski_sum(mass_supports[i], c_supp)
        vi = convex_hull_vertices_2d(lhs_i)
        v_mass[i] = vi
        si = cyclic_absorption_set(lhs_i, vi)
        s_unified = minkowski_sum(s_unified, si)

    v_sub: dict[tuple[int, ...], list[Point2D]] = {}
    for sub, a_l in subset_supports.items():
        if not a_l:
            continue
        lhs_l = minkowski_sum(a_l, c_supp)
        vl = convex_hull_vertices_2d(lhs_l)
        v_sub[sub] = vl
        sl = cyclic_absorption_set(lhs_l, vl)
        s_unified = minkowski_sum(s_unified, sl)

    # Verify (33) holds SIMULTANEOUSLY for all 5 rows and all non-empty subsets L:
    for i in range(5):
        assert minkowski_sum(minkowski_sum(mass_supports[i], c_supp), s_unified).issubset(
            minkowski_sum(set(v_mass[i]), s_unified)
        )
    for sub, a_l in subset_supports.items():
        if not a_l:
            continue
        assert minkowski_sum(minkowski_sum(a_l, c_supp), s_unified).issubset(
            minkowski_sum(set(v_sub[sub]), s_unified)
        )

    # Verify on a finite non-global selected set U subset Z^2 that for every T in U_0 = U (-) S,
    # participating active-nonneutral physical grades ALWAYS witness a valid vertex v in V_L cap U!
    c0_supp = minkowski_sum(c_supp, s_unified)
    # Pick U big enough around s_unified + [0,3]^2 so U_0 is non-empty and non-global:
    base_box = {(x, y) for x in range(4) for y in range(4)}
    u_valid = minkowski_sum(base_box, s_unified)
    # Remove one corner from base_box's outer shell to make U genuinely non-global/selected:
    max_pt = max(u_valid)
    u_valid.remove(max_pt)
    u0_valid = minkowski_erosion(u_valid, s_unified)
    assert len(u0_valid) > 0

    for t_grade in u0_valid:
        for sub, a_l in subset_supports.items():
            if not a_l:
                continue
            participating_nonneutral = [
                a for a in a_l if (t_grade[0] - a[0], t_grade[1] - a[1]) in c0_supp
            ]
            if participating_nonneutral:
                # Must decompose T = v + s1 with v in V_L cap U and s1 in S!
                witness_found = any(
                    (t_grade[0] - s1[0], t_grade[1] - s1[1]) in u_valid
                    and (t_grade[0] - s1[0], t_grade[1] - s1[1]) in v_sub[sub]
                    for s1 in s_unified
                )
                assert witness_found, f"Padding failed to witness valid Newton vertex at T={t_grade}, L={sub}"


# ============================================================================
# Seam 4: §7 Pooled Algebra, Unused Flags, e^lambda Convolution, & n=4,5 Erosion
# ============================================================================

def test_section7_pooled_algebra_and_multipair_induction() -> None:
    # --- Part 4A: §7.3 Pooled algebra, Petz cocycle (40), stationary invariance,
    #              unused flag scalar extension, and e^lambda convolution (42)-(43) ---
    # Construct n = 4 hypotheses, 3 external flags c in {0, 1, 2} where flags {0, 1}
    # participate in occupied (0, 1)-neutral sectors in U_*, while flag 2 is UNUSED!
    # On involved flags {0, 1}, use 2x2 non-diagonal quantum states where L_c = log(H_{0,c}/H_{1,c})
    # has distinct eigenvalues in basis {u1, u2} (3/5, 4/5), and verify that the unique
    # stationary state of the pooled channel A_h + flag dephasing commutes with L_c
    # for ALL h in {0, 1, 2, 3} (including spectators 2, 3)!
    u1 = [Fraction(3, 5), Fraction(4, 5)]
    u2 = [Fraction(4, 5), Fraction(-3, 5)]
    p_u1 = to_q_matrix([[u1[0] * u1[0], u1[0] * u1[1]], [u1[1] * u1[0], u1[1] * u1[1]]])
    p_u2 = to_q_matrix([[u2[0] * u2[0], u2[0] * u2[1]], [u2[1] * u2[0], u2[1] * u2[1]]])

    # Eigenvalues of exp(L_c) = H_0 / H_1 on flag 0 are (2, 1/2), on flag 1 are (4, 1):
    # Physical ratio p_0(x)/p_1(x) vs q_0(y)/q_1(y) shifts charge by factor 2:
    # Branch K_swap maps flag 0 (u1 -> u1 of flag 1? Wait: exp(ell(x))*2 == exp(ell'(y))*4
    # when exp(ell(x))/exp(ell'(y)) = 2!), AND maps u2 (ratio 1/2) of flag 0 to u1 (ratio 2) of flag 0
    # when exp(ell(x))/exp(ell'(y)) = 4, etc.!
    # Let's build an explicit irreducible pooled algebra on flag_0 (2D) (+) flag_1 (1D) = C^3
    # where exp(L) = diag_u(2, 1/2) (+) (2) in the rotated basis (u1, u2, e3)!
    # Basis of C^3: b1 = (3/5, 4/5, 0), b2 = (4/5, -3/5, 0), b3 = (0, 0, 1).
    # Charge ratios exp(lambda): lambda_b1 = 2, lambda_b2 = 1/2, lambda_b3 = 2.
    # Notice b1 and b3 share eigenvalue exp(lambda) = 2 across DIFFERENT flags (0 and 1),
    # while b1 and b2 have DIFFERENT eigenvalues (2 and 1/2) within flag 0!
    b_vecs = [
        to_q_matrix([[Fraction(3, 5)], [Fraction(4, 5)], [Fraction(0)]]),
        to_q_matrix([[Fraction(4, 5)], [Fraction(-3, 5)], [Fraction(0)]]),
        to_q_matrix([[Fraction(0)], [Fraction(0)], [Fraction(1)]]),
    ]
    proj_b = [mat_mul(bv, mat_transpose(bv)) for bv in b_vecs]

    # Transitions among {b1, b2, b3} driven by neutral sectors with physical (0,1)-ratios:
    # Transition 1 -> 2 (ell/ell' = 1/4, so 2*(1/4) = 1/2), 2 -> 1 (ell/ell' = 4),
    # 1 <-> 3 (ell/ell' = 1). Make doubly-stochastic transition weights 1/2 so stationary
    # state on C^3 is unique!
    k_transitions = [
        # (from_idx, to_idx, exp_ell_minus_ell_prime)
        (0, 0, Fraction(1)),
        (0, 1, Fraction(1, 4)),
        (1, 0, Fraction(4)),
        (1, 2, Fraction(4)),
        (2, 1, Fraction(1, 4)),
        (2, 2, Fraction(1)),
    ]
    # Check each transition matrix K_{to <- from} = |b_to><b_from| obeys multiplicative
    # exponentiated Petz cocycle (40): exp(L_out) K exp(-L_in) == exp(ell(x) - ell'(y)) K!
    exp_l = mat_add(
        mat_scale(Fraction(2), proj_b[0]),
        mat_add(mat_scale(Fraction(1, 2), proj_b[1]), mat_scale(Fraction(2), proj_b[2])),
    )
    exp_neg_l = mat_inv(exp_l)
    for src_i, dst_i, ratio_shift in k_transitions:
        k_mat = mat_mul(b_vecs[dst_i], mat_transpose(b_vecs[src_i]))
        lhs_cocycle = mat_mul(exp_l, mat_mul(k_mat, exp_neg_l))
        rhs_cocycle = mat_scale(ratio_shift, k_mat)
        assert mat_eq(lhs_cocycle, rhs_cocycle), "Exponentiated Petz cocycle (40) failed!"

    # Test that ANY stationary operator Omega_h of the pooled channel + flag dephasing
    # MUST commute with exp_l (hence [H_{h,c}, L_c] = 0 for every h in {0, 1, 2, 3})!
    p_flag0 = to_q_matrix([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
    p_flag1 = to_q_matrix([[0, 0, 0], [0, 0, 0], [0, 0, 1]])

    # Build the 9x9 linear operator Z -> A_h(Z) - Z on M_3(Q) for distinct state weights!
    for h_state, w_edges in enumerate([
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 3), Fraction(2, 3), Fraction(2, 5), Fraction(3, 5), Fraction(1, 4), Fraction(3, 4)],
        [Fraction(3, 4), Fraction(1, 4), Fraction(1, 3), Fraction(2, 3), Fraction(3, 5), Fraction(2, 5)],
    ]):
        # Verify TP on each basis state:
        assert w_edges[0] + w_edges[1] == 1
        assert w_edges[2] + w_edges[3] == 1
        assert w_edges[4] + w_edges[5] == 1

        def apply_pooled(z_mat: list[list[Fraction]]) -> list[list[Fraction]]:
            raw = mat_zeros(3, 3)
            for e_idx, (src_i, dst_i, _) in enumerate(k_transitions):
                k_mat = mat_mul(b_vecs[dst_i], mat_transpose(b_vecs[src_i]))
                raw = mat_add(
                    raw,
                    mat_scale(w_edges[e_idx], mat_mul(k_mat, mat_mul(z_mat, mat_transpose(k_mat)))),
                )
            deph = mat_add(
                mat_mul(p_flag0, mat_mul(z_mat, p_flag0)),
                mat_mul(p_flag1, mat_mul(z_mat, p_flag1)),
            )
            return mat_scale(Fraction(1, 2), mat_add(raw, deph))

        # Solve (A_h - I)(Z) = 0 with Tr(Z) = 1 in 9 variables:
        basis_9 = []
        for r in range(3):
            for c in range(3):
                m0 = mat_zeros(3, 3)
                m0[r][c] = Fraction(1)
                basis_9.append(m0)

        rows_lin: list[list[Fraction]] = []
        rhs_lin: list[Fraction] = []
        for out_r in range(3):
            for out_c in range(3):
                eq_row = []
                for b_m in basis_9:
                    diff = mat_sub(apply_pooled(b_m), b_m)
                    eq_row.append(diff[out_r][out_c])
                rows_lin.append(eq_row)
                rhs_lin.append(Fraction(0))
        # Add trace = 1 constraint:
        rows_lin.append([mat_trace(b_m) for b_m in basis_9])
        rhs_lin.append(Fraction(1))

        # Normal equations / Gaussian elimination on 10x9 system (must have unique solution!):
        mt = mat_transpose(rows_lin)
        gram = mat_mul(mt, rows_lin)
        assert mat_det(gram) != 0, f"Stationary state not unique for h={h_state}!"
        sol_vec = mat_mul(mat_inv(gram), mat_mul(mt, [[v] for v in rhs_lin]))
        omega_h = mat_zeros(3, 3)
        for idx_b, b_m in enumerate(basis_9):
            omega_h = mat_add(omega_h, mat_scale(sol_vec[idx_b][0], b_m))

        assert mat_eq(apply_pooled(omega_h), omega_h)
        assert is_symmetric_spd(omega_h)
        # Verify [Omega_h, exp(L)] == 0 and block-diagonality across flags 0 and 1!
        assert mat_is_zero(mat_commutator(omega_h, exp_l)), f"[Omega_{h_state}, L] != 0!"
        assert mat_eq(
            omega_h,
            mat_add(mat_mul(p_flag0, mat_mul(omega_h, p_flag0)), mat_mul(p_flag1, mat_mul(omega_h, p_flag1))),
        )

    # Now verify unused external flag scalar extension & multiplicative character (42)-(43)
    # INCLUDING projection collisions from B_pi^aug -> B_pi!
    # External grades C_* = {0, 1, 2} in Z: flags 0 and 1 active, flag 2 UNUSED!
    h_star = {
        0: {0: Fraction(5, 12), 1: Fraction(1, 3), 2: Fraction(1, 4)},  # omitted row i = 0
        1: {0: Fraction(1, 3), 1: Fraction(1, 6), 2: Fraction(1, 2)},   # anchor row j = 1
        2: {0: Fraction(1, 4), 1: Fraction(1, 4), 2: Fraction(1, 2)},
        3: {0: Fraction(1, 5), 1: Fraction(2, 5), 2: Fraction(2, 5)},
    }
    for h_idx in range(4):
        assert sum(h_star[h_idx].values()) == Fraction(1)

    # Refined flags on retained rows {1, 2, 3} with augmented grades (g_ext, exp_lambda):
    # At g_ext = 0: two eigenspaces with exp_lambda = 2 (mass_1 = 1/6, so mass_0 = 2*(1/6) = 1/3)
    # and exp_lambda = 1/2 (mass_1 = 1/6, so mass_0 = (1/2)*(1/6) = 1/12; total mass_0 = 5/12 == h_star[0][0]!).
    # At g_ext = 1: one eigenspace with exp_lambda = 2 (mass_1 = 1/6, mass_0 = 1/3 == h_star[0][1]!).
    # At UNUSED g_ext = 2: scalar flag with exp_lambda = h_star[0][2] / h_star[1][2] = (1/4)/(1/2) = 1/2!
    h_tilde_1: dict[tuple[int, Fraction], Fraction] = {
        (0, Fraction(2)): Fraction(1, 6),
        (0, Fraction(1, 2)): Fraction(1, 6),
        (1, Fraction(2)): Fraction(1, 6),
        (2, h_star[0][2] / h_star[1][2]): h_star[1][2],
    }
    assert sum(h_tilde_1.values()) == Fraction(1)

    # Choose B_pi^aug WITH projection collisions onto external grades B_pi = {0, 1}:
    # BOTH (0, 3) and (0, 1/3) project to external shift 0!
    # BOTH (1, 2) and (1, 5) project to external shift 1!
    b_j_aug: dict[tuple[int, Fraction], Fraction] = {
        (0, Fraction(3)): Fraction(1, 5),
        (0, Fraction(1, 3)): Fraction(3, 10),
        (1, Fraction(2)): Fraction(1, 4),
        (1, Fraction(5)): Fraction(1, 4),
    }
    assert sum(b_j_aug.values()) == Fraction(1)

    # Convolve in augmented group (Z x Q_{>0}, (+, *)):
    r_j_aug: dict[tuple[int, Fraction], Fraction] = {}
    for (g1, e1), m1 in h_tilde_1.items():
        for (g2, e2), m2 in b_j_aug.items():
            key = (g1 + g2, e1 * e2)
            r_j_aug[key] = r_j_aug.get(key, Fraction(0)) + m1 * m2

    # Reconstruct omitted row 0 at each augmented atom by multiplying by e_lambda and normalizing:
    z_norm_0 = sum(elam * mass for (_, elam), mass in r_j_aug.items())
    r_0_ext: dict[int, Fraction] = {}
    for (g_tot, elam), mass in r_j_aug.items():
        r_0_ext[g_tot] = r_0_ext.get(g_tot, Fraction(0)) + (elam * mass) / z_norm_0

    # Compute b_0^{pi, ext} directly from (42)-(43) and verify exact convolution h_0^* * b_0^{pi, ext}!
    unnorm_b0_ext: dict[int, Fraction] = {}
    for (g_shift, elam), mass in b_j_aug.items():
        unnorm_b0_ext[g_shift] = unnorm_b0_ext.get(g_shift, Fraction(0)) + elam * mass
    tot_b0 = sum(unnorm_b0_ext.values())
    assert z_norm_0 == tot_b0, "Omitted-row normalization constant mismatch in (42)!"
    b_0_ext = {g_s: val / tot_b0 for g_s, val in unnorm_b0_ext.items()}
    assert set(b_0_ext.keys()) == {0, 1}
    assert sum(b_0_ext.values()) == Fraction(1)

    expected_r0_ext: dict[int, Fraction] = {}
    for g_c, mc in h_star[0].items():
        for g_b, mb in b_0_ext.items():
            expected_r0_ext[g_c + g_b] = expected_r0_ext.get(g_c + g_b, Fraction(0)) + mc * mb
    assert r_0_ext == expected_r0_ext, "Eq (42)-(43) exact omitted-row convolution failed!"

    # --- Part 4B: Full multi-pair Minkowski erosion & neutral/strict separation at n = 4 and n = 5 ---
    for n_hyp in (4, 5):
        pairs = list(itertools.combinations(range(n_hyp), 2))
        assert len(pairs) == (6 if n_hyp == 4 else 10)

        c_orig: set[Point2D] = {(0, 0), (1, 0)}
        h_orig: dict[int, dict[Point2D, Fraction]] = {
            h: {(0, 0): Fraction(1 + h, 3 + 2 * h), (1, 0): Fraction(2 + h, 3 + 2 * h)}
            for h in range(n_hyp)
        }
        s_pad: set[Point2D] = {(0, 0), (0, 1)}
        w_poly: dict[Point2D, Fraction] = {(0, 0): Fraction(2, 5), (0, 1): Fraction(3, 5)}

        b_centers = [
            {(0, 0), (1, 0)},
            {(0, 0), (0, 1)},
        ]
        nu_polys = [
            {(0, 0): Fraction(1, 2), (1, 0): Fraction(1, 2)},
            {(0, 0): Fraction(1, 3), (0, 1): Fraction(2, 3)},
        ]

        d_set = minkowski_sum(s_pad, minkowski_sum(b_centers[0], b_centers[1]))
        c_star = minkowski_sum(c_orig, d_set)

        h_star_n: dict[int, dict[Point2D, Fraction]] = {}
        for h in range(n_hyp):
            poly = poly_mul_q(h_orig[h], w_poly)
            for nu_p in nu_polys:
                poly = poly_mul_q(poly, nu_p)
            assert set(poly.keys()) == c_star
            assert sum(poly.values()) == Fraction(1)
            h_star_n[h] = poly

        # Overlapping non-disjoint pair shift supports B_pi across all 6 (or 10) pairs:
        b_pi_sets: dict[tuple[int, int], set[Point2D]] = {}
        b_pi_polys: dict[tuple[int, int], dict[int, dict[Point2D, Fraction]]] = {}
        c_pi_sets: dict[tuple[int, int], set[Point2D]] = {}
        for p_idx, pi in enumerate(pairs):
            if p_idx % 3 == 0:
                b_set = {(0, 0), (1, 0)}
            elif p_idx % 3 == 1:
                b_set = {(0, 0), (0, 1)}
            else:
                b_set = {(0, 0)}
            b_pi_sets[pi] = b_set
            c_pi_sets[pi] = minkowski_sum(c_star, b_set)
            b_pi_polys[pi] = {}
            for h in range(n_hyp):
                if len(b_set) == 1:
                    b_pi_polys[pi][h] = {(0, 0): Fraction(1)}
                else:
                    pts = sorted(b_set)
                    p0 = Fraction(1 + h + p_idx, 3 + h + p_idx)
                    b_pi_polys[pi][h] = {pts[0]: p0, pts[1]: Fraction(1) - p0}

        a_r: set[Point2D] = {(0, 0)}
        for pi in pairs:
            a_r = minkowski_sum(a_r, c_pi_sets[pi])

        b_total = minkowski_sum(d_set, a_r)

        # Verify exact convolution formula (46) for ALL h in [n]:
        for h in range(n_hyp):
            # Direct helper product: W (support C_*, mass h_star) x prod_pi R^pi (mass h_star * b_h^pi)
            h_fin_direct = h_star_n[h]
            for pi in pairs:
                r_pi_poly = poly_mul_q(h_star_n[h], b_pi_polys[pi][h])
                assert set(r_pi_poly.keys()) == c_pi_sets[pi]
                h_fin_direct = poly_mul_q(h_fin_direct, r_pi_poly)

            # Formula (46) b_h^fin:
            b_fin_h = w_poly
            for nu_p in nu_polys:
                b_fin_h = poly_mul_q(b_fin_h, nu_p)
            for pi in pairs:
                b_fin_h = poly_mul_q(b_fin_h, poly_mul_q(h_star_n[h], b_pi_polys[pi][h]))

            assert set(b_fin_h.keys()) == b_total, f"supp(b_h^fin) != B at n={n_hyp}, h={h}"
            assert sum(b_fin_h.values()) == Fraction(1), f"b_h^fin not normalized at n={n_hyp}, h={h}"
            assert poly_mul_q(h_orig[h], b_fin_h) == h_fin_direct, f"Eq (46) failed at n={n_hyp}, h={h}"
            assert set(h_fin_direct.keys()) == minkowski_sum(c_orig, b_total)

        # Construct a non-convex selected grade set U in Z^2 (with a hole!) such that U_fin is nonempty
        # and contains BOTH partially neutral sectors (neutral on 1 pair, non-neutral on all others!)
        # AND completely non-neutral sectors!
        phys_a: set[Point2D] = {(0, 0), (20, 0), (0, 20), (20, 20)}
        # Assign pair non-neutrality sets A_pi subset phys_a:
        # Make (0, 0) neutral ONLY on pair (0, 1) and non-neutral on ALL other pairs!
        # Make (20, 0) non-neutral on ALL pairs!
        # Make (0, 20) neutral on pairs (0, 1) and (2, 3), non-neutral on others!
        a_pi_nonneutral: dict[tuple[int, int], set[Point2D]] = {}
        for pi in pairs:
            if pi == (0, 1):
                a_pi_nonneutral[pi] = {(20, 0), (20, 20)}
            elif pi == (2, 3):
                a_pi_nonneutral[pi] = {(0, 0), (20, 0), (20, 20)}
            else:
                a_pi_nonneutral[pi] = {(0, 0), (20, 0), (0, 20), (20, 20)}

        # Selected set U contains shells around (0,0)+C+B, (20,0)+C+B, (0,20)+C+B,
        # EXCLUDING (20,20) (an invalid sector hole) to test zero leakage from invalid sectors!
        cb_supp = minkowski_sum(c_orig, b_total)
        target_fin_grades = [
            (0, 0),
            (1, 0),
            (20, 0),
            (21, 0),
            (0, 20),
        ]
        u_selected: set[Point2D] = set()
        for tg in target_fin_grades:
            for s_b in b_total:
                u_selected.add((tg[0] - s_b[0], tg[1] - s_b[1]))

        # Verify composed Minkowski erosion identity (line 772):
        u_0 = minkowski_erosion(u_selected, s_pad)
        u_star = minkowski_erosion(u_0, minkowski_sum(b_centers[0], b_centers[1]))
        assert u_star == minkowski_erosion(u_selected, d_set)
        u_fin = minkowski_erosion(u_star, a_r)
        u_fin_direct = minkowski_erosion(u_selected, b_total)
        assert u_fin == u_fin_direct, f"Erosion composition failed at n={n_hyp}!"
        for tg in target_fin_grades:
            assert tg in u_fin

        # Precompute helper sum supports for fast slice checks:
        other_ar: dict[tuple[int, int], set[Point2D]] = {}
        for pi in pairs:
            acc_o: set[Point2D] = {(0, 0)}
            for rho in pairs:
                if rho != pi:
                    acc_o = minkowski_sum(acc_o, c_pi_sets[rho])
            other_ar[pi] = acc_o

        total_helper_supp = minkowski_sum(a_r, c_star)
        assert total_helper_supp == minkowski_sum(c_orig, b_total)

        neutral_count = 0
        strict_count = 0
        for t_fin in sorted(u_fin):
            # Participating physical grades in (45):
            part_a = {
                a for a in phys_a
                if (t_fin[0] - a[0], t_fin[1] - a[1]) in total_helper_supp
            }
            if not part_a:
                continue

            neutral_pairs = [pi for pi in pairs if part_a.isdisjoint(a_pi_nonneutral[pi])]
            if neutral_pairs:
                neutral_count += 1
                pi0 = neutral_pairs[0]
                # Check EVERY fixed spectator choice (sum_{rho != pi0} c_rho, g in C_*):
                for sum_other in other_ar[pi0]:
                    for g_w in c_star:
                        t_pi0 = (
                            t_fin[0] - g_w[0] - sum_other[0],
                            t_fin[1] - g_w[1] - sum_other[1],
                        )
                        # Must satisfy (44): T_{pi0} in U_* (-) B_{pi0} AND factorwise pi0-neutral wrt C_{pi0}!
                        for b_s in b_pi_sets[pi0]:
                            shifted = (t_pi0[0] - b_s[0], t_pi0[1] - b_s[1])
                            assert shifted in u_star, "Neutral slice leaked outside U_*!"
                            # Also check slice shifted is factorwise pi0-neutral wrt C_*:
                            slice_a = {
                                a for a in phys_a
                                if (shifted[0] - a[0], shifted[1] - a[1]) in c_star
                            }
                            assert slice_a.isdisjoint(a_pi_nonneutral[pi0]), "Non-neutral leak into V_pi!"
            else:
                strict_count += 1
                # Non-neutral on EVERY pair: check every pair pi (including corner active sets |L_m| = 2)
                # has at least one valid slice T - g_r in U_* with pi-nonneutral physical participation!
                for pi in pairs:
                    found_strict_slice = False
                    for g_r in a_r:
                        t_old = (t_fin[0] - g_r[0], t_fin[1] - g_r[1])
                        assert t_old in u_star
                        old_part = {
                            a for a in phys_a
                            if (t_old[0] - a[0], t_old[1] - a[1]) in c_star
                        }
                        if not old_part.isdisjoint(a_pi_nonneutral[pi]):
                            found_strict_slice = True
                            break
                    assert found_strict_slice, f"Missing strict slice at n={n_hyp}, T={t_fin}, pi={pi}"

        assert neutral_count >= 2 and strict_count >= 1


# ============================================================================
# Seam 5: §8.2 Singular Quantum Catalysts: Schur Shorting, Nerve & Preorder (k = 5)
# ============================================================================

def rref_row_space(rows: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    """Exact rational reduced row echelon basis for a subspace of Q^dim."""
    work = [[Fraction(x) for x in r] for r in rows if any(x != 0 for x in r)]
    if not work:
        return []
    piv_col = 0
    m = len(work)
    r_idx = 0
    while r_idx < m and piv_col < dim:
        piv = None
        for cand in range(r_idx, m):
            if work[cand][piv_col] != 0:
                piv = cand
                break
        if piv is None:
            piv_col += 1
            continue
        work[r_idx], work[piv] = work[piv], work[r_idx]
        inv_p = Fraction(1) / work[r_idx][piv_col]
        work[r_idx] = [v * inv_p for v in work[r_idx]]
        for other in range(m):
            if other != r_idx and work[other][piv_col] != 0:
                fac = work[other][piv_col]
                work[other] = [work[other][c] - fac * work[r_idx][c] for c in range(dim)]
        r_idx += 1
        piv_col += 1
    return work[:r_idx]


def nullspace_basis(a: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    """Exact rational basis for ker(A) in Q^dim."""
    rref = rref_row_space(a, dim)
    pivots = []
    for row in rref:
        for c in range(dim):
            if row[c] != 0:
                pivots.append(c)
                break
    piv_set = set(pivots)
    free_cols = [c for c in range(dim) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * dim
        vec[fc] = Fraction(1)
        for r_i, pc in enumerate(pivots):
            vec[pc] = -rref[r_i][fc]
        basis.append(vec)
    return basis


def subspace_intersection(b1: list[list[Fraction]], b2: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    """Exact intersection of two subspaces given by row bases via orthogonal-complement De Morgan:
    (U cap W) = (U^perp + W^perp)^perp."""
    perp1 = nullspace_basis(b1, dim)
    perp2 = nullspace_basis(b2, dim)
    return nullspace_basis(perp1 + perp2, dim)


def subspace_is_subset(b_sub: list[list[Fraction]], b_sup: list[list[Fraction]], dim: int) -> bool:
    if not b_sub:
        return True
    merged = rref_row_space(b_sup + b_sub, dim)
    sup_rref = rref_row_space(b_sup, dim)
    return len(merged) == len(sup_rref)


def gram_schmidt_unnormalized(basis: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact rational orthogonal (unnormalized) basis v_1,..,v_r of span(basis)."""
    ortho: list[list[Fraction]] = []
    for raw in basis:
        v = list(raw)
        for u in ortho:
            num = sum(v[k] * u[k] for k in range(len(v)))
            den = sum(u[k] * u[k] for k in range(len(u)))
            fac = num / den
            v = [v[k] - fac * u[k] for k in range(len(v))]
        if any(x != 0 for x in v):
            ortho.append(v)
    return ortho


def operator_short_to_subspace(
    tau: list[list[Fraction]],
    v_basis: list[list[Fraction]],
    s_basis: list[list[Fraction]],
) -> list[list[Fraction]]:
    """Exact rational Anderson-Trapp operator short [tau]_{V_L} without square roots!
    Change coordinates on S_i = V_L (+) W_i using unnormalized rational orthogonal bases
    B_V (d x r_V) and B_W (d x r_W): since B_V^T B_W = 0, any PSD X supported in V_L has
    X = B_V X_0 B_V^T, and tau|_{S_i} in [B_V, B_W] coordinates has blocks
    A_tilde = G_V^{-1} (B_V^T tau B_V) G_V^{-1}, etc., giving the exact rational formula:
      [tau]_V = B_V ( G_V^{-1} [ M_{VV} - M_{VW} M_{WW}^{-1} M_{WV} ] G_V^{-1} ) B_V^T
    where G_V = B_V^T B_V and M_{XY} = B_X^T tau B_Y!
    """
    dim = len(tau)
    ov = gram_schmidt_unnormalized(v_basis)
    assert len(ov) > 0
    # Extend ov to an orthogonal basis of S_i:
    os_all = gram_schmidt_unnormalized(ov + s_basis)
    ow = os_all[len(ov):]

    bv = mat_transpose(ov)  # dim x r_v
    gv_inv = mat_inv(mat_mul(mat_transpose(bv), bv))
    mvv = mat_mul(mat_transpose(bv), mat_mul(tau, bv))

    if not ow:
        core = mat_mul(gv_inv, mat_mul(mvv, gv_inv))
        return mat_mul(bv, mat_mul(core, mat_transpose(bv)))

    bw = mat_transpose(ow)  # dim x r_w
    mvw = mat_mul(mat_transpose(bv), mat_mul(tau, bw))
    mwv = mat_transpose(mvw)
    mww = mat_mul(mat_transpose(bw), mat_mul(tau, bw))
    schur = mat_sub(mvv, mat_mul(mvw, mat_mul(mat_inv(mww), mwv)))
    assert is_symmetric_spd(schur), "Schur complement on V_L not SPD!"
    core = mat_mul(gv_inv, mat_mul(schur, gv_inv))
    return mat_mul(bv, mat_mul(core, mat_transpose(bv)))


def test_section8_singular_nerve_and_preorder() -> None:
    # Hilbert space H = C^3 x C^2 = C^6, k = 5 singular density matrices (tau_0,..,tau_4):
    # In C^3, pick three symmetric 60-degree NON-ORTHOGONAL vectors whose pairwise
    # 2D spans have normals (1,-1,-1), (-1,1,-1), (-1,-1,1), so ALL THREE support
    # projectors P_{S_0}, P_{S_1}, P_{S_2} fail to commute pairwise!
    #   v1 = (1, 1, 0), v2 = (1, 0, 1), v3 = (0, 1, 1)  [det = -2 != 0].
    # Define 5 subspaces of C^6 = C^3 x C^2 combining ALL geometric obstructions:
    #   S_0 = span(v1, v2) x C^2  [4D, non-orthogonal plane x C^2]
    #   S_1 = span(v1, v3) x C^2  [4D, S_0 cap S_1 = span(v1) x C^2 (2D)]
    #   S_2 = span(v2, v3) x C^2  [4D, S_0 cap S_2 = span(v2) x C^2, S_1 cap S_2 = span(v3) x C^2,
    #                              AND triple intersection S_0 cap S_1 cap S_2 = {0}!]
    #   S_3 = span(v1) x C^2      [2D, nested strictly inside S_0 and S_1, disjoint from S_2!]
    #   S_4 = span(v1) x span(e1) [1D, nested strictly inside S_3, sharing the EXACT SAME
    #                              unique maximal face (0,1,3,4) as S_3 so maximal faces ALONE
    #                              fail to distinguish supp(tau_3) vs supp(tau_4)!]
    v1 = to_q_matrix([[1], [1], [0]])
    v2 = to_q_matrix([[1], [0], [1]])
    v3 = to_q_matrix([[0], [1], [1]])

    def rank1_normed(v: list[list[Fraction]]) -> list[list[Fraction]]:
        vv = mat_mul(v, mat_transpose(v))
        return mat_scale(Fraction(1) / mat_trace(vv), vv)

    r1, r2, r3 = rank1_normed(v1), rank1_normed(v2), rank1_normed(v3)
    r12 = rank1_normed(mat_add(v1, v2))
    r13 = rank1_normed(mat_add(v1, v3))
    r23 = rank1_normed(mat_add(v2, v3))

    m_3d = [
        mat_add(mat_scale(Fraction(1, 3), r1), mat_add(mat_scale(Fraction(1, 3), r2), mat_scale(Fraction(1, 3), r12))),
        mat_add(mat_scale(Fraction(1, 3), r1), mat_add(mat_scale(Fraction(1, 3), r3), mat_scale(Fraction(1, 3), r13))),
        mat_add(mat_scale(Fraction(1, 3), r2), mat_add(mat_scale(Fraction(1, 3), r3), mat_scale(Fraction(1, 3), r23))),
        r1,
        r1,
    ]
    for mi in m_3d:
        assert mat_trace(mi) == Fraction(1)

    sigmas_2d = [
        to_q_matrix([[Fraction(3, 4), Fraction(1, 5)], [Fraction(1, 5), Fraction(1, 4)]]),
        to_q_matrix([[Fraction(1, 3), Fraction(-1, 4)], [Fraction(-1, 4), Fraction(2, 3)]]),
        to_q_matrix([[Fraction(3, 5), Fraction(3, 10)], [Fraction(3, 10), Fraction(2, 5)]]),
        to_q_matrix([[Fraction(1, 2), Fraction(1, 6)], [Fraction(1, 6), Fraction(1, 2)]]),
        to_q_matrix([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]),  # rank-1 on span(e1)!
    ]
    for sg in sigmas_2d[:4]:
        assert is_symmetric_spd(sg) and mat_trace(sg) == Fraction(1)
    assert mat_trace(sigmas_2d[4]) == Fraction(1)
    assert not mat_is_zero(mat_commutator(sigmas_2d[0], sigmas_2d[1]))
    assert not mat_is_zero(mat_commutator(sigmas_2d[1], sigmas_2d[2]))

    taus = [mat_kron(m_3d[i], sigmas_2d[i]) for i in range(5)]
    for i in range(5):
        assert mat_trace(taus[i]) == Fraction(1)
    # Confirm non-commutativity of the singular density matrices themselves:
    assert not mat_is_zero(mat_commutator(taus[0], taus[1]))
    assert not mat_is_zero(mat_commutator(taus[0], taus[2]))
    assert not mat_is_zero(mat_commutator(taus[1], taus[2]))

    # Strictly positive normalized 5x2 physical tables P and Q = K_phys(P) with rational square-root Kraus:
    p_phys = [
        [Fraction(1, 5), Fraction(4, 5)],
        [Fraction(2, 5), Fraction(3, 5)],
        [Fraction(3, 7), Fraction(4, 7)],
        [Fraction(3, 4), Fraction(1, 4)],
        [Fraction(1, 3), Fraction(2, 3)],
    ]
    # Rational Kraus amplitudes c_{y|x,nu} with sum_{y,nu} c^2 == 1:
    c_amp = {
        (0, 0, 0): Fraction(3, 5),
        (0, 0, 1): Fraction(12, 25),
        (1, 0, 0): Fraction(16, 25),
        (1, 0, 1): Fraction(0),
        (0, 1, 0): Fraction(16, 25),
        (0, 1, 1): Fraction(0),
        (1, 1, 0): Fraction(3, 5),
        (1, 1, 1): Fraction(12, 25),
    }
    w_phys = [
        [sum(c_amp[(y, x, nu)] ** 2 for nu in (0, 1)) for x in (0, 1)]
        for y in (0, 1)
    ]
    assert w_phys[0][0] + w_phys[1][0] == Fraction(1)
    assert w_phys[0][1] + w_phys[1][1] == Fraction(1)
    q_phys = [
        [sum(w_phys[y][x] * p_phys[i][x] for x in (0, 1)) for y in (0, 1)]
        for i in range(5)
    ]

    kraus_6d = {
        (y, x, nu): mat_scale(c_amp[(y, x, nu)], mat_eye(6))
        for y in (0, 1) for x in (0, 1) for nu in (0, 1)
    }

    # Compute exact support subspaces S_i = ran(tau_i) <= Q^6:
    supp_bases = [rref_row_space(taus[i], 6) for i in range(5)]
    assert [len(b) for b in supp_bases] == [4, 4, 4, 2, 1]

    # Confirm non-commutativity of orthogonal projections onto S_0, S_1, S_2!
    def ortho_projector(basis: list[list[Fraction]]) -> list[list[Fraction]]:
        ob = gram_schmidt_unnormalized(basis)
        proj = mat_zeros(6, 6)
        for u in ob:
            col = [[x] for x in u]
            den = sum(x * x for x in u)
            proj = mat_add(proj, mat_scale(Fraction(1) / den, mat_mul(col, mat_transpose(col))))
        return proj

    p_s0 = ortho_projector(supp_bases[0])
    p_s1 = ortho_projector(supp_bases[1])
    p_s2 = ortho_projector(supp_bases[2])
    assert not mat_is_zero(mat_commutator(p_s0, p_s1)), "Support projectors unexpectedly commuted!"
    assert not mat_is_zero(mat_commutator(p_s1, p_s2)), "Support projectors unexpectedly commuted!"
    assert not mat_is_zero(mat_commutator(p_s0, p_s2)), "Support projectors unexpectedly commuted!"

    # Compute exact quantum support-intersection nerve N(tau) across all 31 nonempty subsets L <= [5]:
    nerve_tau: set[tuple[int, ...]] = set()
    inter_bases: dict[tuple[int, ...], list[list[Fraction]]] = {}
    for r_sz in range(1, 6):
        for face in itertools.combinations(range(5), r_sz):
            cur = supp_bases[face[0]]
            for idx in face[1:]:
                cur = subspace_intersection(cur, supp_bases[idx], 6)
            if len(cur) > 0:
                nerve_tau.add(face)
                inter_bases[face] = cur

    # Verify triple intersection S_0 cap S_1 cap S_2 == {0} while all three pairs != {0}!
    assert (0, 1) in nerve_tau and (0, 2) in nerve_tau and (1, 2) in nerve_tau
    assert (0, 1, 2) not in nerve_tau

    # Compute exact quantum 5x5 support-inclusion preorder matrix:
    preorder_tau = [
        [subspace_is_subset(supp_bases[i], supp_bases[j], 6) for j in range(5)]
        for i in range(5)
    ]
    # Verify expected geometric inclusions: S_4 < S_3 < S_0, S_1, and disjoint from S_2:
    assert preorder_tau[4][3] and not preorder_tau[3][4]
    assert preorder_tau[3][0] and preorder_tau[3][1] and not preorder_tau[3][2]
    assert preorder_tau[4][0] and preorder_tau[4][1] and not preorder_tau[4][2]

    # For EVERY nerve face L in N(tau), compute the Anderson-Trapp Schur-complement short
    # B_{i, L} = [tau_i]_{V_L} for all i in L, verify:
    #   (1) 0 <= B_{i, L} <= tau_i (exact principal-minor PSD check!),
    #   (2) supp(B_{i, L}) == V_L (faithful on V_L!),
    #   (3) exact catalytic output eq sum_{x,nu} p_i(x) K B_{i,L} K^* == q_i(y) B_{i,L}!
    face_classical_helpers: dict[tuple[int, ...], dict[int, list[Fraction]]] = {}
    for face in sorted(nerve_tau):
        vl = inter_bases[face]
        for i in face:
            bi = operator_short_to_subspace(taus[i], vl, supp_bases[i])
            assert len(rref_row_space(bi, 6)) == len(vl), "Shorted state not faithful on V_L!"
            diff_tau_bi = mat_sub(taus[i], bi)
            assert is_symmetric_psd_via_pivots(diff_tau_bi), "Shorted state exceeded tau_i!"
            for y in (0, 1):
                lhs = mat_zeros(6, 6)
                for x in (0, 1):
                    for nu in (0, 1):
                        kop = kraus_6d[(y, x, nu)]
                        lhs = mat_add(lhs, mat_scale(p_phys[i][x], mat_mul(kop, mat_mul(bi, mat_transpose(kop)))))
                assert mat_eq(lhs, mat_scale(q_phys[i][y], bi)), f"Shorted eq failed on face {face}, i={i}"

        # Faithful 2-letter classical helper R_{i, L} on face L (with converter W_phys x I_2):
        face_classical_helpers[face] = {
            i: [Fraction(1 + i, 5 + 2 * i), Fraction(4 + i, 5 + 2 * i)]
            for i in face
        }

    # Also prove line 786 explicitly: construct a 3x3 raw TNI/partial-erasure witness on V_L <= S_i
    # where naive orthogonal compression P_V tau P_V FAILS the exact output equation while the
    # Schur-complement short [tau]_V SUCCEEDS!
    tau_3 = to_q_matrix([
        [Fraction(1, 2), Fraction(0), Fraction(1, 4)],
        [Fraction(0), Fraction(1, 4), Fraction(0)],
        [Fraction(1, 4), Fraction(0), Fraction(1, 4)],
    ])
    assert is_symmetric_spd(tau_3) and mat_trace(tau_3) == Fraction(1)
    v_2d = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)]]
    s_3d = rref_row_space(tau_3, 3)
    short_3 = operator_short_to_subspace(tau_3, v_2d, s_3d)
    p_v2 = to_q_matrix([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
    naive_3 = mat_mul(p_v2, mat_mul(tau_3, p_v2))
    assert not mat_eq(short_3, naive_3)  # short_3 = diag(1/4, 1/4, 0) != diag(1/2, 1/4, 0)!
    # Swap-rotation on V_2d preserves short_3 = (1/4)*I_2 (+) 0, whereas it FAILS on naive_3!
    k_swap = to_q_matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]])
    assert mat_eq(mat_mul(k_swap, mat_mul(short_3, mat_transpose(k_swap))), short_3)
    assert not mat_eq(mat_mul(k_swap, mat_mul(naive_3, mat_transpose(k_swap))), naive_3)

    # Now assemble the §8.2 tagged disjoint-union classical catalyst over:
    #   tags = maximal_faces(N(tau)) U { principal_upset(i) : i in [5] }
    maximal_faces = [
        f for f in sorted(nerve_tau)
        if not any(set(f) < set(f2) for f2 in nerve_tau)
    ]
    assert set(maximal_faces) == {(0, 1, 3, 4), (0, 2), (1, 2)}

    principal_upsets = [
        tuple(j for j in range(5) if preorder_tau[i][j])
        for i in range(5)
    ]
    for up in principal_upsets:
        assert up in nerve_tau

    def build_tagged_helper_and_test(chosen_tags: list[tuple[int, ...]]) -> tuple[set[tuple[int, ...]], list[list[bool]]]:
        # Disjoint alphabet: pairs (tag_idx, inner_letter in {0, 1})
        alphabet = [(t_idx, l_in) for t_idx in range(len(chosen_tags)) for l_in in (0, 1)]
        r_glob: list[list[Fraction]] = []
        for i in range(5):
            active_t = [t_idx for t_idx, tag in enumerate(chosen_tags) if i in tag]
            assert len(active_t) > 0
            # Distinct positive weights lambda_{i, tag} summing to 1:
            denom_w = sum(t_idx + 1 for t_idx in active_t)
            lambdas = {t_idx: Fraction(t_idx + 1, denom_w) for t_idx in active_t}
            row_i: list[Fraction] = []
            for t_idx, l_in in alphabet:
                if t_idx in lambdas:
                    tag = chosen_tags[t_idx]
                    row_i.append(lambdas[t_idx] * face_classical_helpers[tag][i][l_in])
                else:
                    row_i.append(Fraction(0))
            assert sum(row_i) == Fraction(1)
            r_glob.append(row_i)

        # Verify exact stochastic product-return converter P_i x R_i -> Q_i x R_i:
        for x in (0, 1):
            for a_in in range(len(alphabet)):
                col_sum = Fraction(0)
                t_in, l_in = alphabet[a_in]
                for y in (0, 1):
                    for a_out in range(len(alphabet)):
                        t_out, l_out = alphabet[a_out]
                        k_val = w_phys[y][x] if (t_in == t_out and l_in == l_out) else Fraction(0)
                        col_sum += k_val
                assert col_sum == Fraction(1), "Tagged converter not stochastic!"

        for i in range(5):
            for y in (0, 1):
                for a_out in range(len(alphabet)):
                    t_out, l_out = alphabet[a_out]
                    lhs_val = Fraction(0)
                    for x in (0, 1):
                        for a_in in range(len(alphabet)):
                            t_in, l_in = alphabet[a_in]
                            if t_in == t_out and l_in == l_out:
                                lhs_val += w_phys[y][x] * p_phys[i][x] * r_glob[i][a_in]
                    rhs_val = q_phys[i][y] * r_glob[i][a_out]
                    assert lhs_val == rhs_val, f"Exact product return failed for state {i}!"

        # Compute classical nerve and classical support-inclusion preorder:
        class_supps = [{a_idx for a_idx, val in enumerate(r_glob[i]) if val > 0} for i in range(5)]
        nerve_r: set[tuple[int, ...]] = set()
        for r_sz in range(1, 6):
            for sub in itertools.combinations(range(5), r_sz):
                common = set(class_supps[sub[0]])
                for idx in sub[1:]:
                    common &= class_supps[idx]
                if common:
                    nerve_r.add(sub)
        preorder_r = [
            [class_supps[i].issubset(class_supps[j]) for j in range(5)]
            for i in range(5)
        ]
        return nerve_r, preorder_r

    # 1. Full §8.2 tag family (maximal faces + principal upsets): BOTH nerve and preorder match!
    full_tags = sorted(set(maximal_faces) | set(principal_upsets))
    nerve_full, preorder_full = build_tagged_helper_and_test(full_tags)
    assert nerve_full == nerve_tau, "Theorem 2 nerve preservation failed!"
    assert preorder_full == preorder_tau, "Theorem 2 support-inclusion preorder preservation failed!"

    # 2. Strict double-necessity check:
    #    - Maximal faces ALONE preserve nerve, but FAIL preorder (falsely equate supp(R_3) == supp(R_4))!
    #    - Principal upsets ALONE preserve preorder, but FAIL nerve (miss pairwise faces (0, 2) and (1, 2))!
    nerve_max_only, preorder_max_only = build_tagged_helper_and_test(maximal_faces)
    assert nerve_max_only == nerve_tau
    assert preorder_max_only != preorder_tau, "Maximal faces alone unexpectedly preserved preorder!"

    nerve_upsets_only, preorder_upsets_only = build_tagged_helper_and_test(sorted(set(principal_upsets)))
    assert preorder_upsets_only == preorder_tau
    assert nerve_upsets_only != nerve_tau, "Principal upsets alone unexpectedly captured full nerve!"


def main() -> int:
    self_path = Path(__file__).resolve()
    ast_stats = verify_zero_float_ast(self_path)
    print(f"[PASS] Seam 0 (AST zero-float & stdlib-only purity): {ast_stats}")

    test_section3_and_section4_seams()
    print("[PASS] Seam 1 (Sec 3.3 synchronized tangency-guard grids & Sec 4.3 Bernstein logistic quotient)")

    test_section5_noncommuting_harmonic_and_metric_splitting()
    print("[PASS] Seam 2 (Sec 5 noncommuting k=6 3x3 & 4x4 free word extraction, metric splitting & eq (29))")

    test_section6_newton_hull_and_cyclic_absorption()
    print("[PASS] Seam 3 (Sec 6 Newton hull under sign cancellations & k=5 simultaneous cyclic absorption)")

    test_section7_pooled_algebra_and_multipair_induction()
    print("[PASS] Seam 4 (Sec 7 pooled Petz cocycle, unused flags, e^lambda convolution & n=4,5 erosion)")

    test_section8_singular_nerve_and_preorder()
    print("[PASS] Seam 5 (Sec 8.2 noncommuting non-orthogonal k=5 Schur shorting, nerve & preorder)")

    print("ALL CLEAN-ROOM ZERO-FLOAT ADVERSARIAL STRESS TESTS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

