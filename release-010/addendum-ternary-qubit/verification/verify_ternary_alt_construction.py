"""Replay exact identities and selected Choi and interpolation checks."""

from math import factorial
from itertools import combinations

import sympy as sp


Q = sp.Rational
I = sp.I
PAULI = (
    sp.eye(2),
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -I], [I, 0]]),
    sp.diag(1, -1),
)
BETA = Q(20, 101)
S = Q(99, 101)
KAPPA = Q(1, 4096)
DELTA_MAX = Q(1, 390)
R = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 0]])
SWAP = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]])
B = sp.Matrix([
    [0, -Q(65007, 40400), -Q(6459, 1100), 0],
    [0, -Q(9, 20), -Q(303, 880), 0],
    [0, Q(297, 505), Q(9, 20), 0],
    [0, 0, 0, 0],
])
J = sp.Matrix([
    [0, 0, BETA / S, 0],
    [0, 0, -1 / S, 0],
    [BETA / S, 1 / S, 0, 0],
    [0, 0, 0, 0],
])
B_PRIME = sp.Matrix([
    [Q(7, 20), -Q(707, 400), -Q(303, 50), 0],
    [Q(16, 101), -Q(4, 5), -Q(123, 80), 0],
    [-Q(12, 101), Q(3, 5), Q(9, 20), 0],
    [0, 0, 0, 0],
])
L = sp.Matrix([[1, -BETA, 0, 0], [-BETA, 1, 0, 0],
               [0, 0, S, 0], [0, 0, 0, S]])
A_RATE = 4 / (5 * S)
G_RATE = 3 * (1 + 1 / S**2) / 10
D_RATE = 3 * (1 / S**2 - 1) / 10
RESET_BLOCH = sp.Matrix([-BETA, -3 * BETA / (4 * S), 0])
K = sp.diag(0, -R)
E = sp.diag(0, -D_RATE * SWAP)
G = A_RATE * (sp.Matrix([1, *RESET_BLOCH]) * sp.eye(4)[0, :] - sp.eye(4))
G += G_RATE * K + E
INPUT_K = (Q(1, 64), -Q(1, 64), 0)
INPUT_J = (Q(1, 6), Q(1, 6), -Q(1, 3))


def matrix_from_pauli(v):
    return sum((vi * p / 2 for vi, p in zip(v, PAULI)), sp.zeros(2))


def choi_from_units(matrix):
    """Build Choi blocks by explicitly applying the map to matrix units."""
    choi = sp.zeros(4)
    for a in range(2):
        for b in range(2):
            unit = sp.zeros(2)
            unit[a, b] = 1
            coordinates = sp.Matrix([sp.trace(p * unit) for p in PAULI])
            choi[2*a:2*a+2, 2*b:2*b+2] = matrix_from_pauli(matrix * coordinates)
    return choi


def transform_from_operator(operator):
    columns = []
    for pauli in PAULI:
        mapped = (operator * pauli + pauli * operator.H) / 2
        columns.append(sp.Matrix([sp.trace(p * mapped) for p in PAULI]))
    return sp.Matrix.hstack(*columns)


def positive_definite(matrix):
    assert matrix == matrix.H
    return all(sp.expand(matrix[:j, :j].det()) > 0
               for j in range(1, matrix.rows + 1))


def check_equal(left, right):
    assert (left - right).applyfunc(sp.cancel) == sp.zeros(*left.shape)


def model(t, delta):
    polynomial = 1 + Q(6, 5) * t + t**2
    c = 1 / (t * polynomial)
    h = (Q(7, 20) - Q(3, 4) * t) / polynomial
    n_prime = sp.Matrix([polynomial, BETA * t * (t + Q(3, 5)), 4 * BETA * t / 5, 0])
    n = L * n_prime
    state = n / n[0]
    row = (Q(1, 3) + delta * (32 * t + c),
           Q(1, 3) + delta * (-32 * t + c),
           Q(1, 3) - 2 * delta * c)
    return n_prime, state, row, c, h


def branch(x, sign, delta):
    total = sp.eye(4) + delta**2 * G + delta * INPUT_K[x] * K
    return total / 2 + sign * KAPPA * (delta**2 * B + delta * INPUT_J[x] * J)


def chosen_delta(m):
    denominator = 8 * m + 2
    distance_inverse = (22000 * denominator**8)**7 * 7 * factorial(6) * 4**6
    remainder = Q(26, 6) * (390 * m)**3
    return min(DELTA_MAX, KAPPA / (2 * remainder * distance_inverse))


def feature_row(t):
    _, _, _, c, h = model(t, DELTA_MAX)
    return (1, t, t**2, c, t*c, c**2, h)


def symbolic_checks():
    t, delta = sp.symbols("t delta", real=True)
    n_prime, state, row, c, h = model(t, delta)
    f = 1 + Q(6, 5) * t + t**2
    numerator = Q(7, 20) * t - Q(3, 4) * t**2
    d = 5 * t * f
    assert BETA**2 + S**2 == 1
    check_equal(B, L * B_PRIME * L.inv())
    check_equal(J, L * sp.diag(0, R) * L.inv())
    check_equal(B_PRIME * n_prime,
                sp.Matrix([Q(7, 20) - Q(3, 4)*t, (16-15*t)/101, -Q(12, 101), 0]))
    check_equal((t*f)*B_PRIME*n_prime, numerator*n_prime - sp.diag(0, R)*n_prime)
    check_equal((G + t*K) * state, sp.zeros(4, 1))
    check_equal((B + c*J) * state, h*state)
    assert sp.cancel(sum(row) - 1) == 0
    for x in range(3):
        assert (branch(x, 1, delta) + branch(x, -1, delta))[0, :] == sp.eye(4)[0, :]
    for sign in (-1, 1):
        product = sum((p * branch(x, sign, delta) * state for x, p in enumerate(row)),
                      sp.zeros(4, 1))
        check_equal(product, (Q(1, 2) + sign*KAPPA*delta**2*h)*state)
    for z in [(-3+4*I)/5, (-3-4*I)/5]:
        assert sp.expand(f.subs(t, z)) == 0
        assert sp.expand(numerator.subs(t, z) - (5*z+3)/4) == 0
    assert numerator.subs(t, 0) == 0
    polys = [sp.Poly(sp.cancel(4*d**2*x), t, domain=sp.ZZ)
             for x in [1, t, t**2, c, t*c, c**2, h]]
    assert max(p.degree() for p in polys) == 8
    assert sp.Matrix([[p.nth(j) for p in polys] for j in range(9)]).rank() == 7


def positivity_checks():
    vk = I*PAULI[3]/2
    vj = (BETA*PAULI[2] - I*PAULI[3])/(2*S)
    check_equal(K, transform_from_operator(vk))
    check_equal(J, transform_from_operator(vj))
    assert sp.trace(vk.H * vk) == Q(1, 2)
    assert sp.expand(sp.trace(vj.H * vj)) == (1+BETA**2)/(2*S**2) < 1
    assert Q(4, 5) < A_RATE < 1
    assert 0 < G_RATE < 1
    assert BETA * (1+3/(4*S)) < Q(1, 2)
    assert 0 < D_RATE < Q(1, 12)
    assert sum(abs(x) for x in B) / 2 == Q(129339, 27775) < 5
    assert Q(1, 128) + Q(1, 780) + Q(1, 12288) < Q(1, 64)
    assert Q(1, 512) + Q(1, 24) + Q(5, 4096) < Q(1, 20)
    for delta in (DELTA_MAX, Q(1, 1170), chosen_delta(1), chosen_delta(3)):
        for x in range(3):
            for sign in (-1, 1):
                choi = choi_from_units(branch(x, sign, delta))
                assert positive_definite(choi - delta**2 * sp.eye(4) / 20)
    for m in (1, 3):
        delta = chosen_delta(m)
        k = 8*m + 1
        for i in range(1, k+1):
            t = 1 + Q(i, k+1)
            _, state, row, _, h = model(t, delta)
            density = matrix_from_pauli(state)
            assert sp.trace(density) == 1 and positive_definite(density)
            assert sum(row) == 1 and min(row) >= Q(1, 6)
            plus = Q(1, 2) + KAPPA*delta**2*h
            assert 0 < plus < 1
            for sign in (-1, 1):
                returned = sum((p * branch(x, sign, delta) * state for x, p in enumerate(row)),
                               sp.zeros(4, 1))
                assert returned == (Q(1, 2) + sign*KAPPA*delta**2*h)*state


def minor_checks():
    for m in (1, 2, 3):
        k = 8*m + 1
        node_sets = (range(1, 10), range(k-8, k+1))
        for nodes in node_sets:
            ts = [1+Q(i, k+1) for i in nodes]
            values = sp.Matrix([feature_row(t) for t in ts])
            assert values.rank() == 7
            for t, row in zip(ts, values.tolist()):
                d = 5*t**3 + 6*t**2 + 5*t
                factor = 4*d**2*(k+1)**8
                assert factor <= 22000*(k+1)**8
                assert all((entry*factor).is_Integer for entry in row)
            for indices in combinations(range(9), 7):
                minor = values[list(indices), :]
                determinant = minor.det()
                if determinant:
                    break
            assert determinant
            assert abs(determinant) >= Q(1, (22000*(k+1)**8)**7)
            dual = sp.Matrix([(-1)**j * minor.minor_submatrix(j, 6).det() for j in range(7)])
            assert dual.T * minor[:, :6] == sp.zeros(1, 6)
            assert (dual.T * minor[:, 6])[0] == determinant
            assert sum(map(abs, dual)) <= 7*factorial(6)*4**6


if __name__ == "__main__":
    symbolic_checks()
    positivity_checks()
    minor_checks()
    print("PASS: exact symbolic stationarity and whole-product identities")
    print("PASS: exact rational bounds and 24 Gaussian-rational Choi margin checks")
    print("PASS: exact products at 34 tuned rational rows and six nine-node minor checks")
