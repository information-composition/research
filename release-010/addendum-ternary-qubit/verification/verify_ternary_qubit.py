#!/usr/bin/env python3
"""Exact algebra and rational fixtures for the ternary qubit separation."""

import argparse
from itertools import combinations
from math import comb, factorial

import sympy as sp


Q = sp.Rational
I2 = sp.eye(2)
I4 = sp.eye(4)
PAULI = (
    I2,
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
)
A = Q(1, 2)
MU = Q(1, 64)
KAPPA = Q(1, 1024)
MAX_DELTA = Q(1, 216)
S = (MU, -MU, 0)
E = (Q(1, 6), Q(1, 6), -Q(1, 3))
SIGMA = (I2 + A * PAULI[1]) / 2
B0 = sp.Matrix([
    [0, 0, -(1 + A**2) / A, 0],
    [0, 0, -2, 0],
    [-A, 1, 0, 0],
    [0, 0, 0, 0],
])


def coordinates(matrix):
    return sp.Matrix([sp.expand(sp.trace(pauli * matrix)) for pauli in PAULI])


def as_matrix(vector):
    return sum((coefficient * pauli for coefficient, pauli in zip(vector, PAULI)), sp.zeros(2)) / 2


def as_superoperator(operation):
    return sp.Matrix.hstack(*(coordinates(operation(pauli / 2)) for pauli in PAULI))


def apply(superoperator, matrix):
    return as_matrix(superoperator * coordinates(matrix))


def rotation(matrix):
    return -sp.I * (PAULI[3] * matrix - matrix * PAULI[3]) / 2


def outcome_direction(matrix):
    return matrix + A * (PAULI[1] * matrix + matrix * PAULI[1]) / 2


ROTATION = as_superoperator(rotation)
B1 = as_superoperator(outcome_direction)
RESET = as_superoperator(lambda matrix: SIGMA * sp.trace(matrix))


def choi(superoperator):
    """Assemble separately from the action on the four matrix units."""
    result = sp.zeros(4)
    for row in range(2):
        for column in range(2):
            unit = sp.zeros(2)
            unit[row, column] = 1
            result += sp.kronecker_product(unit, apply(superoperator, unit))
    return result.applyfunc(sp.expand)


def assert_zero(matrix):
    assert matrix.applyfunc(lambda entry: sp.cancel(sp.expand(entry))) == sp.zeros(*matrix.shape)


def assert_positive_definite(matrix):
    assert matrix == matrix.H
    for size in range(1, matrix.rows + 1):
        determinant = sp.expand(matrix[:size, :size].det())
        assert determinant.is_Rational and determinant > 0


def control(t):
    return t**4 / (1 + t**2)


def signal(t):
    return t**3 / (1 + t**2)


def evaluation_row(t):
    c = control(t)
    return (1, t, c, t**2, t * c, c**2, signal(t))


def state(t):
    denominator = 1 + t**2
    return as_matrix(sp.Matrix([1, A / denominator, A * t / denominator, 0]))


def physical_input(t, delta):
    c = control(t)
    return tuple(Q(1, 3) + delta * offset for offset in (32 * t + c, -32 * t + c, -2 * c))


def physical_output(t, delta, sign):
    return Q(1, 2) + sign * KAPPA * delta**2 * signal(t)


def total(x, delta):
    return (1 - delta**2) * I4 + delta**2 * RESET + delta * S[x] * ROTATION


def branch(x, delta, sign):
    return (total(x, delta) / 2
            + sign * KAPPA * delta**2 * B0
            + sign * KAPPA * delta * (S[x] * B1 + E[x] * ROTATION))


def check_symbolic_identities():
    t, delta = sp.symbols('t delta', real=True)
    assert_zero(state(t) - t * rotation(state(t)) - SIGMA)
    assert_zero(apply(B0, state(t)) + t * outcome_direction(state(t))
                + control(t) * rotation(state(t)) - signal(t) * state(t))
    row = physical_input(t, delta)
    assert sp.cancel(sum(row) - 1) == 0
    assert sp.cancel(sum(p * s for p, s in zip(row, S)) - delta * t) == 0
    assert sp.cancel(sum(p * e for p, e in zip(row, E)) - delta * control(t)) == 0
    for x in range(3):
        assert total(x, delta)[0, :] == sp.Matrix([[1, 0, 0, 0]])
        assert_zero(branch(x, delta, 1) + branch(x, delta, -1) - total(x, delta))
    for sign in (1, -1):
        average = sum((p * apply(branch(x, delta, sign), state(t)) for x, p in enumerate(row)), sp.zeros(2))
        assert_zero(average - physical_output(t, delta, sign) * state(t))

    polynomials = [sp.Poly(sp.cancel((1 + t**2)**2 * entry), t) for entry in evaluation_row(t)]
    assert all(polynomial.degree() <= 8 for polynomial in polynomials)
    assert all(coefficient.is_Integer for polynomial in polynomials for coefficient in polynomial.all_coeffs())
    coefficient_rows = [[polynomial.nth(power) for power in range(9)] for polynomial in polynomials]
    assert sp.Matrix(coefficient_rows).rank() == 7

    assert MU / 2 + KAPPA / 3 + KAPPA * MU < Q(1, 64)
    assert sum(abs(entry) for entry in B0) / 2 == 3
    assert Q(8, 64**2) + 3 * KAPPA < Q(1, 16)
    assert (1 - MAX_DELTA**2) / 2 > Q(1, 8)
    assert Q(1, 3) - 33 * MAX_DELTA > Q(1, 6)
    derivative_constants = [1]
    for derivative_order in range(1, 4):
        derivative_constants.append(1 + sum(comb(derivative_order, order) * derivative_constants[order]
                                             for order in range(derivative_order)))
    assert derivative_constants == [1, 2, 6, 26]


def check_grid_minor(nodes, grid_denominator, distance_denominator):
    rows = [evaluation_row(t) for t in nodes]
    for indices in combinations(range(len(rows)), 7):
        minor = sp.Matrix([rows[index] for index in indices])
        determinant = minor.det()
        if determinant:
            break
    else:
        raise AssertionError('The nine-node evaluation matrix lost rank')

    row_scales = [grid_denominator**8 * (1 + nodes[index]**2)**2 for index in indices]
    integral_minor = sp.diag(*row_scales) * minor
    assert all(entry.is_Integer for entry in integral_minor)
    assert abs(determinant) >= (4 * grid_denominator**8)**(-7)
    cofactors = sp.Matrix([minor.cofactor(index, 6) for index in range(7)])
    assert cofactors.T * minor[:, :6] == sp.zeros(1, 6)
    assert cofactors.dot(minor[:, 6]) == determinant
    norm = sum(abs(entry) for entry in cofactors)
    assert 0 < norm <= 7 * factorial(6)
    assert abs(determinant) / norm >= 1 / distance_denominator


def check_branches(delta):
    for x in range(3):
        plus, minus = (choi(branch(x, delta, sign)) for sign in (1, -1))
        for choi_matrix in (plus, minus):
            assert_positive_definite(choi_matrix - delta**2 * I4 / 16)
        total_choi = plus + minus
        trace_output = sp.Matrix(2, 2, lambda row, column: sum(
            total_choi[2 * row + z, 2 * column + z] for z in range(2)))
        assert trace_output == I2


def check_fixture(m):
    k = 8 * m + 1
    grid_denominator = sp.Integer(k + 1)
    nodes = [Q(index, grid_denominator) for index in range(1, k + 1)]
    distance_denominator = (4 * grid_denominator**8)**7 * 7 * factorial(6)
    remainder_constant = Q(26, 6) * (198 * m)**3
    delta = min(MAX_DELTA, KAPPA / (2 * remainder_constant * distance_denominator))
    assert 0 < delta <= MAX_DELTA
    assert remainder_constant * delta / KAPPA <= 1 / (2 * distance_denominator)

    subsets = {tuple(nodes[:9]), tuple(nodes[-9:]), tuple(nodes[index * (k - 1) // 8] for index in range(9))}
    for subset in sorted(subsets):
        check_grid_minor(subset, grid_denominator, distance_denominator)
    check_branches(delta)
    branches = {sign: [branch(x, delta, sign) for x in range(3)] for sign in (1, -1)}
    for t in nodes:
        row = physical_input(t, delta)
        assert sum(row) == 1 and all(p.is_Rational and p > Q(1, 6) for p in row)
        rho = state(t)
        assert rho == rho.H and sp.trace(rho) == 1
        assert_positive_definite(rho - I2 / 4)
        target = [physical_output(t, delta, sign) for sign in (1, -1)]
        assert sum(target) == 1 and all(q.is_Rational and q > 0 for q in target)
        for sign, probability in zip((1, -1), target):
            average = sum((p * apply(b, rho) for p, b in zip(row, branches[sign])), sp.zeros(2))
            assert_zero(average - probability * rho)
    certificate_label = 'certificate' if len(subsets) == 1 else 'certificates'
    print(f'm={m}: {k} hypotheses, {2*k} exact product returns, six Choi margins, '
          f'{len(subsets)} exact nine-node distance {certificate_label}')


def main():
    if not __debug__:
        raise RuntimeError('Run the verifier with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--m', type=int, nargs='+', default=[1, 2, 5], help='positive label bounds to instantiate')
    args = parser.parse_args()
    if any(m < 1 for m in args.m):
        parser.error('all label bounds must be positive')
    check_symbolic_identities()
    print('Symbolic stationary equation, outcome pencil, full product identities and rank: OK')
    check_branches(MAX_DELTA)
    print('Choi margins and trace preservation at the upper tuning endpoint: OK')
    for m in args.m:
        check_fixture(m)


if __name__ == '__main__':
    main()
