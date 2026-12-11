#!/usr/bin/env python3
"""Exact symbolic identities and finite checks for the fixed qubit instrument."""

import argparse
from itertools import combinations

import sympy as sp


A = sp.Rational(1, 4)
E_CENTER = sp.Rational(1, 2)
NU = sp.Rational(1, 4)
ZETA = (3 + 4 * sp.I) / 5
IDENTITY = sp.eye(2)
PAULI_X = sp.Matrix([[0, 1], [1, 0]])
UNITARY = sp.diag(1, ZETA)
SIGMA = (IDENTITY + PAULI_X / 2) / 2
EFFECT = E_CENTER * IDENTITY + NU * PAULI_X
UNITARY_FACTORS = tuple(UNITARY.diagonal())


def exact(value):
    return sp.cancel(sp.expand(value), extension=sp.I)


def assert_matrix_equal(left, right):
    assert (left - right).applyfunc(exact) == sp.zeros(*left.shape)


def unitary_channel(matrix):
    return UNITARY * matrix * UNITARY.H


def reset(effect, matrix):
    return sp.trace(effect * matrix) * SIGMA


BRANCHES = (
    (lambda matrix: A * unitary_channel(matrix),
     lambda matrix: reset(EFFECT, matrix),
     lambda matrix: sp.zeros(2)),
    (lambda matrix: (1 - A) * matrix,
     lambda matrix: reset(IDENTITY - EFFECT, matrix),
     unitary_channel),
)


def state(u):
    return sp.Matrix(2, 2, lambda row, column:
        (u - A) * SIGMA[row, column] /
        (u - A * UNITARY_FACTORS[row] * sp.conjugate(UNITARY_FACTORS[column])))


def weights(u):
    density = state(u)
    effect_probability = sp.trace(EFFECT * density)
    return (1, (u - A) / effect_probability, A * (1 / effect_probability - 1))


def polynomials(u):
    quadratic = u**2 - sp.Rational(6, 5) * A * u + A**2
    numerator = (u - A) * quadratic
    denominator = E_CENTER * quadratic + NU / 4 * (u - A) * (
        2 * u - sp.Rational(6, 5) * A
    )
    correction = A * (quadratic - denominator)
    return quadratic, numerator, denominator, correction


def targets(u, correction_weight):
    return (u, 1 - A + correction_weight * u / A)


def apply_branch(branch, row, density):
    return sum((probability * operation(density)
                for probability, operation in zip(row, branch)), sp.zeros(2))


def choi(operation):
    matrix = sp.zeros(4)
    for row in range(2):
        for column in range(2):
            unit = sp.zeros(2)
            unit[row, column] = 1
            matrix += sp.kronecker_product(unit, operation(unit))
    return matrix.applyfunc(exact)


def assert_positive_semidefinite(matrix):
    assert matrix == matrix.H
    for size in range(1, matrix.rows + 1):
        for indices in combinations(range(matrix.rows), size):
            minor = exact(matrix.extract(indices, indices).det())
            assert minor.is_Rational and minor >= 0


def check_instrument():
    for plus, minus in zip(*BRANCHES):
        plus_choi = choi(plus)
        minus_choi = choi(minus)
        assert_positive_semidefinite(plus_choi)
        assert_positive_semidefinite(minus_choi)
        total = plus_choi + minus_choi
        partial_trace = sp.Matrix(2, 2, lambda row, column: sum(
            total[2 * row + index, 2 * column + index] for index in range(2)
        ))
        assert partial_trace == IDENTITY
    print("Fixed maps: six exact Choi PSD checks and three TP checks passed")


def check_symbolic_returns():
    u = sp.Symbol("u", real=True)
    density = state(u)
    row = weights(u)
    target = targets(u, row[2])
    assert exact(sp.trace(density) - 1) == 0
    assert_matrix_equal(density, density.H)
    assert_matrix_equal(u * density - A * unitary_channel(density), (u - A) * SIGMA)
    assert exact(sum(row) - sum(target)) == 0
    for branch, probability in zip(BRANCHES, target):
        assert_matrix_equal(apply_branch(branch, row, density), probability * density)

    wrong_minus = (*BRANCHES[1][:2], lambda matrix: matrix)
    residual = apply_branch(wrong_minus, row, density) - target[1] * density
    assert exact(residual[0, 1].subs(u, sp.Rational(1, 2))) != 0
    print("Symbolic normalization and both entire returned-state equations passed")


def check_spectral_specializations():
    u = sp.Symbol("u", real=True)
    quadratic, numerator, denominator, correction = polynomials(u)
    row = weights(u)
    assert exact(quadratic - (u - A * ZETA) * (u - A * sp.conjugate(ZETA))) == 0
    assert exact(sp.trace(EFFECT * state(u)) - denominator / quadratic) == 0
    assert exact(row[1] - numerator / denominator) == 0
    assert exact(row[2] - correction / denominator) == 0
    assert tuple(sp.degree(term, u) for term in
                 (u * denominator, denominator, numerator, correction)) == (3, 2, 3, 2)

    for point, signed_weight in ((A, A), (A * ZETA, -A)):
        leading = exact(denominator.subs(u, point))
        assert leading != 0
        assert exact(numerator.subs(u, point)) == 0
        assert exact(correction.subs(u, point) / leading) == signed_weight

    # Independent polynomial check for the signed endpoint lift.
    a, b, c, d, e, f, g, h = sp.symbols("a b c d e f g h")
    positive = sp.Matrix([[a, b], [c, d]])
    negative = sp.Matrix([[e, f], [g, h]])
    lift = positive.row_join(negative).col_join(negative.row_join(positive))
    basis = IDENTITY.row_join(IDENTITY).col_join(IDENTITY.row_join(-IDENTITY))
    assert basis.inv() * lift * basis == sp.diag(positive + negative, positive - negative)

    phase_sum = exact(ZETA + sp.conjugate(ZETA))
    assert exact(ZETA * sp.conjugate(ZETA)) == 1
    assert phase_sum == sp.Rational(6, 5)
    assert not phase_sum.is_Integer
    print("Cleared determinant degrees, signed endpoint specializations, and lift passed")


def check_grid(budget):
    count = 3 * budget + 1
    input_rows = []
    output_rows = []
    for index in range(1, count + 1):
        u = 3 * A + sp.Rational(index, 2 * (count + 1))
        density = state(u).applyfunc(exact)
        raw_row = tuple(map(exact, weights(u)))
        total = sum(raw_row)
        row = tuple(probability / total for probability in raw_row)
        target = tuple(exact(value / total) for value in targets(u, raw_row[2]))

        assert all(value.is_Rational and value > 0 for value in (*row, *target))
        assert min(row) >= sp.Rational(1, 69) and min(target) >= sp.Rational(3, 23)
        assert sum(row) == sum(target) == 1
        assert density == density.H and sp.trace(density) == 1
        assert_positive_semidefinite(density - IDENTITY / 4)
        for branch, probability in zip(BRANCHES, target):
            assert_matrix_equal(apply_branch(branch, row, density), probability * density)
        input_rows.append(row)
        output_rows.append(target)

    assert len(set(input_rows)) == count
    input_matrix = sp.Matrix(input_rows)
    plus_column = sp.Matrix([target[0] for target in output_rows])
    assert input_matrix.rank() == 3 and input_matrix.row_join(plus_column).rank() == 4
    print(f"m={budget}: {count} distinct rational rows, {2 * count} exact product returns, "
          "one-label rank obstruction passed")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--m", type=int, nargs="+", default=[1, 2, 5])
    args = parser.parse_args()
    if any(budget < 1 for budget in args.m):
        parser.error("all budgets must be positive")
    check_instrument()
    check_symbolic_returns()
    check_spectral_specializations()
    for budget in args.m:
        check_grid(budget)


if __name__ == "__main__":
    main()
