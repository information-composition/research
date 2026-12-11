#!/usr/bin/env python3
"""Exact classical searches on the prescribed grids for k=2,...,7."""

from functools import lru_cache
from itertools import combinations, product

import sympy as s


u = s.Symbol("u")
a = s.Rational(1, 4)
phase = (3 + 4 * s.I) / 5
phase_point = a * phase
weights = (
    1600 * u**2 - 512 * u + 92,
    8 * (4 * u - 1) * (80 * u**2 - 24 * u + 5),
    240 * u**2 - 64 * u + 17,
)
plus_weight = u * weights[0]


def nodes(k):
    return tuple(s.Rational(3, 4) + s.Rational(j, 2 * (k + 1)) for j in range(1, k + 1))


def row_polynomials(k):
    table = s.Matrix([[p.subs(u, node) for p in (*weights, plus_weight)] for node in nodes(k)])
    return table[:, :3], table[:, 3]


def check_weights():
    paired_resolvent = 1 / (u - phase_point) + 1 / (u - s.conjugate(phase_point))
    f = s.Rational(1, 2) + (u - a) * paired_resolvent / 16
    assert s.cancel(weights[1] / weights[0] - (u - a) / f, extension=s.I) == 0
    assert s.cancel(weights[2] / weights[0] - a * (1 / f - 1), extension=s.I) == 0


def fit_cube(P, q):
    """Search all possible vertices of {c : Pc=q, 0<=c<=1}."""
    basis_rows = P.T.rref()[1]
    chosen_P = P[list(basis_rows), :]
    chosen_q = q[list(basis_rows), :]
    for fixed in combinations(range(3), 3 - len(basis_rows)):
        system = chosen_P.col_join(s.eye(3)[list(fixed), :])
        if system.det() == 0:
            continue
        for values in product((0, 1), repeat=len(fixed)):
            rhs = chosen_q.col_join(s.Matrix(len(values), 1, values))
            candidate = system.inv() * rhs
            if P * candidate == q and all(0 <= value <= 1 for value in candidate):
                return candidate
    return None


def search_tags(P, q):
    sizes = range(1, min(P.rows, 3) + 1)
    candidates = {}
    for size in sizes:
        for group in combinations(range(P.rows), size):
            fit = fit_cube(P[list(group), :], q[list(group), :])
            if fit is not None:
                candidates[group] = fit

    @lru_cache(None)
    def partition(remaining):
        if not remaining:
            return ()
        trials = ((group,) + partition(remaining.difference(group))
                  for group in candidates if min(remaining) in group and set(group) <= remaining)
        return min(trials, key=len)

    result = partition(frozenset(range(P.rows)))
    num_labels = len(result)
    for hypothesis in range(P.rows):
        label = next(index for index, group in enumerate(result) if hypothesis in group)
        length = sum(P[hypothesis, :])
        state = s.eye(num_labels)[:, label]
        plus = tuple(s.diag(*(candidates[group][x] for group in result)) for x in range(3))
        minus = tuple(s.eye(num_labels) - branch for branch in plus)
        assert all(0 <= entry <= 1 for branch in (*plus, *minus) for entry in branch)
        for x in range(3):
            assert plus[x] + minus[x] == s.eye(num_labels)
        for matrices, weight in ((plus, q[hypothesis]), (minus, length - q[hypothesis])):
            returned = sum((P[hypothesis, x] * matrices[x] * state / length for x in range(3)),
                           s.zeros(num_labels, 1))
            assert returned == (weight / length) * state
    return result


def check_two_label_constraints():
    """Check the algebra used in the two-label exclusion in REVIEW.md."""
    x_symbols = s.symbols("b:12", real=True)
    plus_numerator = sum((f * s.Matrix(2, 2, x_symbols[4*i:4*i + 4])
                          for i, f in enumerate(weights)), s.zeros(2))
    c_symbols = s.symbols("c:6", real=True)
    stationary = s.Matrix([
        sum(f * c_symbols[i] for i, f in enumerate(weights)),
        sum(f * c_symbols[i + 3] for i, f in enumerate(weights)),
    ])
    residual = plus_numerator * stationary - plus_weight * stationary
    assert all(s.degree(entry, u) == 6 for entry in residual)
    samples = nodes(7)
    vandermonde = s.Matrix([[point**j for j in range(7)] for point in samples])
    assert vandermonde.det() == s.prod(right - left for left, right in combinations(samples, 2))
    assert vandermonde.det() != 0
    for point, correction in ((a, a), (phase_point, -a)):
        r0, r1, r2 = [s.expand(f.subs(u, point)) for f in weights]
        assert r0 != 0 and r1 == 0 and s.expand(r2 - correction * r0) == 0
    assert s.expand(phase + s.conjugate(phase)) == s.Rational(6, 5)
    assert s.expand(phase * s.conjugate(phase)) == 1
    # For S/a with eigenvalues phase and its conjugate, determinant is 1 and
    # trace is 6/5. Hence its diagonal product is at most 9/25.
    diagonal = s.Symbol("d", real=True)
    trace = s.Rational(6, 5)
    diagonal_product = diagonal * (trace - diagonal)
    assert s.expand(trace**2/4 - diagonal_product - (diagonal - trace/2)**2) == 0
    offdiagonal_product_floor = 1 - trace**2/4
    assert (trace + s.sqrt(4 * offdiagonal_product_floor)) / 2 == s.Rational(7, 5)
    print("k=7, irreducible two-label total: degree-six interpolation and exact 7/5 radius contradiction passed")


def main():
    check_weights()
    counts = (1, 2, 2, 2, 3, 3)
    for k, expected_tags in enumerate(counts, start=2):
        P, q = row_polynomials(k)
        assert all(value > 0 for value in P)
        assert all(0 < q[i] < sum(P[i, :]) for i in range(k))
        augmented = P.row_join(q)
        four_subsets = tuple(combinations(range(k), 4))
        assert all(augmented[list(group), :].det() != 0 for group in four_subsets)
        one_label = fit_cube(P, q)
        assert (one_label is not None) == (k == 2)
        result = search_tags(P, q)
        assert len(result) == expected_tags
        groups = tuple(tuple(i + 1 for i in group) for group in result)
        outcome = "feasible" if one_label is not None else "infeasible"
        print(f"k={k}: one label {outcome}; {len(four_subsets)} nonzero four-row minors; "
              f"minimum deterministic-tag witness {len(result)}, groups={groups}")
    check_two_label_constraints()


if __name__ == "__main__":
    main()
