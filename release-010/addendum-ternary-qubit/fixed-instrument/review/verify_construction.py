#!/usr/bin/env python3
"""Independent exact checks of the fixed ternary qubit construction."""

from itertools import product

import sympy as s


a = s.Rational(1, 4)
e = s.Rational(1, 2)
nu = s.Rational(1, 4)
phase = (3 + 4 * s.I) / 5
t = s.Symbol("t", real=True)
identity = s.eye(2)
swap = s.Matrix([[0, 1], [1, 0]])
sigma = identity / 2 + swap / 4
effect = e * identity + nu * swap
indices = tuple(product(range(2), repeat=2))


def exact(expression):
    return s.cancel(s.expand(expression), extension=s.I)


def clean(matrix):
    return matrix.applyfunc(exact)


def entries(matrix):
    return s.Matrix([matrix[i, j] for i, j in indices])


def density(column):
    return s.Matrix(2, 2, list(column))


def reset(observable):
    return entries(sigma) * entries(observable.T).T


rotation = s.diag(1, s.conjugate(phase), phase, 1)
plus = (a * rotation, reset(effect), s.zeros(4))
minus = ((1 - a) * s.eye(4), reset(identity - effect), rotation)


def choi(superoperator):
    # The row and column pairs for a Choi matrix are (input, output).
    return s.Matrix(4, 4, lambda row, col: superoperator[
        2 * (row % 2) + col % 2, 2 * (row // 2) + col // 2])


def projector(vector):
    return clean(vector * vector.H)


def verify_maps():
    rotation_vector = s.Matrix([1, 0, 0, phase])
    identity_vector = entries(identity)
    assert exact(phase * s.conjugate(phase)) == 1
    # Unnormalized eigenvectors of the Pauli X matrix, each with norm squared 2.
    rays = [s.Matrix([1, sign]) for sign in (1, -1)]
    reset_chois = []
    for observable in (effect, identity - effect):
        spectral_terms = []
        for left, right in product(rays, repeat=2):
            left_value = (left.H * observable * left)[0] / 2
            right_value = (right.H * sigma * right)[0] / 2
            assert observable * left == left_value * left
            assert sigma * right == right_value * right
            coefficient = left_value * right_value / 4
            assert coefficient > 0
            spectral_terms.append(coefficient * projector(s.kronecker_product(left, right)))
        reset_chois.append(sum(spectral_terms, s.zeros(4)))
    positive_chois = (
        (a * projector(rotation_vector), reset_chois[0], s.zeros(4)),
        ((1 - a) * projector(identity_vector), reset_chois[1], projector(rotation_vector)),
    )
    for branches, certificates in zip((plus, minus), positive_chois):
        for branch, certificate in zip(branches, certificates):
            assert clean(choi(branch)) == certificate
    assert [choi(branch).rank() for branch in (*plus, *minus)] == [1, 4, 0, 1, 4, 1]
    for plus_branch, minus_branch in zip(plus, minus):
        trace_functional = entries(identity).T
        assert clean(trace_functional * (plus_branch + minus_branch)) == trace_functional
    print("Exact Choi Gram decompositions for six branches and trace preservation at all three inputs passed")


vector = clean((t - a) * (t * s.eye(4) - a * rotation).inv() * entries(sigma))
state = density(vector)
probability = exact(s.trace(effect * state))
v = exact((t - a) / probability)
w = exact(a / probability - a)
denominator = exact(1 + v + w)
inputs = s.Matrix([[exact(1 / denominator), exact(v / denominator), exact(w / denominator)]])
outputs = s.Matrix([[exact(t / denominator), exact((1 - a + w * t / a) / denominator)]])
D = (t - 3 * a / 5)**2 + (4 * a / 5)**2
P1 = e * D + (nu / 4) * (t - a) * (2 * t - 6 * a / 5)


def residuals(physical_inputs, physical_outputs, state_column):
    for maps, output in zip((plus, minus), physical_outputs):
        averaged = sum((p * branch for p, branch in zip(physical_inputs, maps)), s.zeros(4))
        yield clean(averaged * state_column - output * state_column)


def verify_symbolic():
    assert clean(state - state.H) == s.zeros(2)
    assert s.trace(state) == 1
    assert exact(state[0, 0] - a) == exact(state[1, 1] - a) == a
    assert exact((state - a * identity).det() - a * t / (20 * D)) == 0
    assert clean((t * s.eye(4) - a * rotation) * vector - (t - a) * entries(sigma)) == s.zeros(4, 1)
    assert exact(sum(inputs) - 1) == exact(sum(outputs) - 1) == 0
    assert all(r == s.zeros(4, 1) for r in residuals(inputs, outputs, vector))
    assert exact((a + a * v / (a + w)) - t) == 0
    shift = s.Symbol("shift", positive=True)
    p_shift = tuple(exact(p.subs(t, a + shift)) for p in (*inputs, *outputs))
    # Each numerator and denominator has positive coefficients after shifting to t > a.
    for entry in p_shift:
        for component in s.fraction(entry):
            coefficients = s.Poly(component, shift).all_coeffs()
            assert min(coefficients) >= 0 and max(coefficients) > 0
    print("Symbolic state floor, strictly positive normalized rows, and both full product equations passed")


def verify_specializations():
    p0 = s.expand((t - a) * D)
    correction = s.expand(a * (D - P1))
    assert exact(D - (t - a * phase) * (t - a * s.conjugate(phase))) == 0
    assert exact(P1 / D - probability) == 0
    assert exact(p0 / P1 - v) == exact(correction / P1 - w) == 0
    assert [s.degree(polynomial, t) for polynomial in (t * P1, P1, p0, correction)] == [3, 2, 3, 2]
    endpoints = (
        (a, a, s.Rational(1, 40)),
        (a * phase, -a, -(2 + s.I) / 400),
        (a * s.conjugate(phase), -a, -(2 - s.I) / 400),
    )
    for point, expected, denominator_value in endpoints:
        assert exact(p0.subs(t, point)) == 0
        assert denominator_value != 0
        assert exact(P1.subs(t, point) - denominator_value) == 0
        assert exact(v.subs(t, point)) == 0
        assert exact(w.subs(t, point)) == expected
    assert exact(phase + 1 / phase) == s.Rational(6, 5)
    print("Degree, coprimality over C, and all three exact endpoint substitutions passed")


def grid(k):
    return tuple(s.Rational(3, 4) + s.Rational(j, 2 * (k + 1)) for j in range(1, k + 1))


def verify_grid(k):
    nodes = grid(k)
    assert len(set(nodes)) == k
    for node in nodes:
        assert s.Rational(3, 4) < node < s.Rational(5, 4)
        p, q, h = (clean(entry.subs(t, node)) for entry in (inputs, outputs, vector))
        assert sum(p) == sum(q) == 1
        assert all(entry.is_Rational and entry >= s.Rational(1, 69) for entry in p)
        assert all(entry.is_Rational and entry >= s.Rational(3, 23) for entry in q)
        H = density(h)
        assert s.trace(H) == 1 and H == H.H
        assert H[0, 0] - a > 0 and exact((H - a * identity).det()) > 0
        assert all(r == s.zeros(4, 1) for r in residuals(p, q, h))
        assert all(part.is_Rational for entry in h for part in entry.as_real_imag())
    print(f"k={k}: {k} distinct exact rational rows, {2*k} exact product returns, all margins passed")


if __name__ == "__main__":
    verify_maps()
    verify_symbolic()
    verify_specializations()
    for size in (2, 3, 4, 5, 6, 7, 10, 13):
        verify_grid(size)
