"""Replay the finite graph and matrix certificates with Python 3.8 or later.

From the release-01 folder, run: python -I verification/verify_quadric.py
The program needs only the Python standard library. All checks use integers
or exact fractions. The all-length packing argument is proved in the paper.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def quadric(x):
    a, b, c, d, e, f = x
    return (a * b + c * d + e * e + f * f) % 3


def polar(x, y):
    a, b, c, d, e, f = x
    g, h, i, j, k, l = y
    return (a * h + b * g + c * j + d * i + 2 * (e * k + f * l)) % 3


def graph_parameters():
    # Each projective point has two representatives, x and -x.
    points = set()
    for x in product(range(3), repeat=6):
        if any(x) and quadric(x) == 0:
            points.add(min(x, tuple(-a % 3 for a in x)))
    points = sorted(points)
    order = len(points)
    check(order == 112, "Unexpected projective point count")
    neighbors = [set() for _ in points]
    for i, j in combinations(range(order), 2):
        if polar(points[i], points[j]) == 0:
            neighbors[i].add(j)
            neighbors[j].add(i)

    degree = len(neighbors[0])
    check(degree == 30 and all(len(row) == degree for row in neighbors),
          "Graph is not 30-regular")
    counts = Counter()
    for i, j in combinations(range(order), 2):
        edge = j in neighbors[i]
        common = len(neighbors[i] & neighbors[j])
        counts[edge, common] += 1
    check(counts == {(True, 2): 1680, (False, 10): 4536},
          f"Unexpected common-neighbor counts: {counts}")
    print("Graph: 112 vertices, degree 30, all 6216 unordered pairs checked.")
    print("Common neighbors: 2 on 1680 edges, 10 on 4536 nonedges.")
    return order, degree, neighbors


def adjacency_spectrum(order, degree):
    # The pair counts prove A^2 = (k-mu)I + (lambda-mu)A + mu J.
    # On the orthogonal complement of the constant vector, J vanishes.
    linear = 2 - 10
    discriminant = linear ** 2 + 4 * (degree - 10)
    root = isqrt(discriminant)
    check(root * root == discriminant, "Expected an integer square root")
    high = Fraction(linear + root, 2)
    low = Fraction(linear - root, 2)
    # The trace of A is zero because there are no loops.
    high_count = (-degree - (order - 1) * low) / (high - low)
    low_count = order - 1 - high_count
    spectrum = [(degree, 1), (high, high_count), (low, low_count)]
    check(spectrum == [(30, 1), (2, 90), (-10, 21)], "Adjacency spectrum")
    print("Adjacency spectrum (value, multiplicity): (30, 1), (2, 90), (-10, 21).")
    return spectrum


def verify_fit(order, spectrum):
    fit = [(1 - Fraction(value, 2), count) for value, count in spectrum]
    check(fit == [(-14, 1), (0, 90), (6, 21)], "Fit spectrum")
    rank = sum(count for value, count in fit if value != 0)
    # F = I - A/2. Only the constant line is negative, with projector J/order.
    negative_value = fit[0][0]
    absolute_diagonal = 1 - 2 * negative_value / order
    diagonal_pairing = 1 / absolute_diagonal
    bound = rank / diagonal_pairing
    check((rank, absolute_diagonal, diagonal_pairing, bound)
          == (22, Fraction(5, 4), Fraction(4, 5), Fraction(55, 2)), "Fit bound")
    print(f"Fit: rank {rank}, |F| diagonal {absolute_diagonal}, "
          f"diagonal pairing {diagonal_pairing}, bound {bound}.")
    return fit, bound


def verify_theta(order, neighbors, spectrum):
    # The proposed primal is X = (2I - A + J)/(3v). Check its linear
    # constraints and objective directly before checking both PSD conditions.
    trace = total = 0
    for i, row in enumerate(neighbors):
        for j in range(order):
            numerator = 2 * (i == j) - (j in row) + 1
            if j in row:
                check(numerator == 0, "Primal entry is nonzero on an edge")
            if i == j:
                trace += numerator
            total += numerator
    check(Fraction(trace, 3 * order) == 1, "Primal trace")
    check(Fraction(total, 3 * order) == 28, "Primal objective")

    # J has eigenvalue v on constants and zero elsewhere. The dual slack
    # is 28I + (14/5)A - J, so its objective on trace-one X is 28.
    primal = []
    dual = []
    for index, (value, _) in enumerate(spectrum):
        ones = order if index == 0 else 0
        primal.append(Fraction(2 - value + ones, 3 * order))
        dual.append(28 + Fraction(14, 5) * value - ones)
    check(primal == [Fraction(1, 4), 0, Fraction(1, 28)], "Primal spectrum")
    check(dual == [0, Fraction(168, 5), 0], "Dual slack spectrum")
    print("Theta: primal eigenvalues (1/4, 0, 1/28), "
          "dual slack eigenvalues (0, 168/5, 0), both objectives 28.")


def verify_companion(order, fit, bound):
    # Expand (sum multiplicity * sqrt(singular value))^2 / order.
    (a, m), (b, n) = [(abs(value), count) for value, count in fit if value]
    rational = Fraction(m * m * a + n * n * b, order)
    check(a * b == 4 * 21, "Unexpected cross-term radicand")
    coefficient = Fraction(4 * m * n, order)
    check((rational, coefficient) == (Fraction(95, 4), Fraction(3, 4)),
          "Companion radical identity")
    gap = bound - rational
    check(gap > 0 and gap ** 2 > 21 * coefficient ** 2 and bound < 28,
          "Strict separation")
    print("Companion arithmetic: (95 + 3*sqrt(21))/4 < 55/2 < 28.")


def main():
    order, degree, neighbors = graph_parameters()
    spectrum = adjacency_spectrum(order, degree)
    fit, bound = verify_fit(order, spectrum)
    verify_theta(order, neighbors, spectrum)
    verify_companion(order, fit, bound)


if __name__ == "__main__":
    main()
