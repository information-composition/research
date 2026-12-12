"""Exact replay for the three-input normalized qubit construction."""

from itertools import combinations
from math import factorial

from flint import fmpq, fmpq_mat
from sympy import I, Matrix, Poly, Rational, cancel, eye, kronecker_product, symbols, zeros

t, delta = symbols("t delta", real=True)
D = 1 + t**2
c = -4 * D + t / D
h = t**2 / D
kappa = Rational(1, 4096)
s = Matrix([Rational(1, 64), -Rational(1, 64), 0])
e = Matrix([Rational(1, 6), Rational(1, 6), -Rational(1, 3)])
v = Matrix([32*t+c, -32*t+c, -2*c])
p = Matrix([Rational(1, 3)] * 3) + delta*v
n = Matrix([1, 0, t / (2*D), 1 / (2*D)])
sigma = Matrix([1, 0, 0, Rational(1, 2)])
B = Matrix([[1, 0, -2, -2], [0, 0, 0, 0], [-2, 0, 1, 0], [0, 0, 0, 0]])
L = zeros(4)
L[2, 3], L[3, 2] = 1, -1
J = zeros(4)
J[0, 3] = J[3, 0] = 1
paulis = [eye(2), Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]),
          Matrix([[1, 0], [0, -1]])]


def choi(m):
    return sum((m[a, b] * kronecker_product(paulis[b].T, paulis[a]) / 2
                for a in range(4) for b in range(4)), zeros(4))


def instrument(x):
    base = (1-delta**2)*eye(4) + delta**2*sigma*Matrix([[1, 0, 0, 0]]) + delta*s[x]*L
    change = kappa*(delta**2*B+delta*(2*s[x]*J-e[x]*L))
    return base/2+change, base/2-change


def exact_rank(rows):
    return fmpq_mat([[fmpq(int(term.p), int(term.q)) for term in row]
                     for row in rows]).rank()


def verify_symbolic():
    assert (n-t*L*n-sigma).applyfunc(cancel) == zeros(4, 1)
    assert ((B+2*t*J-c*L)*n-h*n).applyfunc(cancel) == zeros(4, 1)
    assert (sum(p)-1).cancel() == 0 and (p.dot(s)-delta*t).cancel() == 0
    assert (p.dot(e)-delta*c).cancel() == 0
    assert sum(map(abs, B))/2 == 4
    assert Rational(1, 128)+kappa/3+2*kappa/64 < Rational(1, 64)
    assert Rational(8, 64**2)+4*kappa < Rational(1, 16)
    assert Rational(1, 8) < (1-Rational(1, 240)**2)/2

    def vec(m):
        return Matrix([m[a, b] for b in range(2) for a in range(2)])

    iv = vec(eye(2))
    for x in range(3):
        plus, minus = instrument(x)
        assert (plus+minus)[0, :] == Matrix([[1, 0, 0, 0]])
        for sign, branch in zip((1, -1), (plus, minus)):
            w = vec((s[x]/2-sign*kappa*e[x])*I*paulis[1]/2
                    + sign*kappa*s[x]*paulis[3])
            expected = ((1-delta**2)/2*iv*iv.H
                        + delta**2/2*kronecker_product(eye(2), (eye(2)+paulis[3]/2)/2)
                        + delta*(w*iv.H+iv*w.H)+sign*kappa*delta**2*choi(B))
            assert (choi(branch)-expected).applyfunc(cancel) == zeros(4)
    for branch in range(2):
        averaged = sum((p[x]*instrument(x)[branch] for x in range(3)), zeros(4))
        q = Rational(1, 2) + (-1)**branch*kappa*delta**2*h
        assert (averaged*n-q*n).applyfunc(cancel) == zeros(4, 1)

    features = [1, t, c, t**2, t*c, c**2, h]
    polys = [Poly(cancel(D**2*feature), t) for feature in features]
    assert all(poly.degree() <= 8 and all(a.q == 1 for a in poly.all_coeffs())
               for poly in polys)
    assert Matrix([[poly.nth(j) for poly in polys] for j in range(9)]).rank() == 7
    for poly in polys:
        a = poly.nth
        assert -a(1)+a(3)-a(5)+a(7) == 0
        assert 16*(a(0)-a(2)+a(4)-a(6))+17*a(8) == 0
    for feature in (1, t, c, h):
        a = Poly(cancel(D*feature), t).nth
        assert 4*a(1)-4*a(3)+a(4) == 0


def verify_grid(k):
    n_grid = 100*(k+1)
    nodes = [Rational(i, n_grid) for i in range(1, k+1)]
    rows = [[f.subs(t, node) for f in (t**0, t, c, t**2, t*c, c**2, h)]
            for node in nodes]
    for indices in combinations(range(k), 4):
        assert exact_rank([[rows[i][j] for j in (0, 1, 2, 6)] for i in indices]) == 4
    for indices in combinations(range(k), 7):
        assert exact_rank([rows[i] for i in indices]) == 7

    coefficients = []
    for start in range(0, k, 3):
        group = rows[start:start+3]
        matrix = Matrix([row[:len(group)] for row in group])
        coeff = list(matrix.inv()*Matrix([row[-1] for row in group]))
        coefficients.append(Matrix((coeff+[0, 0])[:3]))
    L_grid = (4*n_grid**8)**7 * 7*factorial(6)*64**6
    C = Rational(26, 6)*(240*k)**3
    limit = 1+max(sum(map(abs, coeff)) for coeff in coefficients)
    tuning = min(Rational(1, 240), kappa/(2*C*L_grid), 1/(4*kappa*limit))
    for group, coeff in enumerate(coefficients):
        emission = [Rational(1, 2)+kappa*(tuning**2*coeff[0]
                    +tuning*(coeff[1]*s[x]+coeff[2]*e[x])) for x in range(3)]
        assert all(0 < value < 1 for value in emission)
        for node in nodes[3*group:3*group+3]:
            probabilities = p.subs({t: node, delta: tuning})
            assert min(probabilities) >= Rational(1, 6) and sum(probabilities) == 1
            expected = Rational(1, 2)+kappa*tuning**2*h.subs(t, node)
            assert probabilities.dot(Matrix(emission)) == expected
    for x in range(3):
        for branch in instrument(x):
            margin = choi(branch.subs(delta, tuning))-tuning**2*eye(4)/16
            # Sylvester criterion on a Gaussian-rational Hermitian matrix.
            assert margin == margin.H
            assert all(margin[:j, :j].det() > 0 for j in range(1, 5))
    print(f"ternary k={k}: exact M={(k+2)//3}")


if __name__ == "__main__":
    verify_symbolic()
    for k in (1, 3, 4, 7, 10, 13, 16):
        verify_grid(k)
