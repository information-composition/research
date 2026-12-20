"""Instrument families as exact rational curves theta -> (p(theta), q(theta)).

A Family stores integer-free rational polynomial numerators N_x(theta) (x = 0,1,2), the plus-output
numerator Nq(theta) and the common normalizer S = sum_x N_x, so that
    p_theta(x) = N_x(theta)/S(theta),   q_theta(+) = Nq(theta)/S(theta).
Lean index convention (Approximate.lean): output index 0 = plus.

* pr3_family: the PR #3 fixed six-map instrument (release-010/addendum-ternary-qubit/fixed-instrument/RESULTS.md), parameter u.
* d2_family: the PR #5 D2 witness (proof/D2-lower-bound.md section 3.1), parameter t, with the
  constants (m, u, r, D, c) free.  With D=2^32, c=2^-320 and the D2 constraints it is literal D2;
  anything else is a SCALED family (same formulas, other constants).
"""
from fractions import Fraction as Fr
import sympy as sp
from polyq import add, sub, mul, ev, sign_on, trim


def _fr(c):
    c = sp.Rational(c)
    return Fr(int(c.p), int(c.q))


def _coeffs(poly):  # sympy Poly in one variable -> Fraction list low->high
    return trim([_fr(c) for c in reversed(poly.all_coeffs())])


class Family:
    def __init__(self, name, lo, hi, N, Nq, meta=None):
        self.name, self.lo, self.hi = name, Fr(lo), Fr(hi)
        # common positive rescaling to primitive integer coefficients (exact; rows unchanged)
        from math import gcd
        allc = [a for n in list(N) + [Nq] for a in n if a != 0]
        den = 1
        for a in allc:
            den = den * a.denominator // gcd(den, a.denominator)
        g = 0
        for a in allc:
            g = gcd(g, abs(int(a * den)))
        k = Fr(den, g)
        self.N = [trim([a * k for a in n]) for n in N]
        self.Nq = trim([a * k for a in Nq])
        self.S = trim(add(add(self.N[0], self.N[1]), self.N[2]))
        self.meta = meta or {}

    def row(self, th):
        s = ev(self.S, th)
        return tuple(ev(n, th) / s for n in self.N), ev(self.Nq, th) / s

    def check_rows_positive(self):
        """Exact: S>0, every N_x>0 and 0<Nq<S on the whole closed interval (Sturm)."""
        res = {}
        res['S>0'] = sign_on(self.S, self.lo, self.hi) == 1
        for x, n in enumerate(self.N):
            res[f'N{x}>0'] = sign_on(n, self.lo, self.hi) == 1
        res['Nq>0'] = sign_on(self.Nq, self.lo, self.hi) == 1
        res['S-Nq>0'] = sign_on(sub(self.S, self.Nq), self.lo, self.hi) == 1
        return res


# ---------------------------------------------------------------- PR #3 fixed instrument
def pr3_family(lo=Fr(3, 4), hi=Fr(5, 4)):
    """p_u = (1, v, w)/l, q_u(+) = u/l with v = P0/P1, w = a(D-P1)/P1 (RESULTS.md, 'Polynomial
    identities').  Multiply through by P1 > 0."""
    u = sp.Symbol('u')
    a, e, nu = sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(1, 4)
    D = u**2 - sp.Rational(6, 5) * a * u + a**2
    P0 = (u - a) * D
    P1 = e * D + nu / 4 * (u - a) * (2 * u - sp.Rational(6, 5) * a)
    N = [_coeffs(sp.Poly(sp.expand(f), u)) for f in (P1, P0, a * (D - P1))]
    Nq = _coeffs(sp.Poly(sp.expand(u * P1), u))
    fam = Family('PR3-fixed', lo, hi, N, Nq, {'param': 'u'})
    return fam


def pr3_cross_check(fam, nodes):
    """Independent cross-check against the PR #3 definitions via the resolvent state
    (verify_fixed_instrument.py formulas): rows at the given rational u."""
    A = sp.Rational(1, 4)
    ZETA = (3 + 4 * sp.I) / 5
    I2 = sp.eye(2); PX = sp.Matrix([[0, 1], [1, 0]])
    SIGMA = (I2 + PX / 2) / 2
    EFF = sp.Rational(1, 2) * I2 + sp.Rational(1, 4) * PX
    UF = (1, ZETA)
    bad = 0
    for uu in nodes:
        uu = sp.Rational(uu.numerator, uu.denominator)
        H = sp.Matrix(2, 2, lambda r, c: (uu - A) * SIGMA[r, c] / (uu - A * UF[r] * sp.conjugate(UF[c])))
        ex = lambda z: sp.cancel(sp.expand(z), extension=sp.I)
        f = ex(sp.trace(EFF * H))
        assert sp.im(f) == 0
        f = sp.re(f)
        v = (uu - A) / f; w = A * (1 / f - 1); l = 1 + v + w
        p_ref = [sp.Rational(z) for z in (1 / l, v / l, w / l)]
        q_ref = sp.Rational(uu / l)
        p, q = fam.row(Fr(int(uu.p), int(uu.q)))
        if [ _fr(z) for z in p_ref] != list(p) or _fr(q_ref) != q:
            bad += 1
    return bad


# ---------------------------------------------------------------- D2 witness
def _realpoly_frac(expr, t):
    e = sp.cancel(sp.together(sp.expand(expr)))
    n, d = sp.fraction(e)
    dc = sp.Poly(d, t)
    dconj = sp.Poly([sp.conjugate(c) for c in dc.all_coeffs()], t)
    Np = sp.Poly(sp.expand(n), t) * dconj
    Dp = dc * dconj
    Nc = [sp.expand(c) for c in Np.all_coeffs()]
    Dc = [sp.expand(c) for c in Dp.all_coeffs()]
    assert all(sp.im(c) == 0 for c in Nc + Dc), "nonreal coefficients"
    return sp.Poly([sp.re(c) for c in Nc], t), sp.Poly([sp.re(c) for c in Dc], t)


LITERAL_D, LITERAL_C = sp.Integer(2)**32, sp.Integer(2)**-320


def d2_params(m, u, r, D=LITERAL_D, c=LITERAL_C):
    m = sp.Integer(m); u = sp.Rational(u); D = sp.Rational(D); c = sp.Rational(c)
    tn = sp.Integer(0)
    for _ in range(r):
        tn = (tn + u) / (1 - tn * u)          # tan(r arctan u), tangent addition
    v = tn + 1 / (D * m)
    Lam = sp.Min(1, 1 / (m * r**2 * u**2))
    delta = c * u * Lam / m
    eta = c * u**4 / m**2
    literal = (D == LITERAL_D and c == LITERAL_C and 1 / m <= u and r * u <= sp.Integer(2)**-64)
    return dict(m=m, u=u, r=r, D=D, c=c, v=v, Lam=Lam, delta=delta, eta=eta, literal=bool(literal))


def d2_symbolic(P):
    """sympy expressions of A_1, A_2, g_1, g_2 in t (D2-lower-bound.md section 3.1)."""
    t = sp.Symbol('t', real=True)
    I = sp.I
    u, v, eta = P['u'], P['v'], P['eta']
    a = sp.Rational(1, 2)
    x = a / (1 + I * t); xb = a / (1 - I * t)
    s = {1: u, 2: v}; e = {1: 1, 2: -1}
    Y = {1: -eta / (4 * u), 2: eta / (16 * v)}
    A, g, aux = {}, {}, {}
    for j in (1, 2):
        h = e[j] * s[j]
        om = (1 - I * h) / (1 + I * h)
        ga = sp.expand(1 - (1 - eta) * om)
        be = e[j] * I / 8
        g[j] = sp.Rational(1, 2) + be * x + sp.conjugate(be) * xb
        A[j] = (j - 1) + t / (4 * h * (1 - Y[j] * t)) - (be * (x - a) / ga + sp.conjugate(be) * (xb - a) / sp.conjugate(ga))
        aux[j] = dict(h=h, om=om, ga=ga, be=be, x0=a * Y[j] / (Y[j] + I), Y=Y[j])
    return t, A, g, aux


def d2_family(P, lo=None, hi=None):
    t, A, g, _ = d2_symbolic(P)
    nd = {k: _realpoly_frac(ex, t) for k, ex in (('A1', A[1]), ('A2', A[2]), ('g1', g[1]), ('g2', g[2]))}
    L = sp.lcm(sp.lcm(nd['A1'][1], nd['A2'][1]), sp.lcm(nd['g1'][1], nd['g2'][1]))
    def over(k):
        n, d = nd[k]
        qt, rm = sp.div(L, d)
        assert rm.is_zero
        return n * qt
    N1, N2, N3 = over('A1'), over('A2'), L
    Nplus = over('A2') + over('g2')      # mark 2 = plus
    Nminus = over('A1') + over('g1')
    assert (Nplus + Nminus - (N1 + N2 + N3)).is_zero, "output numerators must sum to S"
    lo = P['u'] / 4 if lo is None else lo
    hi = P['u'] / 2 if hi is None else hi
    N = [_coeffs(N1), _coeffs(N2), _coeffs(N3)]
    Nq = _coeffs(Nplus)
    rf = {k: (_coeffs(nd[k][0]), _coeffs(nd[k][1])) for k in nd}
    fam = Family('D2' if P['literal'] else 'D2-SCALED', _fr(lo), _fr(hi), N, Nq,
                 {'param': 't', 'rf': rf, **{k: P[k] for k in P}})
    if sign_on(fam.S, fam.lo, fam.hi) == -1:   # clearing factor may be negative: flip all signs
        fam = Family(fam.name, fam.lo, fam.hi, [[-a for a in n] for n in N], [-a for a in Nq], fam.meta)
    return fam


def d2_experiment_nodes(P):
    """The 6m rows of D2: m equal-subdivision midpoints of [u/4,u/2], offsets (2j-5)delta/40."""
    m, u, delta = int(P['m']), _fr(P['u']), _fr(P['delta'])
    cell = (u / 4) / m
    out = []
    for k in range(m):
        mid = u / 4 + cell * (k + Fr(1, 2))
        out.append([mid + (2 * j - 5) * delta / 40 for j in range(6)])
    return out


def d2_quantum_admissible(P):
    """Port of the PR #5 verification/d2check.py witness checks, constants free.  Returns
    (list of failed check names, list of passed check names).  Literal-only proof constraints
    (1/m<=u, ru<=2^-64) are reported separately, not as admissibility."""
    t, A, g, aux = d2_symbolic(P)
    I = sp.I
    X1, X2 = sp.symbols('X1 X2', real=True)
    u, eta = P['u'], P['eta']
    a = sp.Rational(1, 2); lam = sp.Rational(1, 16)
    x = a / (1 + I * t); xb = a / (1 - I * t)
    fails, passes = [], []
    def ok(c, msg):
        (passes if c else fails).append(msg)
    for j in (1, 2):
        h, om, ga, be, x0, Yj = (aux[j][k] for k in ('h', 'om', 'ga', 'be', 'x0', 'Y'))
        prep = ga * x0 / eta
        ok(sp.expand(om * sp.conjugate(om)) == 1, f"j={j} |omega|=1")
        ok(sp.expand(prep * sp.conjugate(prep)) < 1, f"j={j} reset preparation inside Bloch disk")
        def U_of(xx, xxb, tau):
            V = a * (xx + xxb) / 2
            K = ga / (4 * h * (Yj + I))
            return (xx / 2 - be * V + (j - 1) * ga * (xx - x0 * tau) + K * (a * tau - xx)
                    + be * (a * xx + xx * x0 - a * x0 * tau) + ga / sp.conjugate(ga) * be * (V - a * xx - xxb * x0 + a * x0 * tau))
        ok(sp.cancel(sp.together(sp.expand(U_of(x, xb, 1) - (g[j] * x + ga * A[j] * (x - x0))))) == 0,
           f"j={j} product return identity on the state circle")
        Ulin = sp.expand(U_of(X1 + I * X2, X1 - I * X2, 1))
        glin = sp.expand(sp.Rational(1, 2) + be * (X1 + I * X2) + sp.conjugate(be) * (X1 - I * X2))
        diff = sp.expand(Ulin - a * glin)
        b1 = diff.coeff(X1); b2 = diff.coeff(X2); b0 = sp.expand(diff - b1 * X1 - b2 * X2)
        for k, bk in ((1, b1), (2, b2)):
            for sg in (1, -1):
                y = a + (b0 + sg * 2 * bk) / lam
                ok(sp.expand(y * sp.conjugate(y)) < 1, f"j={j} measure-prepare prep k={k} s={sg} inside disk")
        ok(sp.Rational(1, 2) - lam - 2 * sp.Abs(be) > 0, f"j={j} effect g-lambda >= 0")
        real_up = a * (glin - lam) + sum(lam * (1 + sg * XX) / 4 * (a + (b0 + sg * 2 * bk) / lam)
                                       for XX, bk in ((X1, b1), (X2, b2)) for sg in (1, -1))
        ok(sp.expand(real_up - Ulin) == 0, f"j={j} measure-prepare reproduces U_j")
    ok(sp.expand(g[1] + g[2] - 1) == 0, "g1+g2=1 (input-3 TP)")
    return fails, passes
