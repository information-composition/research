#!/usr/bin/env python3
"""Exact check of the D2 witness (proof/D2-lower-bound.md §3)
and of the corollary W(eps) >= (2^-320/eps)^(2/3) - 1."""
import sys
from fractions import Fraction as Fr
import sympy as sp

I = sp.I
t = sp.Symbol('t', real=True)
X1, X2 = sp.symbols('X1 X2', real=True)
fails = []

def ok(cond, msg):
    if not cond:
        fails.append(msg)
        print("FAIL", msg)
    return cond

def creal(z):  # real part of a Gaussian rational number
    return sp.re(sp.nsimplify(z)) if False else sp.re(z)

def realpoly_frac(expr):
    """expr rational in t; return (num, den) real polynomials, checking imaginary parts vanish."""
    e = sp.cancel(sp.together(sp.expand(expr)))
    n, d = sp.fraction(e)
    dc = sp.Poly(d, t)
    dconj = sp.Poly([sp.conjugate(c) for c in dc.all_coeffs()], t)
    N = sp.Poly(sp.expand(n), t) * dconj
    Dn = dc * dconj
    Nc = [sp.expand(c) for c in N.all_coeffs()]
    Dc = [sp.expand(c) for c in Dn.all_coeffs()]
    assert all(sp.im(c) == 0 for c in Nc + Dc), "nonreal coefficients"
    return sp.Poly([sp.re(c) for c in Nc], t), sp.Poly([sp.re(c) for c in Dc], t)

def positive_on(expr, lo, hi, label):
    n, d = realpoly_frac(expr)
    nr = n.count_roots(lo, hi)
    dr = d.count_roots(lo, hi)
    mid = (lo + hi) / 2
    val = n.eval(mid) / d.eval(mid)
    return ok(nr == 0 and dr == 0 and val > 0, f"{label} positive on [{lo},{hi}] (roots num={nr}, den={dr}, mid>0={val>0})")

def case(m, u, r, D=sp.Integer(2)**32, c=sp.Integer(2)**-320):
    print(f"--- case m=2^{sp.log(m,2)}, u={u}, r={r}")
    m = sp.Integer(m); u = sp.Rational(u)
    ok(1/m <= u and r*u <= sp.Integer(2)**-64, "D2 parameter constraints 1/m<=u, ru<=2^-64")
    # v = tan(r arctan u) + 1/(Dm), rational via tangent addition
    tn = sp.Integer(0)
    for _ in range(r):
        tn = (tn + u) / (1 - tn*u)
    v = tn + 1/(D*m)
    Lam = sp.Min(1, 1/(m*r**2*u**2))
    delta = c*u*Lam/m
    eta = c*u**4/m**2
    a = sp.Rational(1, 2)
    x = a/(1 + I*t); xb = a/(1 - I*t)
    s = {1: u, 2: v}; e = {1: 1, 2: -1}
    Y = {1: -eta/(4*u), 2: eta/(16*v)}
    lam = sp.Rational(1, 16)
    g = {}; A = {}
    for j in (1, 2):
        h = e[j]*s[j]
        om = (1 - I*h)/(1 + I*h)
        ga = sp.expand(1 - (1 - eta)*om)
        x0 = a*Y[j]/(Y[j] + I)
        be = e[j]*I/8
        g[j] = sp.Rational(1, 2) + be*x + sp.conjugate(be)*xb
        A[j] = (j-1) + t/(4*h*(1 - Y[j]*t)) - (be*(x - a)/ga + sp.conjugate(be)*(xb - a)/sp.conjugate(ga))
        # active input j: unitary diag(om,1) w.p. 1-eta, else prepare density with parameter ga*x0/eta
        prep = ga*x0/eta
        ok(sp.Abs(om)**2 == 1, f"j={j} |omega|=1 (unitary)")
        ok(sp.expand(prep*sp.conjugate(prep)) < 1, f"j={j} reset parameter modulus<1 (CP of input-{j} map)")
        # third-input upper entry U_j, as a real-linear function of (trace tau, X1=Re x, X2=Im x)
        def U_of(xx, xxb, tau):
            V = a*(xx + xxb)/2
            K = ga/(4*h*(Y[j] + I))
            return (xx/2 - be*V + (j-1)*ga*(xx - x0*tau) + K*(a*tau - xx)
                    + be*(a*xx + xx*x0 - a*x0*tau) + ga/sp.conjugate(ga)*be*(V - a*xx - xxb*x0 + a*x0*tau))
        # product identity on the circle: U_j = g_j x + gamma_j A_j (x - x0)
        lhs = U_of(x, xb, 1)
        rhs = g[j]*x + ga*A[j]*(x - x0)
        ok(sp.cancel(sp.together(sp.expand(lhs - rhs))) == 0, f"j={j} return identity U=gx+gamma A(x-x0) on circle")
        # measure-prepare realization: coefficients of U - a g on (tau, X1, X2)
        Ulin = sp.expand(U_of(X1 + I*X2, X1 - I*X2, 1))
        glin = sp.expand(sp.Rational(1, 2) + be*(X1 + I*X2) + sp.conjugate(be)*(X1 - I*X2))
        diff = sp.expand(Ulin - a*glin)
        b1 = diff.coeff(X1); b2 = diff.coeff(X2); b0 = sp.expand(diff - b1*X1 - b2*X2)
        ok(sp.expand(b0 + b1*X1 + b2*X2 - diff) == 0, f"j={j} U-a g is affine in (X1,X2)")
        bmax = max(sp.sqrt(sp.expand(bb*sp.conjugate(bb))) for bb in (b0, b1, b2))
        print(f"  j={j}: max|b_k|/v = {sp.N(bmax/v, 6)} (claimed <=512)")
        ok(bmax <= 512*v, f"j={j} |b_k|<=512 v")
        for k, bk in ((1, b1), (2, b2)):
            for sg in (1, -1):
                y = a + (b0 + sg*2*bk)/lam
                ok(sp.expand(y*sp.conjugate(y)) < 1, f"j={j} prep k={k} sign={sg} inside disk")
        # effect g_j - lam nonnegative on Bloch ball: const - |linear part| >= 0
        ok(sp.Rational(1, 2) - lam - 2*sp.Abs(be) > 0, f"j={j} effect g-lambda >=0 on Bloch ball")
        # realized upper entry = a(g-lam) + sum lam(1+-X_k)/4*(a+(b0+-2b_k)/lam)
        real_up = a*(glin - lam) + sum(lam*(1 + sg*XX)/4*(a + (b0 + sg*2*bk)/lam)
                                      for XX, bk in ((X1, b1), (X2, b2)) for sg in (1, -1))
        ok(sp.expand(real_up - Ulin) == 0, f"j={j} measure-prepare map reproduces U_j exactly")
        real_tr = (glin - lam) + sum(lam*(1 + sg*XX)/4 for XX in (X1, X2) for sg in (1, -1))
        ok(sp.expand(real_tr - glin) == 0, f"j={j} output trace = g_j")
        positive_on(A[j], u/4, u/2, f"A_{j}")
        positive_on(g[j], u/4, u/2, f"g_{j}")
        if j == 1:
            store = {'om1': om, 'ga1': ga}
        else:
            store.update({'om2': om, 'ga2': ga})
    ok(sp.expand(g[1] + g[2] - 1) == 0, "g_1+g_2=1 (input-3 total TP)")
    S = 1 + A[1] + A[2]
    # normalized rows: p=(A1,A2,1)/S, q=(A1+g1, A2+g2)/S; q sums to one
    ok(sp.cancel(sp.together((A[1] + g[1] + A[2] + g[2]) - S)) == 0, "output numerators sum to S")
    positive_on(3 - S, u/4, u/2, "3-S")
    # states: H(x), |x| = a/sqrt(1+t^2) <= 1/2 -> lambda_min >= 1/4
    print("  states: lambda_min = (1-|x|)/2 >= 1/4 since |x|<=1/2 (faithful)")
    # far positive interval t=-4uw/eta, w in [3/2,16]: A_j>0 and ratio brackets
    tl, tr_ = -4*u*16/eta, -4*u*sp.Rational(3, 2)/eta
    positive_on(A[1], tl, tr_, "A_1 far interval")
    positive_on(A[2], tl, tr_, "A_2 far interval")
    q = u/v
    n1, d1 = realpoly_frac(A[1]); n2, d2 = realpoly_frac(A[2])
    rat = lambda tt: (n2.eval(tt)/d2.eval(tt))/(n1.eval(tt)/d1.eval(tt))
    rL = rat(tr_)  # w=3/2
    rR = rat(tl)   # w=16
    print(f"  far ratio/q: w=3/2 -> {sp.N(rL/q,6)}, w=16 -> {sp.N(rR/q,6)} (claimed <.51, >2.9)")
    ok(rL/q < sp.Rational(51, 100) and rR/q > sp.Rational(29, 10), "far-interval ratio bracket")
    # pole data: P_j, R_j
    g1, g2 = store['ga1'], store['ga2']
    P1 = g2/(g2 - g1); P2 = 1 - P1
    for j, P in ((1, P1), (2, P2)):
        R2 = sp.expand(P*sp.conjugate(P))
        lo, hi = (sp.Rational(49, 100)*u/s[j])**2, (sp.Rational(101, 100)*u/s[j])**2
        ok(lo <= R2 <= hi, f"0.49<=R_{j}s_{j}/u<=1.01")
    # word phases
    th1 = 2*sp.atan(u); th = 2*sp.atan(v) - 2*r*sp.atan(u)
    val = sp.N(th*D*m, 30)
    print(f"  long-word phase * Dm = {val} (claimed in [1.5,2])")
    ok(1.5 <= val <= 2, "long-word phase in [3/(2Dm),2/(Dm)]")
    ok(9*sp.Integer(2)**14/D + 4*D*sp.Integer(2)**84*c < 1, "final contradiction inequality 9*2^14/D+4D 2^84 c<1")
    ok(Lam*v**2 <= 4/m and Lam*v*u <= 4/m, "Lambda v^2<=4/m, Lambda v u<=4/m")
    # sample nodes lie inside (u/4,u/2): first midpoint offset
    ok(u/4 + u/(8*m) - delta/8 > u/4 and u/2 - u/(8*m) + delta/8 < u/2, "samples inside I")
    ok(delta/8 < u/(16*m), "cluster gap: 6 offsets span < delta/4 << cell u/(2m)")
    print(f"  delta = 2^{sp.N(sp.log(delta,2),8)}, eta=2^{sp.N(sp.log(eta,2),8)}")

def corollary():
    print("--- corollary W(eps) >= (2^-320/eps)^(2/3)-1 for eps<=2^-512 (r=1,u=m^-1/2)")
    c = Fr(1, 2**320)
    for eps in [Fr(1, 2**512), Fr(1, 2**513), Fr(3, 2**700), Fr(1, 2**1000)*7]:
        # m = floor((c/eps)^(2/3)) computed exactly via integer cube root of (c/eps)^2
        X = (c/eps)**2  # m = floor(X^(1/3))
        n = X.numerator // X.denominator
        mm = int(round(float(n) ** (1/3))) if n < 2**1000 else int(sp.integer_nthroot(n, 3)[0])
        mm = int(sp.integer_nthroot(n, 3)[0])
        while (mm+1)**3 <= X: mm += 1
        while mm**3 > X: mm -= 1
        okm = mm >= 2**128
        # delta = c m^(-3/2) >= eps  <=>  c^2 >= eps^2 m^3
        okd = c**2 >= eps**2 * mm**3
        # m >= (c/eps)^(2/3)-1 <=> (m+1)^3 >= X
        okb = (mm+1)**3 >= X
        # u = m^-1/2 satisfies 1/m<=u and u<=2^-64 iff m>=2^128 ; Lambda = 1
        ok(okm and okd and okb, f"corollary arithmetic at eps={float(eps):.3e}")
        print(f"  eps=2^{float(sp.log(sp.Rational(eps.numerator, eps.denominator),2)):.2f}: m=2^{float(sp.log(mm,2)):.4f}, m>=2^128 {okm}, delta>=eps {okd}, m>=bound {okb}")
    # boundary: eps slightly above 2^-512 would give m<2^128 -> statement correctly restricted
    eps = Fr(2, 2**512)
    X = (c/eps)**2; mm = int(sp.integer_nthroot(X.numerator//X.denominator, 3)[0])
    print(f"  at eps=2^-511 m=2^{float(sp.log(mm,2)):.3f} (<2^128: restriction eps<=2^-512 is needed)")

if __name__ == "__main__":
    case(2**130, sp.Rational(1, 2**65), 1)     # corollary schedule u=m^-1/2
    case(2**200, sp.Rational(1, 2**100), 1)    # corollary schedule, deeper
    case(2**192, sp.Rational(1, 2**96), 2)     # worked example from the D2 table, r=2
    corollary()
    print("TOTAL FAILURES:", len(fails))
