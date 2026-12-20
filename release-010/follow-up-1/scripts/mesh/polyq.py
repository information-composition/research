"""Exact rational polynomials (coefficient lists, low degree first) + exact Sturm root counting.

Everything a certificate depends on is done here with Python Fractions; floats/mpmath are only
ever used elsewhere to *propose* cell endpoints, never to accept them."""
from fractions import Fraction as Fr


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def scale(p, c):
    return trim([c * a for a in p])


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    if not p or not q:
        return []
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)


def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))])


def ev(p, x):
    r = Fr(0)
    for a in reversed(p):
        r = r * x + a
    return r


def divmod_(p, q):
    p = trim(p); q = trim(q)
    out = [Fr(0)] * max(len(p) - len(q) + 1, 1)
    while len(p) >= len(q) and p:
        c = p[-1] / q[-1]
        k = len(p) - len(q)
        out[k] = c
        p = trim([p[i] - (c * q[i - k] if 0 <= i - k < len(q) else 0) for i in range(len(p))])
    return trim(out), p


def _primitive(p):
    """positive rescale to keep Sturm-chain coefficients small (sign-preserving)."""
    if not p:
        return p
    from math import gcd
    den = 1
    for a in p:
        den = den * a.denominator // gcd(den, a.denominator)
    ints = [int(a * den) for a in p]
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    return [Fr(v, g) for v in ints]


def sturm_chain(p):
    p = _primitive(trim(p))
    chain = [p, _primitive(deriv(p))]
    while chain[-1] and len(chain[-1]) > 1:
        _, r = divmod_(chain[-2], chain[-1])
        if not r:
            break
        chain.append(_primitive(scale(r, -1)))
    return chain


def _sign_changes(chain, x):
    s = [ev(c, x) for c in chain]
    s = [v for v in s if v != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def no_root_closed(p, lo, hi):
    """True iff p has no real root in the closed interval [lo, hi] (exact)."""
    p = trim(p)
    if not p:
        return False  # zero polynomial vanishes everywhere
    if ev(p, lo) == 0 or ev(p, hi) == 0:
        return False
    # squarefree part: divide by gcd(p, p')
    g = gcd_poly(p, deriv(p))
    if len(g) > 1:
        p, _ = divmod_(p, g)
    ch = sturm_chain(p)
    return _sign_changes(ch, lo) - _sign_changes(ch, hi) == 0


def gcd_poly(p, q):
    p, q = trim(p), trim(q)
    while q:
        _, r = divmod_(p, q)
        p, q = q, r
    return scale(p, 1 / p[-1]) if p else p


def sign_on(p, lo, hi):
    """+1 / -1 if p is strictly of that sign on all of [lo,hi], else 0 (exact)."""
    if not no_root_closed(p, lo, hi):
        return 0
    v = ev(p, (lo + hi) / 2)
    return 1 if v > 0 else -1
