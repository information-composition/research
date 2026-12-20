"""Exact certificates about what ANY single retained label (singleton class, beta in [0,1]^3) can do.

For a label beta the signed error is e = m_beta/S with m_beta = sum_x beta_x N_x - Nq.  m_beta' is
affine in beta, so its extremes over the box are at the 8 vertices.

monotone_certificate(fam): if every vertex has m_v' >= G > 0 on the whole interval (Sturm), then
for EVERY label  m_beta(t2) - m_beta(t1) >= G (t2 - t1).  A label serving rows t1 < t2 needs
|m(t_i)| <= eps S(t_i), so t2 - t1 <= 2 eps Smax / G: every label's rows have diameter at most
W = 2 eps Smax/G.  In particular no label matches the first derivative anywhere (m'=0 impossible).
"""
from fractions import Fraction as Fr
from itertools import product
import mpmath as mp
from polyq import add, sub, scale, deriv, ev, sign_on


def _num_extreme(p, lo, hi, n=400, want='min'):
    mp.mp.prec = 3000
    P = [mp.mpf(a.numerator) / a.denominator for a in reversed(p)]
    lo_, hi_ = mp.mpf(lo.numerator) / lo.denominator, mp.mpf(hi.numerator) / hi.denominator
    vals = [mp.polyval(P, lo_ + (hi_ - lo_) * k / n) for k in range(n + 1)]
    return min(vals) if want == 'min' else max(vals)


def _rat(x, rel, up):
    """rational near x*(1+rel) (up) or x*(1-rel) (down) for x>0, short-ish."""
    y = x * (1 + rel) if up else x * (1 - rel)
    e = int(mp.floor(mp.log(abs(y), 2))) - 40
    k = mp.ceil(y / mp.mpf(2)**e) if up else mp.floor(y / mp.mpf(2)**e)
    return Fr(int(k)) * (Fr(2)**e)


def vertex_slopes(fam):
    out = []
    for v in product((Fr(0), Fr(1)), repeat=3):
        m = scale(fam.Nq, -1)
        for b, N in zip(v, fam.N):
            m = add(m, scale(N, b))
        out.append((v, deriv(m)))
    return out


def monotone_certificate(fam):
    """Returns dict with 'monotone' True/False and, if True, exact rationals G, Smax with
    m_v' - G > 0 (all 8 vertices) and Smax - S > 0 on [lo,hi]."""
    sl = vertex_slopes(fam)
    signs = [sign_on(d, fam.lo, fam.hi) for _, d in sl]
    res = {'vertex_slope_signs': {''.join(str(int(b)) for b in v): s for (v, _), s in zip(sl, signs)}}
    if not all(s == 1 for s in signs):
        res['monotone'] = False
        return res
    gmin = min(_num_extreme(d, fam.lo, fam.hi) for _, d in sl)
    G = _rat(gmin, mp.mpf('1e-3'), up=False)
    smax = _num_extreme(fam.S, fam.lo, fam.hi, want='max')
    Smax = _rat(smax, mp.mpf('1e-3'), up=True)
    okG = all(sign_on(sub(d, [G]), fam.lo, fam.hi) == 1 for _, d in sl)
    okS = sign_on(sub([Smax], fam.S), fam.lo, fam.hi) == 1
    res.update(monotone=bool(okG and okS), G=G, Smax=Smax)
    return res


def diameter_bound(cert, eps):
    return 2 * Fr(eps) * cert['Smax'] / cert['G']


def rf_deriv_sign(rf, lo, hi):
    """sign of (n/d)' on [lo,hi] via n'd - nd' (d^2>0), exact."""
    n, d = rf
    from polyq import mul
    return sign_on(sub(mul(deriv(n), d), mul(n, deriv(d))), lo, hi)
