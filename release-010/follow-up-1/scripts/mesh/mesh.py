"""Erald's mesh: exact-return classical labels that match the output row and its first derivative
at a centre, placed on a mesh covering the family.

A label is one retained classical state z (a singleton closed class): at physical input x it emits
plus with probability beta_x in [0,1] and keeps z.  Then sum_x p(x) B_{y,x} e_z = qtilde(y) e_z
holds exactly with qtilde(+) = <p, beta>, so return is exact and independent by construction; the
only approximation is TV = |<p(theta),beta> - q(theta)|.

Modes for choosing beta at centre theta0 (all exact rational arithmetic):
  'first'  value + first derivative matched; remaining freedom: midpoint of the feasible segment
           (Erald's description).  If no beta in [0,1]^3 matches the derivative, falls back to
           'value + least slope mismatch' and records order 0.
  'best'   value + first derivative matched, remaining freedom used to minimise |curvature|
           (may reach second order where the box allows).
  'zeroth' value only, beta = q(theta0)(1,1,1)  (ablation: the plain midpoint construction).
Floats (mpmath) are only used to *propose* cell endpoints; every accepted cell is certified exactly
by Sturm sequences in polyq, and every simulation is re-checked by check.py.
"""
from fractions import Fraction as Fr
from itertools import product, combinations
import mpmath as mp
from polyq import add, sub, scale, deriv, ev, sign_on, trim

BOX = (Fr(0), Fr(1))


def _solve(M, b):
    """exact Gaussian elimination, square; None if singular."""
    n = len(M)
    A = [list(M[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [A[r][k] - f * A[c][k] for k in range(n + 1)]
    return [A[i][n] / A[i][i] for i in range(n)]


def box_vertices(Aeq, beq, nx=3):
    """vertices of {beta in [0,1]^nx : Aeq beta = beq} (generic position)."""
    k = len(Aeq)
    out = set()
    for free in combinations(range(nx), k):
        fixed = [i for i in range(nx) if i not in free]
        for vals in product(BOX, repeat=len(fixed)):
            M = [[row[i] for i in free] for row in Aeq]
            rhs = [beq[r] - sum(Aeq[r][i] * v for i, v in zip(fixed, vals)) for r in range(k)]
            sol = _solve(M, rhs) if k else []
            if sol is None or any(s < 0 or s > 1 for s in sol):
                continue
            beta = [None] * nx
            for i, v in zip(fixed, vals):
                beta[i] = v
            for i, s in zip(free, sol):
                beta[i] = s
            out.add(tuple(beta))
    return sorted(out)


def jets(fam, th, order=2):
    """values of N_x^(k)(th), Nq^(k)(th) for k=0..order."""
    res = []
    Ns = [list(n) for n in fam.N]; q = list(fam.Nq)
    for k in range(order + 1):
        res.append(([ev(n, th) for n in Ns], ev(q, th)))
        Ns = [deriv(n) for n in Ns]; q = deriv(q)
    return res


def label_at(fam, th, mode='first'):
    J = jets(fam, th, 2)
    lin = lambda k, beta: sum(b * a for b, a in zip(beta, J[k][0])) - J[k][1]
    if mode == 'zeroth':
        s = sum(J[0][0])
        qv = J[0][1] / s
        return (qv, qv, qv), 0
    seg = box_vertices([J[0][0], J[1][0]], [J[0][1], J[1][1]])
    if seg:
        if mode == 'first':
            beta = tuple(sum(v[i] for v in seg) / len(seg) for i in range(3))
            return beta, 1
        # mode best: minimise |curvature| on the segment
        cv = [lin(2, v) for v in seg]
        if min(cv) <= 0 <= max(cv):
            v2 = box_vertices([J[0][0], J[1][0], J[2][0]], [J[0][1], J[1][1], J[2][1]])
            if v2:
                return v2[0], 2
        return min(seg, key=lambda v: abs(lin(2, v))), 1
    # derivative cannot be matched by any stochastic label: best slope with value matched
    poly = box_vertices([J[0][0]], [J[0][1]])
    assert poly, "value match always feasible for a probability target"
    return min(poly, key=lambda v: abs(lin(1, v))), 0


def err_poly(fam, beta):
    """numerator n with  TV-signed error = n/S."""
    n = scale(fam.Nq, -1)
    for b, N in zip(beta, fam.N):
        n = add(n, scale(N, b))
    return n


def cell_ok(fam, n, eps, L, R):
    """exact: -eps*S < n < eps*S on all of [L,R] (S>0 is certified once per family)."""
    eS = scale(fam.S, eps)
    return sign_on(sub(eS, n), L, R) == 1 and sign_on(add(eS, n), L, R) == 1


# ------------------------------------------------------------------ numerics (proposals only)
def _mpoly(p):
    return [mp.mpf(a.numerator) / a.denominator for a in reversed(p)]   # high->low for polyval


class _Num:
    def __init__(self, fam, n, eps):
        self.n = _mpoly(n); self.S = _mpoly(fam.S); self.eps = mp.mpf(eps.numerator) / eps.denominator

    def bad(self, x):
        return abs(mp.polyval(self.n, x) / mp.polyval(self.S, x)) > self.eps


def _mp(x):
    if isinstance(x, Fr):
        return mp.mpf(x.numerator) / x.denominator
    return mp.mpf(x)


def _edge(num, c, direction, limit, step):
    """first x from c in direction with |err|>eps (bisection), or limit."""
    c = mp.mpf(c.numerator) / c.denominator
    lim = mp.mpf(limit.numerator) / limit.denominator
    a, h = c, _mp(step)
    while True:
        b = c + direction * h
        if (direction > 0 and b >= lim) or (direction < 0 and b <= lim):
            if not num.bad(lim):
                return lim, True
            b = lim
            break
        if num.bad(b):
            break
        a, h = b, h * 2
    for _ in range(48):
        mid = (a + b) / 2
        if num.bad(mid):
            b = mid
        else:
            a = mid
    return a, False


def _to_fr(x, below=True, res=200):
    """dyadic rational with 2^-res resolution, rounded down (or up)."""
    k = mp.floor(x * mp.mpf(2)**res) if below else mp.ceil(x * mp.mpf(2)**res)
    return Fr(int(k), 2**res)


def _res(w):
    """resolution: ~2^-30 of the current cell width."""
    w = Fr(w)
    return max(8, w.denominator.bit_length() - w.numerator.bit_length() + 30)


def mesh_continuum(fam, eps, mode='first', prec=200, maxcells=10**7, log=None):
    """Greedy mesh on [lo,hi].  Returns list of cells (L, R, centre, beta, order), each certified."""
    mp.mp.prec = prec
    eps = Fr(eps)
    cells = []
    L = fam.lo
    w = None
    while L < fam.hi:
        if w is None:
            beta, _ = label_at(fam, L, mode)
            num = _Num(fam, err_poly(fam, beta), eps)
            r, _ = _edge(num, L, +1, fam.hi, (fam.hi - fam.lo) / 2**40)
            w = _to_fr(r) - L
            w = max(w, (fam.hi - fam.lo) / 2**60)
        # choose the centre: largest c with left edge <= L (bracket + bisection on rationals)
        def left_edge(c):
            beta, order = label_at(fam, c, mode)
            num = _Num(fam, err_poly(fam, beta), eps)
            le, hitL = _edge(num, c, -1, L, (c - L) / 8 if c > L else w / 8)
            return le, hitL, beta, order, num
        lo_c, hi_c = L, min(L + w, fam.hi)
        best = None
        le, hitL, beta, order, num = left_edge(hi_c)
        if hitL:
            best = (hi_c, beta, order, num)
            # can we go further? (wide cells, e.g. a constant label covers all)
            while hi_c < fam.hi:
                cand = min(L + (hi_c - L) * 2, fam.hi)
                le, hitL, beta, order, num = left_edge(cand)
                if not hitL:
                    lo_c, hi_c = hi_c, cand
                    break
                best = (cand, beta, order, num); lo_c = hi_c = cand
        if best is None or best[0] < hi_c:
            for _ in range(40):
                mid = (lo_c + hi_c) / 2
                le, hitL, beta, order, num = left_edge(mid)
                if hitL:
                    lo_c, best = mid, (mid, beta, order, num)
                else:
                    hi_c = mid
                if hi_c - lo_c < (hi_c - L) / 2**12:
                    break
            if best is None or best[0] == L:
                best = (L,) + label_at(fam, L, mode) + (None,)
                best = (L, best[1], best[2], _Num(fam, err_poly(fam, best[1]), eps))
        c, beta, order, num = best
        for attempt in range(60):
            r, hitR = _edge(num, c, +1, fam.hi, (c - L) / 4 if c > L else w / 8)
            R = fam.hi if hitR else min(_to_fr(r, res=_res(w)), fam.hi)
            n = err_poly(fam, beta)
            tries, good = 0, True
            while not cell_ok(fam, n, eps, L, R):
                R = c + (R - c) * Fr(7, 8) if R > c + (c - L) / 64 else L + (R - L) * Fr(7, 8)
                tries += 1
                if tries > 200 or R <= L:
                    good = False
                    break
            if good:
                break
            # the label at this centre does not reach back to L (label choice can jump with the
            # centre, e.g. mode 'best' switching between 1st and 2nd order): pull the centre back
            c = L + (c - L) / 2 if attempt < 59 else L
            beta, order = label_at(fam, c, mode)
            num = _Num(fam, err_poly(fam, beta), eps)
        else:
            raise RuntimeError(f"could not certify a cell at L={float(L)}")
        cells.append((L, R, c, beta, order))
        w = max((R - L), (fam.hi - fam.lo) / 2**60)
        L = R
        if len(cells) > maxcells:
            raise RuntimeError("too many cells")
        if log and len(cells) % 500 == 0:
            log(f"   ... {len(cells)} cells, at {float((L-fam.lo)/(fam.hi-fam.lo)):.4f} of the interval")
    return cells


def mesh_points(fam, nodes, eps, mode='first', iters=60):
    """Greedy mesh on a finite sorted list of nodes (exact arithmetic throughout).
    Returns list of (centre, beta, order, [node indices])."""
    eps = Fr(eps)
    nodes = sorted(nodes)
    rowerr = lambda beta, th: (sum(b * ev(N, th) for b, N in zip(beta, fam.N)) - ev(fam.Nq, th)) / ev(fam.S, th)
    labels = []
    i = 0
    while i < len(nodes):
        ti = nodes[i]
        # push the centre right while node i stays covered; bracket by the next nodes
        lo_c = ti
        beta, order = label_at(fam, ti, mode)
        best = (ti, beta, order)
        j_hi = len(nodes) - 1
        hi_c = nodes[j_hi]
        b2, o2 = label_at(fam, hi_c, mode)
        if abs(rowerr(b2, ti)) <= eps:
            best = (hi_c, b2, o2)
        else:
            for _ in range(iters):
                mid = (lo_c + hi_c) / 2
                b2, o2 = label_at(fam, mid, mode)
                if abs(rowerr(b2, ti)) <= eps:
                    lo_c, best = mid, (mid, b2, o2)
                else:
                    hi_c = mid
        c, beta, order = best
        cover = [i]
        k = i + 1
        while k < len(nodes) and abs(rowerr(beta, nodes[k])) <= eps:
            cover.append(k); k += 1
        labels.append((c, beta, order, cover))
        i = k
    return nodes, labels
