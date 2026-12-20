"""Independent exact checker for the frozen model (formal/CatalystSize/Approximate.lean,
ApproxFeasible + Normalized.lean ClassicalWitness).  Does not import mesh.py.

A simulation is: finite label set Z = range(nZ); sparse nonnegative matrices B[(y,x)] with
(destination j, origin k) entries; probability columns R[i] on Z; approximate output rows qt[i]
on Y = (plus=0, minus=1).  Checked exactly (Fractions):
  outcome_nonneg, column_stochastic (sum_y sum_j B[y,x][j,k] = 1 for every x,k),
  state_nonneg/state_sum, ProbabilityRows(qt), product_return
      sum_x p_i(x) (B[y,x] R_i) = qt_i(y) R_i   for every i, y   (vector identity, exact),
  per-row TV |qt_i(+) - q_i(+)| <= eps   (no averaging),
and the target rows themselves are strictly positive and normalized.
"""
from fractions import Fraction as Fr
from polyq import add, scale, sub, sign_on


def check_witness(rows, eps, nZ, B, R, qt, X=3, Y=2, tv_slack=Fr(0)):
    """rows: list of (p tuple, qplus).  tv_slack only exists for the sabotage control."""
    F = {}
    def bad(k):
        F[k] = F.get(k, 0) + 1
    if nZ < 1:
        bad('empty label set')
    for (y, x), M in B.items():
        for (j, k), val in M.items():
            if not (0 <= j < nZ and 0 <= k < nZ):
                bad('index out of range')
            if val < 0:
                bad('outcome_nonneg')
    for x in range(X):
        colsum = {}
        for y in range(Y):
            for (j, k), val in B.get((y, x), {}).items():
                colsum[k] = colsum.get(k, Fr(0)) + val
        for k in range(nZ):
            if colsum.get(k, Fr(0)) != 1:
                bad('column_stochastic')
    for i, (p, qp) in enumerate(rows):
        if not (all(v > 0 for v in p) and sum(p) == 1 and 0 < qp < 1):
            bad('target row not strictly positive normalized')
        Ri = R[i]
        if any(v < 0 for v in Ri.values()) or sum(Ri.values()) != 1 or any(not 0 <= z < nZ for z in Ri):
            bad('state probability column')
        q = qt[i]
        if len(q) != Y or any(v < 0 for v in q) or sum(q) != 1:
            bad('ProbabilityRows(qtilde)')
        for y in range(Y):
            out = {}
            for x in range(X):
                for (j, k), val in B.get((y, x), {}).items():
                    if k in Ri:
                        out[j] = out.get(j, Fr(0)) + p[x] * val * Ri[k]
            target = {z: q[y] * v for z, v in Ri.items()}
            keys = set(out) | set(target)
            if any(out.get(z, Fr(0)) != target.get(z, Fr(0)) for z in keys):
                bad('product_return')
        if abs(q[0] - qp) > eps + tv_slack:
            bad('per-row TV > eps')
    return F


def witness_from_labels(betas, assign, rows):
    """Build (nZ, B, R, qt) for singleton labels: label z emits plus w.p. betas[z][x] at input x."""
    nZ = len(betas)
    B = {(y, x): {} for y in range(2) for x in range(3)}
    for z, beta in enumerate(betas):
        for x in range(3):
            if beta[x] != 0:
                B[(0, x)][(z, z)] = beta[x]
            if beta[x] != 1:
                B[(1, x)][(z, z)] = 1 - beta[x]
    R = [{assign[i]: Fr(1)} for i in range(len(rows))]
    qt = []
    for i, (p, _) in enumerate(rows):
        qp = sum(a * b for a, b in zip(p, betas[assign[i]]))
        qt.append((qp, 1 - qp))
    return nZ, B, R, qt


def certify_continuum(fam, cells, eps, tv_slack=Fr(0)):
    """Exact certificate that the cells cover [lo,hi] and each label keeps |err| <= eps on its cell.
    Recomputes the error polynomial from beta and the family (independent of mesh.py)."""
    F = {}
    def bad(k):
        F[k] = F.get(k, 0) + 1
    if sign_on(fam.S, fam.lo, fam.hi) != 1:
        bad('normalizer S not positive')
    if not cells or cells[0][0] != fam.lo or cells[-1][1] != fam.hi:
        bad('cells do not reach both ends')
    for (L, R, c, beta, _), nxt in zip(cells, cells[1:] + [None]):
        if nxt is not None and nxt[0] != R:
            bad('gap between cells')
        if not L < R:
            bad('empty cell')
        if any(not 0 <= b <= 1 for b in beta):
            bad('beta outside [0,1]')
        n = scale(fam.Nq, -1)
        for b, N in zip(beta, fam.N):
            n = add(n, scale(N, b))
        eS = scale(fam.S, Fr(eps) + tv_slack)
        if sign_on(sub(eS, n), L, R) != 1 or sign_on(add(eS, n), L, R) != 1:
            bad('continuum |err| > eps on a cell')
    return F
