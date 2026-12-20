import json, math, sys, time
from fractions import Fraction as Fr
from check import check_witness, witness_from_labels, certify_continuum


def log_to(path):
    f = open(path, 'a')
    def log(*a):
        s = ' '.join(str(x) for x in a)
        print(s, flush=True); f.write(s + '\n'); f.flush()
    return log


def fit(xs, ys):
    """least squares y = a + b x; returns (b, a)."""
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return b, my - b * mx


def finite_check_cells(fam, cells, eps, extra_nodes=(), tv_slack=Fr(0)):
    """Full-model exact check on a finite experiment drawn from the family: every cell endpoint and
    centre plus extra nodes; each row assigned to a cell containing it."""
    nodes = set(extra_nodes)
    for L, R, c, _, _ in cells:
        nodes.update((L, R, c))
    nodes = sorted(x for x in nodes if fam.lo <= x <= fam.hi)
    starts = [cl[0] for cl in cells]
    import bisect
    assign = []
    for x in nodes:
        k = max(0, bisect.bisect_right(starts, x) - 1)
        assign.append(k)
    rows = [fam.row(x) for x in nodes]
    nZ, B, R, qt = witness_from_labels([cl[3] for cl in cells], assign, rows)
    return len(rows), check_witness(rows, eps, nZ, B, R, qt, tv_slack=tv_slack)


def fstr(x):
    return f"{float(x):.6g}"
