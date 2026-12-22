#!/usr/bin/env python3
"""Step 5: sabotage controls.  Each sabotaged simulation must be REJECTED by the exact checker;
the first one is also shown to PASS when the checker itself is broken (tv_slack), so the check is
load-bearing."""
import json, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from fractions import Fraction as Fr
import sympy as sp
from families import pr3_family, d2_params, d2_family, d2_experiment_nodes, _fr
from mesh import mesh_continuum, mesh_points, err_poly
from check import check_witness, witness_from_labels, certify_continuum
from common import log_to, finite_check_cells

OUT = sys.argv[1] if len(sys.argv) > 1 else '../out'
log = log_to(f'{OUT}/sabotage.log')
fam = pr3_family()
eps = Fr(1, 10**6)
res = {}

# S0 honest baseline
cells = mesh_continuum(fam, eps, 'first')
res['S0 honest mesh, eps=1e-6'] = dict(labels=len(cells), continuum=certify_continuum(fam, cells, eps),
                                       finite=finite_check_cells(fam, cells, eps)[1])

# S1 construction allowed TV slightly above eps (built at eps*(1+1e-3)), checked at eps
bad_eps = eps * (1 + Fr(1, 1000))
cells_bad = mesh_continuum(fam, bad_eps, 'first')
res['S1 built at eps(1+1e-3), real checker'] = dict(labels=len(cells_bad), continuum=certify_continuum(fam, cells_bad, eps),
                                                    finite=finite_check_cells(fam, cells_bad, eps)[1])
res['S1 same, BROKEN checker (accepts TV<=eps(1+1e-3))'] = dict(
    continuum=certify_continuum(fam, cells_bad, eps, tv_slack=eps / 1000),
    finite=finite_check_cells(fam, cells_bad, eps, tv_slack=eps / 1000)[1])
# tiny overshoot: 1e-12 relative
cells_tiny = mesh_continuum(fam, eps * (1 + Fr(1, 10**12)), 'first')
res['S1b built at eps(1+1e-12), real checker'] = dict(continuum=certify_continuum(fam, cells_tiny, eps),
                                                      finite=finite_check_cells(fam, cells_tiny, eps)[1])

# Build a finite honest witness to corrupt
import bisect
nodes = sorted({x for L, R, c, _, _ in cells for x in (L, R, c)})
starts = [cl[0] for cl in cells]
assign = [max(0, bisect.bisect_right(starts, x) - 1) for x in nodes]
rows = [fam.row(x) for x in nodes]
nZ, B, R, qt = witness_from_labels([cl[3] for cl in cells], assign, rows)
res['S2 honest finite witness'] = check_witness(rows, eps, nZ, B, R, qt)

# S3 break exact return: label 0's minus branch at input 0 moves to label 1 (still column stochastic)
import copy
B3 = copy.deepcopy(B)
v = B3[(1, 0)].pop((0, 0)); B3[(1, 0)][(1, 0)] = v
res['S3 minus branch of label 0 jumps to label 1 (return broken)'] = check_witness(rows, eps, nZ, B3, R, qt)

# S4 break stochasticity by 10^-30
B4 = copy.deepcopy(B)
B4[(0, 1)][(2, 2)] = B4[(0, 1)][(2, 2)] + Fr(1, 10**30)
res['S4 one entry +1e-30 (not column stochastic)'] = check_witness(rows, eps, nZ, B4, R, qt)

# S5 correlated return: helper state reported as mixture but output computed for one label
R5 = copy.deepcopy(R); R5[0] = {assign[0]: Fr(1, 2), (assign[0] + 1) % nZ: Fr(1, 2)}
res['S5 row 0 state mixed over two labels with different betas'] = check_witness(rows, eps, nZ, B, R5, qt)

# S6 D2 scaled: force one label to serve two adjacent clusters
P = d2_params(16, sp.Rational(1, 2**10), 1, D=2**8, c=sp.Rational(1, 2**12))
f2 = d2_family(P); delta = _fr(P['delta'])
cl = d2_experiment_nodes(P)
nodes2 = cl[0] + cl[1]
ns, labels = mesh_points(f2, nodes2, delta, 'first')
rows2 = [f2.row(t) for t in ns]
honest_assign = [0] * len(ns)
for z, lb in enumerate(labels):
    for i in lb[3]:
        honest_assign[i] = z
n0, B0, R0, q0 = witness_from_labels([lb[1] for lb in labels], honest_assign, rows2)
res['S6a D2-SCALED m=16 two clusters, honest mesh'] = dict(labels=len(labels), check=check_witness(rows2, delta, n0, B0, R0, q0))
merged = [0] * len(ns)
n1, B1, R1, q1 = witness_from_labels([labels[0][1]], merged, rows2)
res['S6b same rows, one label for both clusters'] = check_witness(rows2, delta, n1, B1, R1, q1)

for k, v in res.items():
    log(f'{k}: {json.dumps(v, default=str)}')
expect_pass = ['S0 honest mesh, eps=1e-6', 'S2 honest finite witness', 'S6a D2-SCALED m=16 two clusters, honest mesh',
               'S1 same, BROKEN checker (accepts TV<=eps(1+1e-3))']
def failed(v):
    if isinstance(v, dict) and ('continuum' in v or 'check' in v or 'finite' in v):
        return any(bool(v.get(k)) for k in ('continuum', 'finite', 'check'))
    return bool(v)
verdict = all((not failed(res[k])) if k in expect_pass else failed(res[k]) for k in res)
log('SABOTAGE CONTROL', 'OK: every sabotage rejected, every honest run accepted' if verdict else 'PROBLEM')
json.dump(res, open(f'{OUT}/sabotage.json', 'w'), indent=1, default=str)
