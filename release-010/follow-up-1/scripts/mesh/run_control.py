#!/usr/bin/env python3
"""Step 2: positive control on the PR #3 fixed instrument, u in [3/4,5/4]."""
import json, math, sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from fractions import Fraction as Fr
from families import pr3_family, pr3_cross_check
from mesh import mesh_continuum
from common import log_to, fit, finite_check_cells, certify_continuum, fstr

OUT = sys.argv[1] if len(sys.argv) > 1 else '../out'
log = log_to(f'{OUT}/control.log')
fam = pr3_family()
log('# PR #3 fixed instrument, family u in [3/4,5/4]')
log('rows positive on interval (exact Sturm):', fam.check_rows_positive())
grid = [Fr(3, 4) + Fr(j, 16) for j in range(9)]
log('cross-check of the rational rows against the resolvent definition at 9 nodes, mismatches:', pr3_cross_check(fam, grid))
res = []
uni = [fam.lo + (fam.hi - fam.lo) * Fr(j, 1000) for j in range(1001)]
plan = [('first', k) for k in (5, 6, 7, 8, 9, 10, 11)] + [('zeroth', k) for k in (3, 4, 5)]
for mode, k in plan:
    eps = Fr(1, 10**k)
    t0 = time.time()
    cells = mesh_continuum(fam, eps, mode)
    cert = certify_continuum(fam, cells, eps)
    nrows, wit = finite_check_cells(fam, cells, eps, uni)
    orders = {}
    for c in cells:
        orders[c[4]] = orders.get(c[4], 0) + 1
    r = dict(mode=mode, eps=f'1e-{k}', labels=len(cells), continuum_cert_failures=cert,
             finite_rows=nrows, witness_failures=wit, orders=orders, secs=round(time.time() - t0, 1))
    res.append(r)
    log(json.dumps(r))
summary = {}
for mode in ('first', 'best', 'zeroth'):
    pts = [(math.log10(10**int(r['eps'][3:])), math.log10(r['labels'])) for r in res if r['mode'] == mode and r['labels'] >= 20]
    if len(pts) >= 2:
        b, a = fit([p[0] for p in pts], [p[1] for p in pts])
        K = 10**a  # labels ~ K * eps^-b
        summary[mode] = dict(slope=round(b, 4), K=K, s=(K**(-2) if abs(b - 0.5) < 0.05 else None), points=len(pts))
        log(f'fit {mode}: labels ~ {K:.4g} * eps^-{b:.4f} over {len(pts)} points (labels>=20)')
json.dump(dict(runs=res, fits=summary), open(f'{OUT}/control.json', 'w'), indent=1, default=str)
ok = all(not r['continuum_cert_failures'] and not r['witness_failures'] for r in res)
log('ALL EXACT CHECKS PASSED' if ok else 'SOME EXACT CHECK FAILED')
