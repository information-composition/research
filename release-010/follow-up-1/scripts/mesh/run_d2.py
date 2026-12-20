#!/usr/bin/env python3
"""Step 3: Erald's mesh applied to the D2 instrument (PR #5, proof/D2-lower-bound.md section 3).

Part L  LITERAL D2 constants (D=2^32, c=2^-320), exact rationals, at three D2 parameter choices.
        The 6m rows cannot be enumerated (m >= 2^130), so: exact family-wide certificates on the
        whole interval [u/4,u/2], plus the mesh + full exact witness check on sampled clusters.
Part S  SCALED family: identical formulas, constants D=2^8, c=2^-12 (or swept), schedule
        u = 2^-8 m^(-1/2), r = 1 (so Lambda = 1 as on the corollary schedule).  Every row of the
        6m-row experiment is enumerated and the mesh is checked exactly; continuum meshes too.
        THE LEAN BOUND DOES NOT APPLY TO SCALED CONSTANTS.
usage: run_d2.py OUTDIR [PARTS] [quick]     PARTS: comma list of L,S1,S2,S3 (default all)
Each part writes OUTDIR/d2_<part>.log and OUTDIR/d2_<part>.json.
"""
import json, math, sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from fractions import Fraction as Fr
import sympy as sp
from families import d2_params, d2_family, d2_experiment_nodes, d2_quantum_admissible, _fr
from obstruct import monotone_certificate, diameter_bound, rf_deriv_sign
from mesh import mesh_points, mesh_continuum, label_at
from check import check_witness, witness_from_labels, certify_continuum
from common import log_to, fit, finite_check_cells
from polyq import sub, scale, add, mul, deriv, sign_on, ev

OUT = sys.argv[1] if len(sys.argv) > 1 else '../out'
QUICK = 'quick' in sys.argv[2:]
PARTS = next((a.split(',') for a in sys.argv[2:] if a != 'quick'), ['L', 'S1', 'S2', 'S3'])
TAG = '_'.join(PARTS) if len(PARTS) < 4 else 'all'
log = log_to(f'{OUT}/d2_{TAG}.log')
RESULTS = {'literal': [], 'scaled_schedule': [], 'scaled_eps_sweep': [], 'scaled_c_sweep': []}


def save():
    json.dump(RESULTS, open(f'{OUT}/d2_{TAG}.json', 'w'), indent=1, default=str)


def lg2(x):
    x = Fr(x)
    return math.log2(x.numerator) - math.log2(x.denominator)


def uniform_cluster_cover(fam):
    """D2-specific exact bound used for literal m: the fallback label at a centre tc is
    (0,1,g2(tc)) and its error is (g2(tc)-g2(t)) N3/S; certify |g2'| <= 1/8 and N3/S <= 2/3 on the
    interval, so on a cluster of half-width delta/8 the error is <= delta/96."""
    n, d = fam.meta['rf']['g2']
    dg = sub(mul(deriv(n), d), mul(n, deriv(d)))      # g2' * d^2
    d2 = mul(d, d)
    ok1 = sign_on(add(scale(d2, Fr(1, 8)), dg), fam.lo, fam.hi) == 1 and sign_on(dg, fam.lo, fam.hi) == -1
    ok2 = sign_on(sub(scale(fam.S, Fr(2, 3)), fam.N[2]), fam.lo, fam.hi) == 1
    return bool(ok1 and ok2)


def experiment(fam, P, eps, clusters, sample=None):
    """Run the mesh on the experiment rows (all clusters, or a sample) and check exactly."""
    idx = list(range(len(clusters))) if sample is None else sample
    nodes = [t for k in idx for t in clusters[k]]
    nodes_sorted, labels = mesh_points(fam, nodes, eps, 'first')
    rows = [fam.row(t) for t in nodes_sorted]
    assign = [0] * len(rows)
    for z, (_, _, _, cover) in enumerate(labels):
        for i in cover:
            assign[i] = z
    nZ, B, R, qt = witness_from_labels([lb[1] for lb in labels], assign, rows)
    wit = check_witness(rows, eps, nZ, B, R, qt)
    orders = sorted({lb[2] for lb in labels})
    # does any label serve rows of two different clusters?
    clus_of = {}
    for k in idx:
        for t in clusters[k]:
            clus_of[t] = k
    multi = sum(1 for lb in labels if len({clus_of[nodes_sorted[i]] for i in lb[3]}) > 1)
    # label at each centre is (0,1,g2(centre))?
    g2 = fam.meta['rf']['g2']
    fallback_form = all(lb[1][0] == 0 and lb[1][1] == 1 and lb[1][2] == ev(g2[0], lb[0]) / ev(g2[1], lb[0]) for lb in labels)
    return dict(clusters=len(idx), rows=len(rows), labels=len(labels), witness_failures=wit,
                label_orders=orders, labels_spanning_two_clusters=multi, labels_are_0_1_g2=fallback_form)


def member(P, eps_factors=(1, Fr(1, 8)), sample=None, continuum=False, admissibility=True, tag=''):
    t0 = time.time()
    fam = d2_family(P)
    m, u, delta = int(P['m']), _fr(P['u']), _fr(P['delta'])
    rec = dict(tag=tag, family=fam.name, literal=P['literal'], m=f"2^{lg2(m):.4g}" if m > 4096 else m,
               log2m=lg2(m), u=f"2^{lg2(u):.4g}", r=P['r'], D=f"2^{lg2(_fr(P['D'])):.4g}",
               c=f"2^{lg2(_fr(P['c'])):.4g}", delta=f"2^{lg2(delta):.6g}", Lambda=str(P['Lam']))
    rec['rows_positive_on_[u/4,u/2]'] = all(fam.check_rows_positive().values())
    if admissibility:
        fails, passes = d2_quantum_admissible(P)
        rec['quantum_admissibility'] = 'PASS (%d checks)' % len(passes) if not fails else {'FAIL': fails}
    rec['sign_certificate_A1up_A2down_g2down'] = {k: rf_deriv_sign(fam.meta['rf'][k], fam.lo, fam.hi) for k in ('A1', 'A2', 'g2')}
    cert = monotone_certificate(fam)
    rec['all_8_vertex_slopes_positive'] = cert['monotone']
    rec['first_order_label_exists_anywhere'] = not cert['monotone']
    rec['uniform_cluster_cover_cert'] = uniform_cluster_cover(fam)
    clusters = d2_experiment_nodes(P) if sample is None or m <= 10**6 else None
    if clusters is None:   # literal: build only sampled clusters
        cell = (u / 4) / m
        clusters = {k: [u / 4 + cell * (k + Fr(1, 2)) + (2 * j - 5) * delta / 40 for j in range(6)] for k in sample}
    gap = (u / 4) / m - delta / 4          # exact minimal distance between rows of different clusters
    rec['runs'] = []
    for f in eps_factors:
        eps = delta * f
        W = diameter_bound(cert, eps) if cert['monotone'] else None
        r = dict(eps=f"delta*{f}", W_over_eps=float(W / eps) if W else None)
        if W:
            r['singleton_lower_bound_experiment'] = (f"m = {rec['m']}" if gap > W else 'none (gap<=W)')
            r['singleton_lower_bound_continuum_log2'] = lg2((fam.hi - fam.lo) / W)
            r['continuum_lower_bound_over_m'] = float((fam.hi - fam.lo) / W / m)
        e = experiment(fam, P, eps, clusters, sample)
        r['experiment'] = e
        if sample is None:
            r['mesh_labels_vs_m'] = f"{e['labels']} vs m={m}"
            r['BELOW_m'] = e['labels'] < m
        if continuum:
            cells = mesh_continuum(fam, eps, 'first')
            cc = certify_continuum(fam, cells, eps)
            nrows, wit = finite_check_cells(fam, cells, eps)
            r['continuum'] = dict(labels=len(cells), over_m=len(cells) / m, cert_failures=cc,
                                  finite_rows=nrows, witness_failures=wit,
                                  orders=sorted({c[4] for c in cells}),
                                  lower_bound=math.ceil((fam.hi - fam.lo) / W) if W else None)
        rec['runs'].append(r)
    rec['readme_formula_c^-1/2*m_log2'] = lg2(m) - lg2(_fr(P['c'])) / 2
    rec['secs'] = round(time.time() - t0, 1)
    log(json.dumps(rec, default=str))
    return rec


log('=' * 30, 'PART L: LITERAL D2 constants D=2^32, c=2^-320')
for m, u, r in ([] if 'L' not in PARTS else  [(2**130, Fr(1, 2**65), 1), (2**200, Fr(1, 2**100), 1), (2**192, Fr(1, 2**96), 2)]):
    P = d2_params(m, sp.Rational(u.numerator, u.denominator), r)
    assert P['literal']
    RESULTS['literal'].append(member(P, sample=[0, 1, 2, m // 2, m - 3, m - 2, m - 1], tag='literal'))
    save()

SD, SC, U0 = 2**8, Fr(1, 2**12), Fr(1, 2**8)
def sparams(m, c=SC, D=SD):
    k = int(round(math.log(m, 4)))
    assert 4**k == m
    u = U0 / 2**k                       # 2^-8 m^-1/2, rational
    return d2_params(m, sp.Rational(u.numerator, u.denominator), 1, D=D, c=sp.Rational(c.numerator, c.denominator))

log('=' * 30, 'PART S1: SCALED schedule, D=2^8, c=2^-12, u=2^-8 m^-1/2, r=1')
for m in ([] if 'S1' not in PARTS else [4, 16, 64] if QUICK else [4, 16, 64, 256, 1024]):
    RESULTS["scaled_schedule"].append(member(sparams(m), continuum=(m <= 16), tag='scaled'))
    save()

def part_s2():
  log('=' * 30, 'PART S2: SCALED fixed member m=4, eps -> 0 on the continuum [u/4,u/2]')
  P = sparams(4)
  fam = d2_family(P); delta = _fr(P['delta']); cert = monotone_certificate(fam)
  pts = []
  for f in ([1, Fr(1, 4)] if QUICK else [1, Fr(1, 2), Fr(1, 4), Fr(1, 8), Fr(1, 16), Fr(1, 32)]):
      eps = delta * f
      cells = mesh_continuum(fam, eps, 'first')
      cc = certify_continuum(fam, cells, eps)
      nrows, wit = finite_check_cells(fam, cells, eps)
      rec = dict(m=4, eps=f'delta*{f}', labels=len(cells), cert_failures=cc, finite_rows=nrows, witness_failures=wit,
                 orders=sorted({c[4] for c in cells}), lower_bound=math.ceil((fam.hi - fam.lo) / diameter_bound(cert, eps)),
                 s_eff=float(1 / (eps * len(cells)**2)))
      RESULTS['scaled_eps_sweep'].append(rec); log(json.dumps(rec, default=str)); save()
      pts.append((math.log10(1 / float(eps)), math.log10(len(cells))))
  b, a = fit([p[0] for p in pts], [p[1] for p in pts])
  RESULTS['scaled_eps_sweep_fit'] = dict(slope=b, intercept=a)
  log(f'fit fixed member m=4: labels ~ eps^-{b:.4f}'); save()

if 'S2' in PARTS:
    part_s2()

log('=' * 30, 'PART S3: SCALED m=64, sweep c (constants outside D2 when c is large)')
for c in ([] if 'S3' not in PARTS else [Fr(1, 2**4), Fr(1, 2**8)] if QUICK else [Fr(1, 2**2), Fr(1, 2**4), Fr(1, 2**6), Fr(1, 2**8), Fr(1, 2**16), Fr(1, 2**24)]):
    RESULTS['scaled_c_sweep'].append(member(sparams(64, c=c), eps_factors=(1,), continuum=(c >= Fr(1, 2**8)), tag='c-sweep'))
    save()
log('DONE run_d2')
