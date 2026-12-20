#!/usr/bin/env python3
"""Print the D2 tables from out/*.json / out/*.log."""
import json, glob, sys
OUT = sys.argv[1] if len(sys.argv) > 1 else 'out'
recs = []
for fn in sorted(glob.glob(f'{OUT}/d2_*.log')):
    for l in open(fn):
        if l.startswith('{'):
            recs.append(json.loads(l))
print('| family | m | u | r | c | δ | quantum admissible | first-order label exists | ε | rows (clusters) | mesh labels | labels spanning 2 clusters | singleton lower bound on experiment | exact witness check | below m? |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
for r in recs:
    if 'runs' not in r:
        continue
    for x in r['runs']:
        e = x['experiment']
        below = x.get('BELOW_m')
        print(f"| {r['family']} | {r['m']} | {r['u']} | {r['r']} | {r['c']} | {r['delta']} | {r.get('quantum_admissibility')} | {r['first_order_label_exists_anywhere']} | {x['eps']} | {e['rows']} ({e['clusters']}{' sampled' if r['literal'] else ''}) | {e['labels']} | {e['labels_spanning_two_clusters']} | {x.get('singleton_lower_bound_experiment')} | {'PASS' if not e['witness_failures'] else e['witness_failures']} | {'n/a (sampled)' if below is None else ('**YES**' if below else 'no')} |")
print()
print('| family | m | c | ε | continuum labels (mesh) | labels / m | proven singleton floor | floor / m | log2(floor) | exact cert | orders |')
print('|---|---|---|---|---|---|---|---|---|---|---|')
for r in recs:
    if 'runs' not in r:
        continue
    for x in r['runs']:
        c = x.get('continuum')
        if c:
            print(f"| {r['family']} | {r['m']} | {r['c']} | {x['eps']} | {c['labels']} | {c['over_m']:.2f} | {c['lower_bound']} | {x['continuum_lower_bound_over_m']:.2f} | {x['singleton_lower_bound_continuum_log2']:.2f} | {'PASS' if not c['cert_failures'] and not c['witness_failures'] else 'FAIL'} | {c['orders']} |")
        elif r['literal']:
            print(f"| {r['family']} | {r['m']} | {r['c']} | {x['eps']} | not enumerable | | | {x['continuum_lower_bound_over_m']:.3g} | {x['singleton_lower_bound_continuum_log2']:.2f} | | |")
print()
for r in recs:
    if 'labels' in r and 'runs' not in r:
        print(f"| m={r['m']} | {r['eps']} | {r['labels']} | {r['lower_bound']} | {r['s_eff']:.4g} | {'PASS' if not r['cert_failures'] and not r['witness_failures'] else 'FAIL'} | {r['orders']} |")
