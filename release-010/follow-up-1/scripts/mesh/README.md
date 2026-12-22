# Mesh simulation: PR #3 control and D2 test

These scripts simulate the PR #3 mesh construction and run it on two instruments:
- the PR #3 fixed six-map instrument, as a positive control;
- the D2 witness of [../../proof/D2-lower-bound.md](../../proof/D2-lower-bound.md) §3.1, as the test.

A label is one retained classical state. At input x it emits plus with probability β_x ∈ [0,1]
and keeps its state, so return is exact. At each mesh centre, β is chosen to match the output row
in value and first derivative. The remaining freedom is set to the midpoint of the feasible segment.
If no β ∈ [0,1]³ matches the derivative, the label matches value only and is recorded as order 0.

All accepted results use exact rational arithmetic. Floats only propose cell endpoints. Every cell
is certified with Sturm sequences, and every simulation is re-checked by `check.py` against the
`ApproxFeasible` / `ClassicalWitness` definitions. `check.py` does not import `mesh.py`.

## Run

Needs Python 3 with the packages in `requirements.txt` (sympy, mpmath, gmpy2). From the
`follow-up-1` folder:

```sh
python3 -m venv .venv && .venv/bin/pip install -r scripts/mesh/requirements.txt
PATH=$PWD/.venv/bin:$PATH scripts/mesh/run_all.sh mesh-out
```

Or run the parts one at a time (each writes `OUTDIR/<name>.log` and `.json`):

```sh
python3 -I -B scripts/mesh/run_sabotage.py OUTDIR   # sabotage control, ~2 min
python3 -I -B scripts/mesh/run_control.py OUTDIR    # PR #3 positive control, ~6-10 min
python3 -I -B scripts/mesh/run_d2.py OUTDIR L       # D2, literal constants, ~5 min
python3 -I -B scripts/mesh/run_d2.py OUTDIR S1      # D2, scaled schedule m = 4..1024, ~30 min
python3 -I -B scripts/mesh/run_d2.py OUTDIR S2      # D2, scaled fixed member, ε sweep, ~25 min
python3 -I -B scripts/mesh/run_d2.py OUTDIR S3      # D2, scaled c sweep, ~2 min
python3 -I -B scripts/mesh/summarize.py OUTDIR      # print the D2 tables
```

`reference-output/` holds the logs of our run. Apart from the wall-clock `secs` field, a
re-run should reproduce them exactly. The sabotage log should be byte-identical.

## Files

- `polyq.py`: exact rational polynomials and Sturm sign certificates.
- `families.py`: the PR #3 and D2 families as exact rational curves, plus the D2 quantum-admissibility checks.
  D2 uses the formulas of `verification/d2check.py` with the constants (m, u, r, D, c) left free.
  With D = 2^32 and c = 2^-320 it is literal D2. Other constants give a **scaled** family, and the Lean bound does not apply to it.
- `mesh.py`: the mesh simulator.
- `check.py`: independent exact checker (continuum certificate and full finite witness check).
- `obstruct.py`: family-wide certificates for single labels (vertex slope signs, window width).
- `run_control.py`, `run_d2.py`, `run_sabotage.py`, `summarize.py`, `common.py`: drivers.
