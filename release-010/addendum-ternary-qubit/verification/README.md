# Exact verification — Release 010 addendum (three-input qubit)

    python -m pip install -r requirements.txt
    python -I -B run_all.py

Do not run with `-O` (it disables assertions). Each checker runs in its own isolated interpreter and the driver stops on the first failure. Replayed with Python 3.12.3, SymPy 1.14.0, python-flint 0.9.0; output in [replay.txt](replay.txt).

| Script | Finite check |
|---|---|
| verify_ternary_qubit.py | Theorem 1: symbolic stationary equation, outcome pencil, full product return, rank-7 obstruction; six Choi margins and TP at the tuning endpoint; exact nine-node distance certificates for m = 1, 2, 5 |
| verify_ternary_exact_cost.py | Theorem 2: exact minimum M = ⌈k/3⌉ on the explicit family for k = 1, 3, 4, 7, 10, 13, 16 |
| verify_ternary_alt_construction.py | Alternative construction ([alt_construction.md](../alt_construction.md)): stationarity, product identities, 24 Choi margins, nine-node minors |
| independent_check.py | Re-derivation of Theorem 1 written without the other scripts; includes a negative control (dropping the `t·B₁` term must break the pencil) |

The universal claims (no classical helper on ≤ m labels) are proved in [note.md](../note.md), not by these scripts. A deliberately broken checker makes `run_all.py` exit nonzero.
