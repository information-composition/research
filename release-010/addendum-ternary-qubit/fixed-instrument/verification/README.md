# Exact verification

From the worktree root, run

```sh
python -I -B release-010/addendum-ternary-qubit/fixed-instrument/verification/verify_fixed_instrument.py
```

Assertions must be enabled. The script uses SymPy with exact rational and Gaussian-rational arithmetic. No floating-point, linear-programming, or semidefinite-programming results enter these checks.

- Builds all six unnormalized Choi matrices from matrix units. Checks every principal minor for positive semidefiniteness and checks the output partial traces of the three Choi sums.
- Checks normalization, the resolvent equation, and both full matrix product identities symbolically. As a control, replacing the third input's conjugation by the identity preserves its trace but breaks the minus product at $u=1/2$.
- Checks the rational input weights and the degrees of the cleared determinant entries. Certifies their specializations at $u=a$ and $u=a\zeta$, the block similarity used in the signed-matrix argument, and the exact value $\zeta+\bar\zeta=6/5$.
- At each selected budget $m$, checks positivity, normalization, the state floor, and both output products on the $3m+1$ rational rows in the theorem. It also checks a one-label obstruction on each grid. The plus-output column increases the rank of the physical input matrix, whereas a one-label output column would be a linear combination of its three columns.

Expected output with the default budgets

```text
Fixed maps: six exact Choi PSD checks and three TP checks passed
Symbolic normalization and both entire returned-state equations passed
Cleared determinant degrees, signed endpoint specializations, and lift passed
m=1: 4 distinct rational rows, 8 exact product returns, one-label rank obstruction passed
m=2: 7 distinct rational rows, 14 exact product returns, one-label rank obstruction passed
m=5: 16 distinct rational rows, 32 exact product returns, one-label rank obstruction passed
```

Pass `--m` followed by positive integers to choose other budgets. The lower bound for every real-valued classical instrument and every label count follows from the argument in [RESULTS.md](../RESULTS.md).

## Lean replay

From the formal supplement directory, run

```sh
PATH="$HOME/.elan/bin:$PATH" lake build
```

The build audits `Release010.FixedInstrument.rational_experiment` and
`Release010.fixed_instrument_unbounded`. Each depends on `propext`,
`Classical.choice`, and `Quot.sound`. [Proof outline](../LEAN_NOTES.md)
