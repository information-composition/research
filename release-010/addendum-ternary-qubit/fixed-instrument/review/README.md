# Exact verification

This independent review was run against commit `6f9f48a` (before the Lean section and the Theorem 2 credit edit were added), so its line numbers refer to that version of `RESULTS.md`.

Run from the worktree root with assertions enabled.

~~~sh
python -I -B release-010/addendum-ternary-qubit/fixed-instrument/review/verify_construction.py
python -I -B release-010/addendum-ternary-qubit/fixed-instrument/review/search_small_classical.py
~~~

Both checks use SymPy with exact rational and Gaussian-rational arithmetic. The universal lower bound follows from the proof reviewed in [REVIEW.md](REVIEW.md).

## Construction

[verify_construction.py](verify_construction.py) builds the six superoperator matrices and checks their Choi matrices against positive Gram decompositions. It verifies all three trace-preserving totals, both symbolic whole-product identities, the state floor, physical positivity and normalization, and the rational-function degrees and endpoints. The grid checks verify distinctness, exact returns, and the paper's physical and state margins.

Expected output

~~~text
Exact Choi Gram decompositions for six branches and trace preservation at all three inputs passed
Symbolic state floor, strictly positive normalized rows, and both full product equations passed
Degree, coprimality over C, and all three exact endpoint substitutions passed
k=2: 2 distinct exact rational rows, 4 exact product returns, all margins passed
k=3: 3 distinct exact rational rows, 6 exact product returns, all margins passed
k=4: 4 distinct exact rational rows, 8 exact product returns, all margins passed
k=5: 5 distinct exact rational rows, 10 exact product returns, all margins passed
k=6: 6 distinct exact rational rows, 12 exact product returns, all margins passed
k=7: 7 distinct exact rational rows, 14 exact product returns, all margins passed
k=10: 10 distinct exact rational rows, 20 exact product returns, all margins passed
k=13: 13 distinct exact rational rows, 26 exact product returns, all margins passed
~~~

## Small classical witnesses and exclusions

[search_small_classical.py](search_small_classical.py) verifies that its integer polynomial weights define the prescribed rows and answers one-label feasibility by exact cube-face enumeration. It checks every four-row augmented minor, exhausts the feasible deterministic-label groups and their partitions, and verifies both product returns for the reported witnesses. It also checks the polynomial interpolation and endpoint arithmetic used in the two-label exclusion in finding 10. That finding gives the argument covering arbitrary real instruments and supports at \(k=7\).

Expected output

~~~text
k=2: one label feasible; 0 nonzero four-row minors; minimum deterministic-tag witness 1, groups=((1, 2),)
k=3: one label infeasible; 0 nonzero four-row minors; minimum deterministic-tag witness 2, groups=((1,), (2, 3))
k=4: one label infeasible; 1 nonzero four-row minors; minimum deterministic-tag witness 2, groups=((1, 2), (3, 4))
k=5: one label infeasible; 5 nonzero four-row minors; minimum deterministic-tag witness 2, groups=((1, 2, 3), (4, 5))
k=6: one label infeasible; 15 nonzero four-row minors; minimum deterministic-tag witness 3, groups=((1, 2), (3, 4), (5, 6))
k=7: one label infeasible; 35 nonzero four-row minors; minimum deterministic-tag witness 3, groups=((1, 2, 3), (4, 5), (6, 7))
k=7, irreducible two-label total: degree-six interpolation and exact 7/5 radius contradiction passed
~~~
