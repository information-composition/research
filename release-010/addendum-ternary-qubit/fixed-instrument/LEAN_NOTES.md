STATUS: FORMALIZED

# Fixed normalized ternary instrument in Lean

Each hypothesis has strictly positive probability rows on `Fin 3` and
`Fin 2`. A faithful qubit witness uses positive-definite trace-one states.
Its common complex-linear outcome maps have positive-semidefinite
unnormalized Choi matrices, and the outcome sums preserve trace on every
matrix. The input average of each outcome map returns the entire state
multiplied by the prescribed output probability. A classical witness uses
arbitrary real probability columns, nonnegative outcome matrices with
destination rows and origin columns, and column-stochastic totals. Its vector
products have the same exact return rule. Classical supports and instruments
are unrestricted.

## Theorems

- `Release010.FixedInstrument.rational_experiment` works for every injective
  family of $k$ rational parameters above $1/4$. The same six maps
  `Release010.FixedInstrument.branch` give exact products, and each state has
  floor $I_2/4$. Every competitor on $n$ labels has $k \le 3n$, and a
  deterministic-tag witness works on $k$ labels.
- `Release010.fixed_instrument_unbounded : Release010.FixedInstrumentUnbounded`
  chooses those maps before quantifying the budget $m$. For each $m \ge 1$
  it supplies $3m+1$ hypotheses on the rational grid, excludes every label
  count at most $m$, and gives a witness on $3m+1$ labels.

## Classical proof

The proof uses the closed communicating classes of the common total transition
graph. Every hypothesis has a positive stationary restriction to an active
closed class, and the full product equations restrict to that class.

For a class of size $b$, clear the cubic physical row denominator in the
column Laplacian. Each diagonal cofactor is the determinant with one row
replaced by a basis row. Each determinant term has $b-1$ factors of degree
at most three, giving degree at most $3(b-1)$. On $u>1/4$, the cofactors
evaluate to a strictly positive stationary column. Stationary uniqueness
makes this column proportional to the returned law at every assigned node.
Consequently, more than $3b$ assigned nodes force every coordinate of the
cleared plus equation to vanish as a polynomial. The plus pencil then has a
strictly positive eigenvector at every real $u>1/4$.

The cleared determinant therefore vanishes identically. At $u=a\zeta$,
it gives eigenvalue $\zeta$ for $4B_0-B_2$. For a positive eigenvector at a real
node, let $D$ be its diagonal matrix. The absolute row sums of
$D^{-1}(4B_0-B_2)D$ are bounded by $u\max(4,1/w(u))$, which tends to one
at the real endpoint. A convergent subsequence preserves the eigenvalue
and has absolute row sums at most one.

At a maximum-modulus coordinate of an eigenvector of the limit matrix,
the eigenvector equation saturates the real-part and norm bounds for each
summand in the row. A nonzero entry in that row leads to another
maximum-modulus coordinate, whose eigenvector entry equals the previous one
times $\zeta$ up to sign. Following these edges through the finite set gives
a repetition. Squaring removes the signs, so the repetition forces a positive
power of $\zeta$ to equal one, contradicting `rawPhase_pow_ne_one`.
Thus each class receives at most $3b$ nodes. The disjoint classes sum to at
most $n$ labels.

## Replay

```sh
cd release-010/addendum-ternary-qubit/formal
PATH="$HOME/.elan/bin:$PATH" lake build
```

The final theorem's axiom audit lists `propext`, `Classical.choice`, and
`Quot.sound`. [Mathematical proof and exact arithmetic replay](RESULTS.md)
