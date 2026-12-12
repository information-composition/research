# Release 010 Lean supplement

Run `PATH="$HOME/.elan/bin:$PATH" lake build` from this directory with the cached Lean and Mathlib v4.28.0 dependencies. The public proof entry points have `#print axioms` audits. The audited dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

## Addendum Theorem 1 statement for review

The normalized physical tables `P` and `Q` have nonempty finite hypothesis, input, and output types. All entries are strictly positive and each row sums to one. The construction starts with rational tables and casts entries to real numbers for comparison. A faithful qubit witness consists of positive-definite trace-one complex `2 × 2` matrices `H i` and common complex-linear maps `A y x` on that matrix algebra. Every branch has a positive-semidefinite unnormalized Choi matrix, the paper's complete positivity criterion. The sum of branches at each physical input preserves trace on every complex matrix. For every `i, y` the witness satisfies `∑ x, (P i x : ℂ) • A y x (H i) = (Q i y : ℂ) • H i`.

An exact classical helper of size `n` consists of real probability columns `R i` on `Fin n` and common nonnegative real matrices `B y x` with destination rows and origin columns. For each `x`, the sum over `y` of these matrices is column stochastic. For every `i, y` the helper satisfies `∑ x, P i x • (B y x *ᵥ R i) = Q i y • R i`. Entries of `R i` may be zero, and the instrument can be chosen independently of the qubit instrument. `M(P,Q)` is the minimum classical label count, with `+∞` for an empty minimum. The statement uses an equivalent exclusion of each count at most `m` and a witness on `8*m+1` labels.

```lean
def TernaryQubitUnbounded : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ (p : Fin (8 * m + 1) → Fin 3 → ℚ)
      (q : Fin (8 * m + 1) → Fin 2 → ℚ),
      PositiveNormalized p ∧ PositiveNormalized q ∧
      Nonempty (FaithfulQubitWitness (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ))) ∧
      (∀ n : ℕ, n ≤ m →
        IsEmpty (ClassicalWitness (Fin n) (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))) ∧
      Nonempty (ClassicalWitness (Fin (8 * m + 1))
        (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))
```

The unconditional theorem `Release010.Ternary.ternary_qubit_unbounded : TernaryQubitUnbounded` proves the proposition defined in [Normalized.lean](CatalystSize/Normalized.lean) for [Addendum Theorem 1](../note.md). The construction's uniform state floor and explicit tuning are additional claims about its particular witness. The theorem's axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`.

## Fixed instrument extension

`Release010.fixed_instrument_unbounded : FixedInstrumentUnbounded` quantifies
one family of outcome maps with positive-semidefinite Choi branches and
trace-preserving totals before every label budget $m \ge 1$. The same maps
give a faithful qubit witness for the rational rows on `Fin (3 * m + 1)`,
with no classical witness on any `Fin n` for $n \le m$ and a classical
witness on `Fin (3 * m + 1)`.

`Release010.FixedInstrument.rational_experiment` gives the stronger pointwise
claim for every choice of $k$ distinct rational nodes above $1/4$. It
includes the $I_2/4$ state floor, the inequality $k \le 3n$ for every
classical witness on `Fin n`, and a witness on `Fin k`.

## Coverage

| Source | Scope |
|---|---|
| [RawUnary.lean](CatalystSize/RawUnary.lean) | `rawUnary_classical_of_quantum` proves the one-input upper bound in Theorem A. The source and successful target masses are nonnegative real numbers. The quantum witness uses trace-one positive semidefinite complex matrices, completely positive outcomes in the Choi convention of the paper, and a trace-nonincreasing total. The conclusion constructs an unrestricted classical witness on at most `d²` labels with every exact product return and column substochasticity. It includes arbitrary singular densities and zero-source rows. |
| [RawIntersection.lean](CatalystSize/RawIntersection.lean) | `card_assigned_agreements_le` proves the algebraic argument from “A finite polynomial intersection count” in Theorem A. Given the component assignment, total size budget, coprime degree-bounded `p₀,p₁`, nonvanishing sample denominators, return eigenvectors, and physical factor exclusion on assigned blocks, it yields `k ≤ 3m`. The proof includes the cleared determinant, its degree and root count, Gauss's lemma, the change to physical coordinates, and summation over the assignment fibers. Use `K = ℂ` and `t` the indeterminate of the fraction field of `K[t]` for the paper's setting. |
| [RawPhase.lean](CatalystSize/RawPhase.lean) | `rawPhase_eq` identifies the phase as `(3+4i)/5`. The norm and power theorems prove that this phase and its conjugate have modulus one and every positive power unequal to one. |
| [BinaryAgreement.lean](CatalystSize/BinaryAgreement.lean) | `affine_of_sampled_polynomial_multipliers` and `polynomial_return_of_sampled_products` prove the interpolation step of “One sector: a degree obstruction for non-affine outputs” in Theorem B. Given the sampled multiplier property and coordinate degree bounds, at `r+2` or more distinct biases the sampled outcome is affine and the vector product identity extends as a polynomial identity in every coordinate. |
| [Normalized.lean](CatalystSize/Normalized.lean) | Definitions for Addendum Theorem 1. `classicalTag` proves the deterministic-label upper bound. |
| [TernaryPencil.lean](CatalystSize/TernaryPencil.lean) | `stationary_pencil` and `outcome_pencil` prove the complex matrix identities in Addendum Theorem 1, §1. `branch_trace_preserving` and `branch_product` prove trace preservation and the two full product equations in §2. |
| [TernaryPositive.lean](CatalystSize/TernaryPositive.lean) | `stationary_floor` proves the uniform `I/4` state floor from §1. `branch_choi_psd` proves complete positivity at all six physical branches throughout the tuning interval in §2. It uses an exact congruence and Hermitian diagonal dominance. `quantumWitness` packages the faithful qubit instrument. |
| [TernarySignal.lean](CatalystSize/TernarySignal.lean) | `signal_not_quadratic` proves the obstruction on any nine distinct real nodes in §3 by clearing denominators and applying the coefficient functional `[X³] − 2[X]`. `signal_separation_uniform` gives a positive common distance over subsets of a fixed finite node set. |
| [StationaryRestriction.lean](CatalystSize/StationaryRestriction.lean) | `ClassicalWitness.transition_pos_iff`, `return_on_closed`, and `exists_active_class` give the common support graph, exact returns upon restriction, and existence of an active closed class. `nine_in_one_class` does the counting step of Addendum Theorem 1, §4. `stationary_probability_unique` proves uniqueness in an irreducible block with a strictly positive stationary law. |
| [TernaryGrid.lean](CatalystSize/TernaryGrid.lean) | `grid_quantum` gives the positive normalized rational grid and its faithful qubit witness for every allowed rational tuning. `budget_one` proves the full existence and exclusion claim at `m = 1`. `unbounded_of_class_taylor_bound` derives the arbitrary-budget conclusion from the uniform stationary approximation expressed as `ClassTaylorBound`. |
| [StationaryTaylor.lean](CatalystSize/StationaryTaylor.lean) | `affine_product_derivative_bound` and `derivative_bound_of_positive_sum` prove the numerator and denominator estimates used in Release 010, Lemma 4.2. `quotient_derivative_bounds` proves the constants 2, 6, and 26. `common_quadratic_of_third_bound` proves the Taylor argument of Addendum Theorem 1, §4, with one quadratic in the two controls. |
| [StationaryCofactors.lean](CatalystSize/StationaryCofactors.lean) | `stationary_diagonalCofactors` proves that the diagonal cofactors of the column Laplacian are nonzero and form a stationary vector on an irreducible block. `det_rootedColumn` and `emission_cofactor_expansion` give the directed-tree expansion of each cofactor times an output emission. |
| [ClassicalTreeResponse.lean](CatalystSize/ClassicalTreeResponse.lean) | `class_polynomial_response` proves `ClassPolynomialResponse` by identifying the normalized cofactors with the returned law on the active class and grouping the emission terms into nonnegative word polynomials. `positive_quotient_quadratic` gives the uniform constant `(26/6)(198m)^3`. `ternary_qubit_unbounded` proves the addendum's arbitrary-budget claim unconditionally. |
| [FixedInstrumentRows.lean](CatalystSize/FixedInstrumentRows.lean) | Strict positivity and normalization for the rational and real physical rows, and the explicit rational grid. |
| [FixedInstrumentPolynomial.lean](CatalystSize/FixedInstrumentPolynomial.lean) | Cleared input weights, stationary cofactors of degree at most $3(b-1)$, and coordinate return polynomials of degree at most $3b$. |
| [FixedInstrumentSpectral.lean](CatalystSize/FixedInstrumentSpectral.lean) | The signed matrix phase exclusion at absolute row sums at most one, and its sequence form. |
| [FixedInstrumentEndpoint.lean](CatalystSize/FixedInstrumentEndpoint.lean) | The complex specialization and real endpoint comparison exclude a positive eigenvector family for the classical plus pencil. |
| [FixedInstrumentClassical.lean](CatalystSize/FixedInstrumentClassical.lean) | Active closed-class restriction and polynomial interpolation give $k \le 3n$ for every classical witness on $n$ labels at $k$ distinct real nodes. |
| [FixedInstrument.lean](CatalystSize/FixedInstrument.lean) | Six fixed Choi-PSD branches, trace-preserving totals, the state floor and both exact product equations, and the unconditional fixed-instrument theorem. |

## Remaining proof steps

For the raw binary lower bound, the quantum construction and its explicit polynomial calculations, the assignment to source strongly connected components, the Perron branch continuation, and the peripheral-spectrum theorem are outside this supplement. The phase result supplies the arithmetic at the end of the peripheral-spectrum argument. The intersection module uses the resulting factor exclusion as a hypothesis.

For the normalized binary upper bound, the quantum sector and cyclic numerator constructions, endpoint probability and paired-row converters, and aggregation of sector label counts remain outside the supplement. The interpolation theorems are ingredients of the paper's three-label bound for qubits.

The addendum's arbitrary-budget proof uses a finite minimum of positive real separation margins and rational density for the tuning choice. The explicit cofactor distance constant and numerical tuning formula are pending. The branch result proves Choi PSD with the precise input and outcome maps, and the state result proves the quantitative `I/4` floor. The quantitative `δ²/16` branch floor, Addendum Theorem 2, and the paper's other normalized size results remain outside this supplement.
