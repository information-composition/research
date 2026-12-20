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

## Follow-up #1: two-thirds lower bound

`Release010.Approximate.worstCost_lower_two_thirds` in [TwoThirds.lean](CatalystSize/TwoThirds.lean) proves, for every real `0 < ε ≤ 2^-512`, that `worstCost ε ≥ ⌊(2^-320/ε)^(2/3)⌋ ≥ (2^-320/ε)^(2/3) − 1`. It uses the `ApproxFeasible` and `worstCost` definitions of [Approximate.lean](CatalystSize/Approximate.lean) unchanged. Its supporting files are in [CatalystSize/TwoThirds/](CatalystSize/TwoThirds). `#print axioms` reports `propext`, `Classical.choice`, and `Quot.sound`.

## Approximate comparison

The approximation allows every normalized binary output law, including boundary rows. It measures absolute error in the plus probability at each hypothesis and requires exact product return with the approximating row. The instrument and probability columns are quantified over every classical label count and may have arbitrary supports. The physical tables remain strictly positive and normalized.

`Release010.Approximate.approxLowerBound` and `worstCost_lower` prove Theorem 1 of the approximate comparison. The experiment has `13*m+1` rational rows. It has a faithful qubit witness with the state floor `I/4` and excludes all classical instruments on `1 ≤ b ≤ m` labels at `Γ/m^5`, where `Γ = (1/1024)/(120*1536^2*225^3)`. The worst-case cost for `0 < ε ≤ Γ` is at least `floor((Γ/ε)^(1/5))+1`.

`Release010.Approximate.approxFamilyUpper` proves the uniform `2^26 ε^(-1/4)` bound of Theorem 6 for every nonempty finite selection of conic nodes, every real `0 < δ ≤ 1/1536`, and every real `0 < ε ≤ 1`. The proof combines `local_cubic_feasible` with the unconditional `exactConicLift`. The exact witness works on the whole arc at each tuning, uses at most `2^26/δ²` labels, and has positive state columns and positive branch entries. Its outcome totals are column stochastic, and it returns the original helper in exact product with either outcome.

## Sharp approximate lower bound

`Release010.Sharp.sharpLowerBound` proves that for each `m ≥ 1` the explicit strictly positive normalized rational experiment on `8m+1` hypotheses has an exact faithful ternary-input qubit witness and satisfies `Mε ≥ m+1` at every `ε ≤ α/m^4`. The rational constant is `α = κ*d²*η*(z₊−z₋)²/1200` with `κ = 1/4096`, `d = 1/(10^6*1024)`, `η = 1/16`, and `z₊−z₋ = 2^(-60)`. The corollary `Release010.Sharp.worstCost_lower` gives `floor((α/ε)^(1/4))+1` for `0 < ε ≤ α`.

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
| [ApproximateFamily.lean](CatalystSize/ApproximateFamily.lean) | The explicit conic rows, exact qubit product identities, trace preservation, the state floor `I/4`, and the unnormalized Choi floor `δ² I/16` throughout the tuning interval. |
| [ApproximateCrossings.lean](CatalystSize/ApproximateCrossings.lean), [ApproximateAlgebra.lean](CatalystSize/ApproximateAlgebra.lean) | The cleared quartic input numerator, quartic response basis, both complex crossing conditions, and the polynomial eigenvalue and degree argument. |
| [ApproximateTrees.lean](CatalystSize/ApproximateTrees.lean), [ApproximateClass.lean](CatalystSize/ApproximateClass.lean) | The cofactor tree expansion, nonvanishing at the complex crossings, and the dichotomy between at most `8b−4` nodes and an affine response for each class of size `b`. |
| [ApproximateSeparation.lean](CatalystSize/ApproximateSeparation.lean), [ApproximateCubic.lean](CatalystSize/ApproximateCubic.lean) | The real conic gaps and six-node separation with the divided-difference constant, and the uniform local cubic fit. |
| [Approximate.lean](CatalystSize/Approximate.lean) | Approximate feasibility and cost, the rational grid, the unconditional Theorem 1 and its worst-case bound, the local retained-label upper bound, and the combination with an exact conic witness to give Theorem 6. |
| [ApproximateLift.lean](CatalystSize/ApproximateLift.lean) | The whole-arc branch construction from six finite stochastic rotation kernels, including positivity, column-stochastic totals, and exact return on both outcomes. |
| [ApproximateCubature.lean](CatalystSize/ApproximateCubature.lean), [ApproximateSphereMoments.lean](CatalystSize/ApproximateSphereMoments.lean) | Positive cubature with at most `2(d+1)²+1` nodes for total degree `d`, uniform polynomial marginals in unit directions, and exact first moments against axial weights. |
| [ApproximatePolynomialKernel.lean](CatalystSize/ApproximatePolynomialKernel.lean) | The nonnegative dyadic polynomial kernel, its exact normalization, and a `1152/L²` bound on first-moment loss. |
| [ConicLift.lean](CatalystSize/ConicLift.lean) | All six finite stochastic rotation kernels with zero center, covariance `I₃/3`, loss at most `δ²/64`, and at most `2^26/δ²` labels. The unconditional entry points are `conicRotationKernelBound`, `conicExactWitness_exists`, `exactConicLift`, and `approxFamilyUpper`. |
| [SharpFamily.lean](CatalystSize/SharpFamily.lean), [SharpGrid.lean](CatalystSize/SharpGrid.lean) | The rare-input rational tables, Choi positivity by exact congruence and diagonal dominance, trace preservation, the state floor `3I/8`, and exact full-state product returns on both outcomes. |
| [SharpClass.lean](CatalystSize/SharpClass.lean), [SharpSlope.lean](CatalystSize/SharpSlope.lean) | The general cleared product-defect degree bound, quartic eigenvalue continuation, nonvanishing tree denominator at the complex double point, affine gluing, and the bound on the rare-input slope. |
| [SharpCurvature.lean](CatalystSize/SharpCurvature.lean), [Sharp.lean](CatalystSize/Sharp.lean) | The fixed rational inflection bracket, explicit derivative bounds, three-point separation, closed-class covering and counting, and the unconditional sharp lower bound and worst-case floor estimate. |

## Remaining proof steps

For the raw binary lower bound, the quantum construction and its explicit polynomial calculations, the assignment to source strongly connected components, the Perron branch continuation, and the peripheral-spectrum theorem are outside this supplement. The phase result supplies the arithmetic at the end of the peripheral-spectrum argument. The intersection module uses the resulting factor exclusion as a hypothesis.

For the normalized binary upper bound, the quantum sector and cyclic numerator constructions, endpoint probability and paired-row converters, and aggregation of sector label counts remain outside the supplement. The interpolation theorems are ingredients of the paper's three-label bound for qubits.

The addendum's arbitrary-budget proof uses a finite minimum of positive real separation margins and rational density for the tuning choice. The explicit cofactor distance constant and numerical tuning formula are pending. The branch result proves Choi PSD with the precise input and outcome maps, and the state result proves the quantitative `I/4` floor. The quantitative `δ²/16` branch floor, Addendum Theorem 2, and the paper's other normalized size results remain outside this supplement.
