# Theorem correspondence and boundaries

## Exact model

The [formal definitions](Release007/Foundations.lean) use finite tables indexed by a common hypothesis set, with each row having one real probability or raw positive weight per physical letter. `Positive` means strictly positive entrywise; `Normalized` means every row sums to one.

The quantum side supplies one density matrix per hypothesis (positive semidefinite with trace one), and one family of complex matrices $K_{y|x,v}$ indexed by an input letter, output letter, and finite Kraus index. The condition `TNI` is a positive-semidefinite effect defect rather than an entrywise inequality; `TP` makes the effect exactly the identity. The equality `ProductReturn` holds for every hypothesis and output letter:
$$
\sum_{x,v} p_i(x)K_{y|x,v}\tau_i K^*_{y|x,v}=q_i(y)\tau_i.
$$
The product condition is essential. The classical output witness gives exact product return on the joint finite letter spaces, nonnegative stochastic or substochastic entries, and normalized helper rows. Helper alphabet size is existential, not bounded by the input quantum dimension.

An arbitrary finite joint Kraus instrument on the complete classical register and quantum memory induces the block equations: `Release007.RegisterModel.faithful_joint`, `Release007.RegisterModel.singular_joint`. This adapter removes any potential ambiguity about the physical classical-register model.

## Correspondence to the published paper

The [paper](https://doi.org/10.5281/zenodo.24978050), §1, is the reference for the intended scope. The corresponding Lean predicates and proofs are:

| Paper | Lean |
|---|---|
| (1), nonempty finite physical alphabets, arbitrary finite number of hypotheses and finite helper dimension | `Table`, `Positive`, `Normalized`, `Density`, `Kraus`, `effect`, `TNI`, `TP`, `ProductReturn` |
| Theorem 1 | `Release007.Theorem1Statement`; proven by `Release007.faithful_quantum_catalysis` |
| Theorem 2 | `Release007.Theorem2Statement`; proven by `Release007.singular_quantum_catalysis` |
| Theorem 1 and 2 together | `Release007.positive_quantum_catalysis` |
| Theorem 3 | `Release007.Graded.selected_quantum_catalysis` with result `SelectedReplacement`; the grade group is an arbitrary torsion-free additive abelian group, which includes the finitely generated groups in the paper. Hypotheses, physical alphabets and the helper remain finite. |

The support of a positive semidefinite matrix is its range. For each nonempty set of hypotheses, the intersection nerve records whether those ranges have a common nonzero vector. On the classical side it records the existence of a common positive helper letter. The inclusion preorder is the actual containment relation of those supports. `quantumNerve`, `classicalNerve`, `samePreorder` and Theorem 2's output state exactly these requirements. The second common-support conclusion is a separate faithful replacement, which need not preserve distinct inclusions. No equivalence of all quantitative distinguishability or subspace geometry is asserted.

For selected grades, the input/output occurrence sets are full Cartesian pairs satisfying the sum of their physical and helper grades. The hypothesis admits genuine sector quantum maps on each selected grade, not merely inequalities among moments. The output contains a finite normalized positive classical helper with grade support equal to a finite Minkowski sum, an exact finite grade-mass convolution for every hypothesis, and a classical substochastic map in every selected grade surviving erosion. It does not guarantee conversion on unselected grades or for arbitrary non-Cartesian incidence.

## Independence of the formal argument

The proof's endpoints have no additional mathematical premises beyond the definitions above. The proof route uses a matrix harmonic/graded induction, strict-residual comparisons, finite moment construction, finite type comparison, and support gluing. The analytic route is not in all places a literal translation of the manuscript. The result is therefore a machine-checkable proof of the stated theorems, not a formal proof of each separate sentence or lemma in the original prose.

In particular the finite, strict-positive classical large-sample result of Farooq–Fritz–Haapasalo–Tomamichel (Theorem 19, arXiv:2301.07353, common-support case) is re-established in Lean, with its previously known derivation of exact catalysts from power conversions. Strict inequalities are used only for strictly residual sectors. Finite exact comparisons on boundaries do not rely on approximate conversions.

## What this cannot establish

- No constraint on the helper's finite dimension or alphabet size is proven; statistical convertibility is different from computational complexity.
- Physical inputs and outputs require strictly positive entries. Singular helper dimensions do not relax this physical-table restriction.
- Exact uncorrelated return is required. Correlated return, approximate catalytic return and infinite quantum memory are out of scope.
- The original paper describes the historical literature and related open questions. A theorem checker tests correctness of formal mathematics, not novelty or research priority.
- This supplement is not a review of the manuscript by a journal or a claim that other researchers have independently endorsed it.

A useful finite countercheck is [`Release007.ScopeTests.state_revelation_fixture`](Release007/InductionScopeTests.lean). If identical physical input rows should be converted to different output rows, a completely state-revealing singular helper trivially succeeds by conditional resampling. A faithful finite classical helper cannot succeed here; a faithful quantum helper cannot either by Theorem 1. This is why Theorem 2 states preservation of support relations rather than an unrestricted assertion that every catalyst can be replaced with a positive one.
