# Release 008 | Scoped Lean 4 supplement

**Partial formalization of the exact tensor theorem.** This development does not formalize the arbitrary-rank paper, the complex nuclear bound, the fair-average stability theorem, or the property test.

## Actual kernel-checked results

Three theorem modules contain 322 source lines (including comments and blank lines) and 22 proved lemma/theorem declarations.

- [Algebra.lean](AllCutsExact/Algebra.lean): submatrix-rank monotonicity, two-by-two minors at rank one, arbitrary-rank coordinate Schur reconstruction on a chosen invertible pivot, disjoint split commutation and every-order factorization.
- [RankOne.lean](AllCutsExact/RankOne.lean): physical coefficient tensors with arbitrary finite order and unequal local dimensions, their actual bipartition flattenings, CP rank predicate and Euclidean border rank. Proves a physical single-product decomposition whenever every singleton cut has rank at most one (over any field).
- [Dictionary.lean](AllCutsExact/Dictionary.lean): proves the interpolation and specialization endpoint of the general exact proof, conditional on constructing the requisite common polynomial family. Defines the paper's general target and proves the entire `r=1` instance, for both ordinary and border bounds.

The general-rank target exists as a proposition definition, **not** as a proved theorem or axiom. Construction of the retained cores, exceptional-site count and general finite algebra dictionary are outside the checked scope.

## Replay

Pinned Lean 4.28.0 and mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

```sh
cd formal
lake update
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The [axiom audit](AxiomAudit.lean) queries the seven headline declarations. The reference kernel output is [replay.txt](replay.txt). Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` were reported. No proof placeholders or new axioms are used in these modules.

The source was checked using Lean 4.28.0 on Windows, rebuilding all three supplement modules and the entry point with the pinned mathlib dependency. This is not a second independent proof assistant or a full formal verification of Release 008.
