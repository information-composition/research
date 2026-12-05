# The cut-polytope proof in Lean

The package uses Lean 4.28.0 and mathlib 4.28.0. It concerns a finite real symmetric matrix with zero diagonal. Its energy is half the sum of the squares of all matrix entries, so each undirected edge contributes once.

## Main theorems

`CutCube.nonnegative_cube_energy_le_three` in `CubeInduction.lean` proves the energy bound directly from nonnegativity on every sign word. Its coefficients are real, symmetric and zero on the diagonal. `CutCube.nonnegative_cube_equality` proves that equality holds exactly for a switched triangle. Both statements use constant term one.

## The matrix argument

In `ReleaseThree.lean`, `ReleaseThree.energy_le_three` proves that the energy is at most three. `ReleaseThree.energy_eq_three_iff` proves equality exactly when there are three vertices and a choice of signs on them such that each edge of the triple has the product of its endpoint signs as coefficient. All other coefficients vanish. `ReleaseThree.switchedTriangle_values` verifies that each such quadratic takes only the values zero and four on sign words.

These two lemmas take as inputs the unit bound on each coefficient and the merge inequality (1) for each distinct pair. The row estimate uses one Cauchy–Schwarz inequality on ordered pairs. At equality, if a row had squared norm (3/2), a sum of squares would force every squared entry in that row to be zero or one. Their sum would then be an integer. This rules out a fourth active row. The merge inequality determines the sign on the third edge.

`PairRestriction.lean` treats the two sign restrictions on a finite set of coordinates. `CubeInduction.lean` applies those restriction identities and uses induction on the number of vertices to discharge the merge and coefficient bounds, including the case of a zero constant after restriction. The geometric conversion from the coefficient bound to the inradius, uniqueness of the center and identification of closest facets is given in the manuscript.

## Replay

From this directory, run the following commands with Elan and Git installed.

```sh
lake exe cache get Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.EquivFin Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Data.Real.Sqrt
lake build
lake env leanchecker -v PairRestriction ReleaseThree CubeInduction
```

The bound, equality classification and triangle-value theorem print their axiom dependencies when compiled. All three use only Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
