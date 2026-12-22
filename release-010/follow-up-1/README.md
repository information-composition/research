# Release 010 Follow-up #1: an ε^(-2/3) lower bound for approximate classical memory

**Draft.** The exponent is not settled. The upper bound is still ε^(-1).

## Statement
In the Follow-up #1 model, for every 0 < ε ≤ 2^-512:

    W(ε) ≥ ⌊(2^-320/ε)^(2/3)⌋ ≥ (2^-320/ε)^(2/3) − 1.

Model: arbitrary finite hypothesis sets, strictly positive normalized three-input/two-output rows
and an exact faithful qubit witness. The classical helper may use any finite label set, any real
stochastic instrument and any hypothesis-dependent label laws. Each output row may move by at most
ε in total variation, and the helper must be returned exactly and in product with that
approximating output. W(ε) is the supremum of the minimum label count over all such experiments.

This is proved in Lean 4 as `Release010.Approximate.worstCost_lower_two_thirds`
([formal/CatalystSize/TwoThirds.lean](formal/CatalystSize/TwoThirds.lean)). It uses the
`ApproxFeasible` and `worstCost` definitions of
[formal/CatalystSize/Approximate.lean](formal/CatalystSize/Approximate.lean) unchanged, has no
`sorry`, and depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Review questions

**Instrument: it changes with ε.** The witness (D2, [proof/D2-lower-bound.md](proof/D2-lower-bound.md) §3.1)
is a family indexed by m, with m = ⌊(c/ε)^(2/3)⌋:
- two rotations by 2·arctan u and 2·arctan v, where u = m^(-1/2) and v = u + 1/(2^32·m);
- a reset with probability η = c·u⁴/m²;
- a measure-and-prepare third input.

So this is a worst case over instruments, which is how W(ε) is defined. It does **not** show that
one fixed instrument needs ε^(-2/3). For a single fixed member of the family, D2 gives only M_ε ≥ m,
which is bounded. Our best fixed-instrument candidate is ε^(-1/3), and it has not passed
independent review, so it is not part of this draft.

**Uniform constants:** c = 2^-320 and D = 2^32. The restriction ε ≤ 2^-512 is needed, because it
is what makes m ≥ 2^128 ([proof/corollary.md](proof/corollary.md)).

**Arbitrary classical helpers** are handled in §1 and §2.2 of the proof, by the reduction for
arbitrary supports:
- Exact return makes R_i stationary, and transient labels carry zero mass.
- All p_i(x) > 0, so the closed classes are the same for every i, and each class returns q~_i separately.
- Each class is irreducible, so its adjugate column is a positive multiple of the stationary vector.
- Class sizes add up to at most |Z|, and the capacity LP needs only one covering class per row.

This covers any finite label set, reducible transitions, helpers that use only some labels,
deterministic labels and internal randomisation.

**Same rules for both bounds:** yes. Both use per-row TV ≤ ε and exact, uncorrelated return
(Σ_x p_i(x) B_{y,x} R_i = q~_i(y) R_i). The upper bound (one deterministic label per cell) and this
lower bound are both instances of the same `ApproxFeasible`.

**The O(ε^(-1/2)) construction for the PR #3 six-map instrument: tested, no conflict.** We
implemented the mesh from the reviewer's description in chat (we have not seen a written version).
A label is one retained classical state that emits plus with probability β_x ∈ [0,1] at input x,
so return is exact. Each label matches the output row in value and first derivative at its centre,
and the labels tile the family. Results are exact (rational arithmetic, Sturm certificates on
every cell), and each simulation is re-checked against `ApproxFeasible`. Scripts and logs:
[scripts/mesh/](scripts/mesh).

- *Positive control, PR #3 instrument, u ∈ [3/4, 5/4].* The mesh needs ≈ 0.0213·ε^(-0.498)
  labels (fit over ε = 10^-6 … 10^-11), so the ε^(-1/2) behaviour is reproduced. A value-only
  mesh needs ε^(-0.994), and a deliberately broken simulator also gives exponent ≈ 1, so the fit
  does tell the two apart.
- *D2, literal constants* (D = 2^32, c = 2^-320; m = 2^130 and 2^200 with r = 1, m = 2^192 with
  r = 2). An exact certificate shows that no label matches D2's first derivative anywhere on
  [u/4, u/2]. Each label therefore covers a window of only ≈ 32ε, which is smaller than the gap
  between clusters, so any single-label simulation needs at least m labels. The mesh uses exactly
  m on the 6m-row experiment. This count is derived from these family-wide certificates plus an
  explicit exact check of 7 clusters per instance; the 2^130 or more clusters were not enumerated.
- *D2, scaled constants* (same formulas, D = 2^8, c = 2^-12; outside the D2 proof's conditions,
  so the Lean bound does not apply). With every row enumerated, the mesh uses exactly m labels
  for m = 4 … 1024. On one fixed scaled member the count grows like ε^(-0.998) (1.5 decades),
  so there is no constant s. In a sweep of c at m = 64, the mesh goes below m only at c ≥ 2^-6,
  far outside the theorem.

So the conclusion we stated earlier (no conflict) holds, but the formula we gave for it,
(ε·s)^(-1/2) ≈ c^(-1/2)·m, is wrong: the mesh count on the D2 experiment is m. What makes D2
expensive for the mesh: in the notation of proof §3.1, A₁′ > 0, A₂′ < 0 and g₂′ < 0 on the whole
interval, so for every β ∈ [0,1]³ the label's error is strictly increasing and no label can follow
the output's slope. In PR #3 the error slopes at the eight vertices of [0,1]³ have mixed signs, so
a label can follow the slope and is limited only by curvature. The test covers single-state labels only; multi-state classes are
excluded by the Lean bound, not by this test.

## Contents
- [proof/D2-lower-bound.md](proof/D2-lower-bound.md): model, general reductions (§1–2) and the full D2 proof (§3).
  Its arithmetic certificates are in `proof/verification/`.
- [proof/corollary.md](proof/corollary.md): derivation of the explicit ε-form.
- [pr3-cube-root.md](pr3-cube-root.md): an ε^(-1/3) upper bound for the fixed PR #3 instrument, proved in Lean
  as `Release010.Approximate.PR3.cost_le_cube_root`. It does not change the bounds on W(ε).
- [formal/](formal): the Lean project. Run `lake build CatalystSize` (toolchain v4.28.0, Mathlib v4.28.0).
- [verification/d2check.py](verification/d2check.py): exact rational check of the witness, positivity and the
  corollary arithmetic (log included, 0 failures). [verification/sabotage.py](verification/sabotage.py) is a
  negative control that perturbs the witness and must fail (it reports 6 failures). Needs `sympy`.
- [scripts/mesh/](scripts/mesh): the mesh simulation tested against PR #3 and D2, with an exact
  checker, a sabotage control and reference logs. Needs `sympy`, `mpmath`, `gmpy2`.
