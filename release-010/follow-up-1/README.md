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

**The O(ε^(-1/2)) construction for the PR #3 six-map instrument:** no conflict. D2 uses a different,
ε-dependent instrument. A per-instrument O_A(ε^(-1/2)) simulation is consistent with D2: at the D2
schedule, (ε·s)^(-1/2) ≈ c^(-1/2)·m ≥ m. Only a simulation with a constant that is uniform over all
instruments would contradict the bound. We inferred this point rather than checking it against the
reviewer's write-up, which we haven't seen and would like to read.

## Contents
- [proof/D2-lower-bound.md](proof/D2-lower-bound.md): model, general reductions (§1–2) and the full D2 proof (§3).
  Its arithmetic certificates are in `proof/verification/`.
- [proof/corollary.md](proof/corollary.md): derivation of the explicit ε-form.
- [formal/](formal): the Lean project. Run `lake build CatalystSize` (toolchain v4.28.0, Mathlib v4.28.0).
- [verification/d2check.py](verification/d2check.py): exact rational check of the witness, positivity and the
  corollary arithmetic (log included, 0 failures). [verification/sabotage.py](verification/sabotage.py) is a
  negative control that perturbs the witness and must fail (it reports 6 failures). Needs `sympy`.
