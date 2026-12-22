# Follow-up #1: a cube-root upper bound for the fixed PR #3 instrument

**Scope: one fixed instrument.** This is not a worst-case bound and does not change W(ε): the
general gap is still ε^(-2/3) ≤ W(ε) ≤ ε^(-1).

## Statement
Take the PR #3 instrument exactly as written there: a = 1/4, ζ = (3+4i)/5, U = diag(1, ζ),
σ = E = I/2 + X/4. Plus marks (a·Ad_U, R_E, 0) and minus marks ((1−a)·id, R_(I−E), Ad_U) at
inputs 0, 1, 2. Its exact products give the one-parameter chart z ∈ (0, 1) of rows and outputs
written out in [formal/CatalystSize/PR3CubeRoot.lean](formal/CatalystSize/PR3CubeRoot.lean).

Then for every finite selection z_1, …, z_k ∈ (0, 1) and every 0 < ε ≤ 1:

    M_ε ≤ ⌈2^120 · ε^(-1/3)⌉.

This improves the O(ε^(-1/2)) mesh for the same instrument.

## Lean
- `Release010.Approximate.PR3.cost_le_cube_root`: the bound above, against the unchanged `Mε` of
  [formal/CatalystSize/Approximate.lean](formal/CatalystSize/Approximate.lean).
- `Release010.Approximate.PR3.chart_faithful`: the chart is the PR #3 instrument, built from its
  actual maps (CP, TP, positive-definite state, product return), so the bound is about the right object.

Both depend only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. The only change
to an existing file is the import line in `formal/CatalystSize.lean`. `lake build CatalystSize`
builds the whole project.

## How the construction works
- **Labels carry a polygon encoding.** A label is a site on an N-gon. Inputs 0 and 2 act on it by
  mixtures of cyclic shifts, which can realise any complex multiplier inside the polygon. Input 1
  resets through decoders. This lets one class of N labels follow the output to **third** order
  around a centre t, with error b·|z − t|³, instead of the first-order match of a single retained
  label.
- **The sign condition fails at the roots of a cubic.** The polygon step needs sign(E) to match
  L(t) = −3(t − 1)(3t² − 22t + 3)/80. Near its roots in [0, 1], (11 − 4√7)/3 and 1, the
  construction switches to one-label tangent pieces.
- **Covering.** Octave shells around each root, cubic pieces in every shell and tangent pieces
  closest to the roots, give O(ε^(-1/3)) labels in total.

## Constants
The 2^120 is a loose envelope. The Lean count is 3·2^49·M with M = ⌈ε^(-1/3)⌉, which is about
2^52·ε^(-1/3). The formal proof uses base-8 shells, a tangent radius below 1/M, a plain
inradius test for polygon membership and an explicit input-one change. These simplify the hand
argument; none of them changes the statement.

## Not claimed
- Nothing about the worst case W(ε).
- 1/3 is an upper bound on this instrument's exponent, not its exact value. The true exponent
  depends on how well ζ = (3+4i)/5 is approximated by roots of unity, which we have not evaluated.
