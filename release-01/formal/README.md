# Lean proof

The main theorem is `ReleaseOne.quadric_capacity_lt_theta`. It compares two quantities on the same 112 vertices. Lean proves that every joint code with `m` messages and `n` channel uses satisfies `m ≤ (55/2)^n`. The supremum of the per-use message counts is at most `55/2`. The Lovász number is exactly `28`.

## Model

`MatrixCode` uses one positive conditional matrix per message and input word. Each message has the same positive matrix as its sum. This common matrix has trace one. For two different messages, conditional matrices have zero product when the words are equal or confusable at every position. The receiver dimension is any finite dimension. The code can correlate all positions. The common matrix can be singular.

The formal proof starts with these conditional matrices. `MatrixCode.of_tests` also accepts pairwise decoding effects that distinguish the two conditional matrices perfectly. The paper gives the passage from a bipartite state and local measurements to these matrices. That passage, the separate trace-norm form of the packing lemma, and the limit formula for the supremum are outside this formal proof.

## Proof

- `Packing.lean` proves a bound on the sum of the absolute inner products of paired columns. It projects onto the span of the first message and passes its orthogonal complement to the remaining messages. The two projected parts use exactly the original trace budget. This is the packing inequality needed for the code bound.
- `Assisted.lean`, `Powers.lean`, and `MatrixCode.lean` lift the graph vectors to a conditional code. They prove the common upper bound, the cross-message zeros, and the bound at every length. `Capacity.lean` takes the supremum over positive lengths, message counts, and finite dimensions.
- `Graph112.lean` enumerates the normalized zeros of the quadratic form over the field with three elements. It proves the degree and common-neighbor counts. `QuadricFactor.lean` checks an integer Gram identity for all pairs. `QuadricFeatures.lean` constructs the 22-dimensional vectors with diagonal pairing `4/5`.
- `QuadricTheta.lean` proves that a real positive semidefinite matrix attains the objective `28` in the trace-one theta program. It also proves that every feasible matrix has objective at most `28`. `ReleaseOne.lean` puts the results together.

## Replay

Use Git and Elan. Run these commands in this directory. The toolchain and the package manifest pin Lean 4.28.0 and all dependencies. The first command downloads the public mathlib cache used by the proof.

```sh
lake exe cache get Mathlib.Analysis.Matrix.Order Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Data.Real.StarOrdered Mathlib.LinearAlgebra.Matrix.PosDef Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Fintype.Sets
lake build
```

Replay one module at a time to keep memory use low. In PowerShell, run

```powershell
foreach ($module in 'Graph112','QuadricFactor','Packing','Assisted','Powers','MatrixCode','Capacity','QuadricFeatures','QuadricTheta','ReleaseOne') {
  lake env leanchecker -v $module
  if ($LASTEXITCODE -ne 0) { throw "Replay failed for $module" }
}
```

In a POSIX shell, use

```sh
for module in Graph112 QuadricFactor Packing Assisted Powers MatrixCode Capacity QuadricFeatures QuadricTheta ReleaseOne
do
  lake env leanchecker -v "$module" || exit 1
done
```

The build prints the axioms of the two main theorems. They use Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The independent replay checks every local module. The graph arithmetic uses the kernel. Package caches and compiled files stay in the ignored `.lake/` directory.
