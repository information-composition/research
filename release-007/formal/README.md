# Release 007 | Lean 4 formalization

**Finite quantum catalysts give no exact advantage in positive classical statistical comparison**  
Erald Cala · Information Composition · December 2026

This supplement contains a complete machine-checked proof of Theorems 1, 2, and 3 of the [paper](https://doi.org/10.5281/zenodo.24978050). The original [version 1 manuscript](https://doi.org/10.5281/zenodo.24963138) is unchanged. The mathematical statements are formalized from finite real probability tables, complex matrix Kraus operators, positive semidefiniteness, and finite classical stochastic maps; no external mathematical comparison theorem is assumed.

The formalization proves all three statements with Lean 4.28.0. All 407 library modules were rebuilt from source on Linux (no project binaries reused). Two-platform kernel replay accepted all 4,608 theorem declarations. The only logical axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The [verification receipt](VERIFICATION.md) contains the precise counts, commands, dependency revisions, and logs.

## What is proved

| Statement | Checked endpoint |
|---|---|
| Theorem 1. Faithful quantum helper; strictly positive raw classical tables, arbitrary finite hypothesis count, exact product return and trace-nonincreasing map imply a finite faithful classical replacement. Balanced row masses give a stochastic map. | [`Release007.faithful_quantum_catalysis`](Release007/InductionHeadline.lean) |
| Theorem 2. Strictly positive **normalized** classical experiments; any finite density operators, including singular and noncommuting ones, and exact trace-preserving conversion. A finite classical helper preserves the entire support-intersection pattern and support-inclusion relation. A nonzero common support also guarantees a faithful classical alternative. | [`Release007.singular_quantum_catalysis`](Release007/InductionHeadline.lean) |
| Theorem 3. Actual selected-grade comparisons of full Cartesian physical–helper sectors; finite positive faithful classical replacement, exact convolution of grade masses, conversion on the eroded selected grades. | [`Release007.Graded.selected_quantum_catalysis`](Release007/InductionSelectedHeadline.lean) |
| Explicit converse, faithful raw and normalized with prescribed helper support relations. | [`Release007.Operational.raw_faithful_iff` and `normalized_with_support_iff`](Release007/AnalyticOperationalIff.lean) |

The statements are dimension-unrestricted **within finite dimensions**. They do not settle comparisons with zeros in the physical probabilities, approximate or correlated return, infinite-dimensional memories, helper-size equality, efficient simulation, or quantum-output comparisons.

For the exact formal definitions see [Foundations.lean](Release007/Foundations.lean). The [joint-register adapter](Release007/RegisterModel.lean) also accepts arbitrary rectangular joint Kraus operators and derives the paper's instrument equations; it does not assume that the individual Kraus matrices are block-diagonal. The [support regression](Release007/InductionScopeTests.lean) shows why faithfulness and support hypotheses cannot be removed: a helper that reveals the hidden state can produce two different biased coins from identical physical inputs, whereas no finite faithful classical helper can.

## Reproduce

Install Git, Python 3, and [Lean via elan](https://lean-lang.org/install/) or the official standalone Lean 4.28.0 toolchain. Work in the directory containing `lean-toolchain` and `lakefile.toml`.

```sh
python check_source_hashes.py
python check_coverage.py
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env lean FullAxiomAudit.lean
python run_kernel_replay.py --download
```

The lock file is intentional. Lean is 4.28.0 (`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`), mathlib is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; all nine dependency repositories are pinned. Do not replace the manifest through `lake update`. For a smaller dependency cache, you can run `lake exe cache get` followed by the module names listed in [evidence/MATHLIB-IMPORTS.txt](evidence/MATHLIB-IMPORTS.txt). The full cache command above is the standard portable path. A fresh full cache may need considerable disk space, memory and download time.

The final command is an additional proof-term replay, using the official pinned LeanChecker source, with no project theorems loaded in its starting environment. It does not require a modified compiler. If the official source is already installed, omit `--download` for an offline replay of the built project. No generated files from our project are supplied; mathlib's public cache is a convenience, and readers can instead build public dependencies from source.

Expected output includes:

```text
Coverage PASS: all 407 shipped modules reached from Release007.lean (11 independent import leaves).
Build completed successfully (3434 jobs).
Axiom whitelist PASS: 6631 declarations, including 4608 theorem declarations, in 407 loaded project modules. Only propext, Classical.choice, Quot.sound allowed.
Whole-project kernel replay PASS: 6618 declarations, 4608 theorem declarations, 407 project modules; all theorem declarations included; runtime-only entries reported separately.
```

The 13 differences between the all-declaration inventory and the replay are generated runtime recursion entries, not mathematical assumptions or omitted theorems. These entries are individually reported; no logical declaration references them. The exact `#check` and `#print axioms` commands also test the unconditional endpoint types.

## Navigate the proof

- [Foundations.lean](Release007/Foundations.lean) introduces the input and output predicates. [InductionHeadline.lean](Release007/InductionHeadline.lean), [InductionSelectedHeadline.lean](Release007/InductionSelectedHeadline.lean), and [AnalyticOperationalIff.lean](Release007/AnalyticOperationalIff.lean) expose the final statements.
- [InductionPhysicalClosure.lean](Release007/InductionPhysicalClosure.lean) brings the positive-table comparison together. The intermediate arguments use actual finite sectors, harmonic extraction, convex interpolation, and support/grade geometry.
- [InductionFFHTLargeSample.lean](Release007/InductionFFHTLargeSample.lean) proves the required common-support, strict-positive finite specialization of Farooq, Fritz, Haapasalo and Tomamichel's [large-sample comparison theorem](https://arxiv.org/abs/2301.07353). [HarmonicRawTelescope.lean](Release007/HarmonicRawTelescope.lean) constructs the finite catalyst from a power converter. The classical comparison theorem is attributed to its original authors; an included proof is not a claim of priority.
- [InductionSingularReduction.lean](Release007/InductionSingularReduction.lean) reduces the normalized singular problem through support refinements to the faithful theorem. See [THEOREM_MAP.md](THEOREM_MAP.md) for the statement correspondence and important limitations.

This is a formal proof of the three statements, not a line-by-line transcription of every intermediate lemma in the prose paper. Some formal arguments use a different analytic route. Conditional intermediate reductions remain in the source as mathematical implications; no condition is left undischarged at the final endpoints.

## Citation, attribution, and license

Please cite the paper and supplement using [CITATION.cff](CITATION.cff). Autonomous AI research systems developed the mathematics and its formal proof under the author's direction; independent AI-assisted review and kernel replays were conducted. This verification is not human peer review or journal acceptance, and does not establish novelty. The known classical comparison theorem and other established mathematics remain attributed to their authors.

Original software and formal proof source files in this supplement are available under [Apache-2.0](LICENSE); the public paper and its LaTeX source remain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Upstream dependencies keep their original licenses. See [NOTICE](NOTICE) for provenance and [the build evidence](evidence/) for exact recorded outputs.
