# A two-thirds lower bound for approximate classical memory

Daniel Burke · [ORCID 0009-0004-9223-5655](https://orcid.org/0009-0004-9223-5655) · 22 December 2026

[PDF](approximate_classical_memory.pdf) · [LaTeX source](approximate_classical_memory.tex) · [DOI 10.5281/zenodo.25552686](https://doi.org/10.5281/zenodo.25552686)

This is a separately citable follow-up to [Release 010](https://doi.org/10.5281/zenodo.25009634), presenting Daniel Burke's proof and Lean 4 formalization from [PR #5](https://github.com/information-composition/research/pull/5). See the [proof and verification index](../README.md) and the [author review and signoff in PR #6](https://github.com/information-composition/research/pull/6) ([metadata and license confirmation](https://github.com/information-composition/research/pull/6#issuecomment-7957065738)). No affiliation or acknowledgments are listed, as requested.

Preprint. Manuscript and LaTeX source licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

| File | SHA-256 |
|---|---|
| `approximate_classical_memory.pdf` | `0e7abf4062c1b36fa1de0fe3fc19bed0b4c673b32a8fdc29cd9bb4abcdfc6030` |
| `approximate_classical_memory.tex` | `45e8a3f7ebdee622b516516e0c900c0b55851f50154702c30e3fe1f012917e57` |

Related publications: [Release 010 parent paper](https://doi.org/10.5281/zenodo.25009634) and Daniel Burke, [*A fixed qubit instrument with unbounded classical label cost*](https://doi.org/10.5281/zenodo.25110742) ([PR #3](https://github.com/information-composition/research/pull/3)). The latter treats exact outputs; the approximate fixed-chart cube-root upper is in [the present proof contribution](https://github.com/information-composition/research/pull/5).

**What the lower bound establishes.** For arbitrary finite, strictly positive, normalized real rows with three inputs and two outputs, a faithful qubit witness, per-row output TV at most ε, and exactly uncorrelated helper return, the worst-case number of classical labels is at least ⌊(2⁻³²⁰/ε)²ᐟ³⌋ for 0 < ε ≤ 2⁻⁵¹². The general midpoint upper is ⌈1/(2ε)⌉. The hard instrument changes with ε. This is not a fixed-instrument lower bound, a sharp exponent, a rational-only theorem for every tolerance, or a lower bound in bits. For the older fixed PR #3 instrument's positive chart, a separate theorem gives an O(ε⁻¹ᐟ³) upper bound.

**Verification scope.** Internal mathematical review checked the arbitrary-label reduction and the written obstruction, including the capacity linear program. The submitted code and proof materials are preserved intact. The written D2 proof uses 6m clustered rows and treats variable word length; the formal worst-case lower uses a sufficient r=1 specialization, with 8m equidistant rows. The fixed-instrument result is formalized separately. The independent Lean 4.28 / pinned Mathlib build (8,092 Lake jobs) passed; all three entry theorems reported only `propext`, `Classical.choice`, and `Quot.sound`. A separately written definition-level restatement and binary TV identity were checked at trust level zero. The 103 manifest entries verified. The vertex and long-word arithmetic checkers also reproduced both of their submitted reference logs byte-for-byte. Independent execution of the exact witness check reported zero failures; the deliberately perturbed control reported six, as expected. The general proof does not rest on fitting numerical examples. This is internal verification, not journal acceptance or external peer review.

**Two editorial clarifications for readers of the source archive.** In the introduction to `pr3-cube-root.md`, the lower inequality is an asymptotic rate up to a constant, not a claim with coefficient 1; use the displayed floor bound above. The three cases actually run by `verification/d2check.py` are (m, r) = (2¹³⁰, 1), (2²⁰⁰, 1), and (2¹⁹², 2), with u = 1/√m; an older case list at the end of `proof/corollary.md` differs. Neither affects the theorem.
