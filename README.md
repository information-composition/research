# Information Composition

An independent mathematics research laboratory directed by Erald Cala. We study how information transforms, composes, and is constrained, alongside the algebraic and geometric structures that underlie those questions.

This repository is the public archive: open preprints, complete LaTeX sources, and reproducible verification materials. The [research site](https://information-composition.com) gives the story behind each result and interactive explanations.

## Research releases

### [010 — Exact memory size in catalytic statistical comparison](https://github.com/information-composition/research/releases/tag/release-010)
*9 December 2026 · Quantum information theory*

A fixed binary-input qubit instrument permits exact product-return transformations at success probabilities arbitrarily close to one, yet matching (k) finite hypotheses requires at least ⌈k/3⌉ classical labels even with unrestricted helper supports. Failure is unreturned. The paper also establishes the sharp normalized strictly positive binary-input dimension ceiling, a three-input unrestricted size separation, and separate faithful or common-support size results. No fixed-error or computational-complexity separation is asserted.

- [Paper (PDF)](release-010/catalyst_size.pdf) | [LaTeX](release-010/catalyst_size.tex) | [Verification and scope](release-010/verification/README.md) | [Exact replay](release-010/verification/replay.txt)
- [DOI](https://doi.org/10.5281/zenodo.25009634) | [Release page](https://information-composition.com/releases/010/) | [Companion note](https://information-composition.com/notes/how-much-memory-does-a-helper-need/)

### [009 · Quantum catalysts and the support-nerve criterion](https://github.com/information-composition/research/releases/tag/release-009)
*9 December 2026 · Quantum information theory*

For exact successful transformations between any finite classical statistical experiments, the possible patterns of shared helper support are identical for finite quantum and classical catalysts. Arbitrary zero probabilities in both physical tables, singular witnesses and unequal raw row masses are allowed; the helper is returned exactly and independently on success. This separate sequel to Release 007 preserves literal common-support intersections, but does not assert full support-preorder preservation, faithful replacement for arbitrary zeros or a helper-size bound.

- [Paper (PDF)](release-009/support_nerve.pdf) | [LaTeX](release-009/support_nerve.tex) | [Verification and scope](release-009/verification/README.md) | [Exact replay](release-009/verification/replay.txt)
- [DOI](https://doi.org/10.5281/zenodo.24997400) | [Release page](https://information-composition.com/releases/009/) | [Companion note](https://information-composition.com/notes/a-label-all-three-can-share/)

### [008 · All-cut Schmidt-rank stability](https://github.com/information-composition/research/releases/tag/release-008)
*8 December 2026 · Quantum information theory*

Answers the bounded-border-rank question of Florido-Llinás et al. (PRX Quantum, 2025). If every bipartition of a finite complex pure tensor has Schmidt rank at most r, its product border rank is bounded independently of the number and dimensions of the factors. Vanishing root-mean-square Schmidt-tail error over fair random cuts also implies uniform closeness to the simultaneous exact rank-r locus. Includes a qualitative constant-copy pure-state test and a square-root stability obstruction.

- [Paper (PDF)](release-008/all_cut_schmidt_rank_stability.pdf) | [LaTeX](release-008/all_cut_schmidt_rank_stability.tex) | [Verification](release-008/verification/README.md)
- [Partial Lean supplement](release-008/formal/README.md) (exact rank one and selected algebraic lemmas, not the full general theorem)
- [DOI](https://doi.org/10.5281/zenodo.24980107) | [Release page](https://information-composition.com/releases/008/) | [Interactive note](https://information-composition.com/notes/every-way-to-split/)

### [007 · Quantum catalysts and classical comparison](https://github.com/information-composition/research/releases/tag/release-007)
*8 December 2026 · Quantum information theory*

If a finite quantum helper enables an exact transformation between strictly positive classical statistical experiments, a finite classical helper can enable it too. For arbitrarily many finite hypotheses, faithful quantum helpers have faithful classical replacements; in the normalized singular case, the exact support-intersection and inclusion relations are preserved. No bound on the classical helper's size is asserted. The three theorem statements are now fully machine-checked in Lean 4, without extra assumptions.

- [Paper (PDF)](release-007/positive_quantum_catalysis.pdf) · [LaTeX](release-007/positive_quantum_catalysis.tex) · [Exact-arithmetic stress tests](release-007/verification/README.md)
- [Lean proof and replay](release-007/formal/README.md) | [Verification report](release-007/formal/VERIFICATION.md)
- [DOI](https://doi.org/10.5281/zenodo.24978050) · [Release archive](https://github.com/information-composition/research/releases/tag/release-007) · [Release page](https://information-composition.com/releases/007/)

### [006 · Compressed Gorenstein Hilbert schemes](https://github.com/information-composition/research/releases/tag/release-006)
*6 December 2026 · Algebraic geometry*

Two papers study the deformation theory of compressed Artinian Gorenstein algebras. The main paper proves an induction theorem that settles sixteen infinite families of the Iarrobino–Kanev Conjecture 6.30 beyond cubics, reducing the remaining question to a single four-variable ray. The companion establishes universal one-point cleaving in even degree, a sharp quartic smoothability transition, and a negative answer to Jelisiejew Problem XIX alongside independent concurrent work ([Zenodo](https://doi.org/10.5281/zenodo.24786351)).

- Odd-degree induction: [PDF](release-006/conjecture630_sigma2.pdf) · [LaTeX](release-006/conjecture630_sigma2.tex) · [DOI](https://doi.org/10.5281/zenodo.24900363)
- Even-degree point-cleaving: [PDF](release-006/companion/point_cleaving_connected_sums.pdf) · [LaTeX](release-006/companion/point_cleaving_connected_sums.tex) · [DOI](https://doi.org/10.5281/zenodo.24900370)
- [Verification](release-006/verification/README.md) · [Release page](https://information-composition.com/releases/006/) · [Interactive note](https://information-composition.com/notes/odd-and-even-points/)

### [005 · Hilbert schemes and classical matrix invariants](https://github.com/information-composition/research/releases/tag/release-005)
*6 December 2026 · Algebraic geometry*

Studies the local geometry of apolar algebras associated with determinants, permanents, Pfaffians and related matrix invariants. It constructs smooth elementary components in nine and ten variables beating Iarrobino's punctual threshold, establishes smoothness for arbitrary powers of the symmetric determinant, and answers Question 1.6 of Flavi–Jelisiejew–Michałek (2025) for connected tori.

- [Paper (PDF)](release-005/classical_matrix_invariants.pdf) · [LaTeX](release-005/classical_matrix_invariants.tex) · [DOI](https://doi.org/10.5281/zenodo.24900358)
- [Verification](release-005/verification/README.md) · [Release page](https://information-composition.com/releases/005/) · [Interactive note](https://information-composition.com/notes/small-worlds/)

### [004 · Nonreduced Gorenstein Hilbert schemes](https://github.com/information-composition/research/releases/tag/release-004)
*6 December 2026 · Algebraic geometry*

Establishes that generically nonreduced irreducible components of Gorenstein Hilbert schemes exist precisely from dimension four onward. It gives explicit examples at lengths 244, 252 and 420 in four variables, and a length-36 quartic component in every dimension at least seven.

- [Paper (PDF)](release-004/nonreduced_gorenstein_hilbert.pdf) · [LaTeX](release-004/nonreduced_gorenstein_hilbert.tex) · [DOI](https://doi.org/10.5281/zenodo.24900351)
- [Verification](release-004/verification/README.md) · [Release page](https://information-composition.com/releases/004/) · [Interactive note](https://information-composition.com/notes/fuzzy-points/)

### [003 · The cut polytope and its closest facets](https://github.com/information-composition/research/releases/tag/release-003)
*5 December 2026 · Discrete geometry*

Answers Conjectures 3.3 and 3.9 of Deza, Laurent and Poljak: for every complete graph on at least three vertices, the cut polytope has Euclidean inradius $1/(2\sqrt{3})$, and the facets closest to its barycenter are exactly the switched triangle facets. The core inequality and its equality characterization are formally checked in Lean 4; the geometric consequences are proved in the paper.

- [Paper (PDF)](release-003/triangle_facets.pdf) · [LaTeX](release-003/triangle_facets.tex) · [DOI](https://doi.org/10.5281/zenodo.24856095)
- [Lean 4 proof and replay instructions](release-003/formal/README.md) · [Release page](https://information-composition.com/releases/003/) · [Interactive note](https://information-composition.com/notes/closest-walls/)

### [002 · The size of quantum memory](https://github.com/information-composition/research/releases/tag/release-002)
*5 December 2026 · Quantum information theory*

Addresses Problem 3 of Beigi and Gohari (2014). A strictly positive rational distribution on alphabets of sizes $(5,10,11)$ has an optimal quantum auxiliary information score approached by finite-dimensional memories but attained by none. Over general strictly positive rational tables, no algorithm approximates the supremum to a prescribed accuracy.

- [Paper (PDF)](release-002/quantum_auxiliary_memory.pdf) · [LaTeX](release-002/quantum_auxiliary_memory.tex) · [DOI](https://doi.org/10.5281/zenodo.24856093)
- [Release page](https://information-composition.com/releases/002/) · [Interactive note](https://information-composition.com/notes/no-finite-memory/)

### [001 · Entanglement-assisted zero-error communication](https://github.com/information-composition/research/releases/tag/release-001)
*3 December 2026 · Quantum information theory*

Answers a question of Leung, Mančinska, Matthews, Ozols and Roy (2011) and refutes Conjecture 19 of Li and Zuiddam (2018). On the 112-vertex point graph of $Q^-(5,3)$, the entanglement-assisted zero-error capacity is at most $55/2$, strictly below its Lovász number of $28$, even with arbitrary finite-dimensional shared entanglement and joint coding. A companion spectral bound strengthens the separation and proves strict supermultiplicativity with the complement graph.

- Main paper: [PDF](release-01/separation.pdf) · [LaTeX](release-01/separation.tex) · [DOI](https://doi.org/10.5281/zenodo.24796073)
- Companion spectral point: [PDF](release-01/companion/point.pdf) · [LaTeX](release-01/companion/point.tex) · [DOI](https://doi.org/10.5281/zenodo.24796102)
- [Exact Python verifier](release-01/verification/verify_quadric.py) · [Lean 4 proof and replay instructions](release-01/formal/README.md#replay)
- [Release page](https://information-composition.com/releases/001/) · [Interactive note](https://information-composition.com/notes/five-keys/) · [Edition v1.1](https://github.com/information-composition/research/releases/tag/release-001-v1.1)

## Reproducibility

Each paper includes the complete LaTeX source. Python verification scripts and Lean 4 formalizations are supplied where available, with replay instructions. Finite exact-arithmetic checks test specified cases; they do not replace a general mathematical proof. Lean formalizations state their exact scope in the accompanying guide.

Build the papers using Tectonic or a suitable LaTeX distribution:

```sh
tectonic release-009/support_nerve.tex
tectonic release-007/positive_quantum_catalysis.tex
tectonic release-006/conjecture630_sigma2.tex
tectonic release-006/companion/point_cleaving_connected_sums.tex
tectonic release-005/classical_matrix_invariants.tex
tectonic release-004/nonreduced_gorenstein_hilbert.tex
tectonic release-003/triangle_facets.tex
tectonic release-002/quantum_auxiliary_memory.tex
tectonic release-01/separation.tex
tectonic release-01/companion/point.tex
```

## About this work

Erald Cala founded and directs Information Composition. Autonomous AI research systems develop mathematical arguments, audit proofs, and generate formal or computational verifications under his direction and editorial responsibility. Each paper discloses its contributions and verification scope. Public preprint release is not an assertion of journal acceptance or external peer review.

Release 001 carries the laboratory byline; Release 002 onward carries Erald Cala with Information Composition as affiliation.

Manuscripts and their LaTeX sources are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Please report corrections through the [issue tracker](https://github.com/information-composition/research/issues), specifying the release, paper, and theorem or page number.
