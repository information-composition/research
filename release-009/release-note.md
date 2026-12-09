# Release 009: the support-nerve criterion

**Official release note · 9 December 2026**  
Erald Cala, Information Composition · [ORCID](https://orcid.org/0009-0001-7907-8294)

## Result

For a fixed pair of finite classical statistical experiments, the possible patterns of shared support of a finite catalyst are the same for quantum and classical catalysts, even when observations have zero probability under some hypotheses. The target is produced by one operation for all hypotheses. On every successful physical output the original auxiliary law is returned exactly and independently.

For a set of hypotheses, “shared support” means a nonzero vector in the intersection of all the corresponding quantum state ranges. On the classical side it means a common positive-probability helper label. The **support nerve** records precisely which sets have that property. It is not the pattern of nonorthogonality or the support-inclusion preorder.

The result covers normalized one-copy, trace-preserving conversion and raw trace-nonincreasing conversion with arbitrary unequal nonnegative row masses, including zero rows. The proof for the latter adds a single unreturned scalar failure column at the end; it never assumes a memory reset on unsuccessful trials. With unrestricted private state-identifying helpers, unrestricted feasibility alone would be a different and often trivial question.

## Relation to Release 007

Release 007 required strictly positive physical input and target probabilities. In that setting it proves stronger results about faithful memories and support inclusion. This paper removes that positivity assumption while retaining the precise nerve invariant. It does not prove an equally small or fully faithful classical replacement for arbitrary zeros, nor an infinite-dimensional, approximate, or correlated-return analogue. The publications should be cited separately: [007 v1.0](https://doi.org/10.5281/zenodo.24963138); [007 v1.1 with formal supplement](https://doi.org/10.5281/zenodo.24978050).

## Evidence

Read the [paper and its seven proof appendices](support_nerve.pdf), [complete LaTeX](support_nerve.tex), [exact verifier guide](verification/README.md), and [replay output](verification/replay.txt). Separate internal mathematical checks and finite arithmetic tests do not constitute external peer review. No Lean verification of this sequel is asserted.

## Literature in context

- [Blackwell, *Equivalent comparisons of experiments*](https://doi.org/10.1214/aoms/1177729032), the finite decision-loss comparison used in the proof.
- [Farooq, Fritz, Haapasalo and Tomamichel, *Matrix majorization in large samples*](https://arxiv.org/abs/2301.07353v2), strict scalar criteria and exact catalysis via powers; and [Verhagen, Tomamichel and Haapasalo](https://arxiv.org/abs/2407.16581v2), classical catalytic comparison with varying supports.
- [Bunth and Vrana](https://doi.org/10.1007/s11005-021-01430-0) on submajorization with operator inequalities; [Gour](https://arxiv.org/abs/2607.01712v4) on catalytic binary discrimination dominance; [Rethinasamy and Wilde](https://arxiv.org/abs/1912.04254v3) on reduced-state return. Their conversion criteria differ from the one-channel, exact product-on-success criterion here.

[Read the plain-language companion](note.md).
