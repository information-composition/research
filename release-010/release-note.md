# Release 010: exact memory size in catalytic statistical comparison

**Official release note · 9 December 2026**

Erald Cala, Information Composition · [ORCID](https://orcid.org/0009-0001-7907-8294)

## Result

A borrowed helper can depend on the hidden hypothesis, but the converter has to return that helper unchanged and independent of each successful physical output. The previous existence theorems [007](https://doi.org/10.5281/zenodo.24978050) and [009](https://doi.org/10.5281/zenodo.24997400) show finite classical replacements in their precise scopes. This paper resolves several sharp **size** questions: how many classical helper labels are necessary when a finite quantum register works?

In the success-only model, for every prescribed rational loss cap 0 < ε < 1, we give a single fixed binary-input qubit instrument. On any finite choice of k distinct rational hypotheses from its family, all successful product returns occur with probability at least 1−ε, and every exact classical alternative needs at least ceil(k/3) labels. It may choose its own instrument, arbitrary distributions, and labels revealing the hypothesis. A deterministic hypothesis tag gives an upper bound of k labels. Failure is unreturned; the success probability need not be constant across hypotheses.

In the strictly positive normalized binary-input model, in contrast, every d-dimensional quantum witness admits an unrestricted classical helper with at most ceil((d²+1)/2) labels, and this universal bound is sharp. For a qubit the bound is three.

| Setting | Quantum witness | Physical inputs | Classical size consequence |
|---|---|---:|---|
| Success only, unrestricted | Qubit | 2 | ceil(k/3) to k labels; arbitrarily many hypotheses |
| Success only, unrestricted | Dimension d | 1 | At most d² labels |
| Normalized positive, unrestricted | Dimension d, including singular | 2 | Sharp universal ceil((d²+1)/2) |
| Normalized positive, unrestricted | Qutrit | 3 | Unbounded, with two outputs; sharp input threshold at d=3 |
| Normalized positive, full common support | Four fixed faithful qubit states | 2 | At fixed k=4 unbounded common-support/faithful size; unrestricted minimum exactly 2 |
| Normalized positive, unrestricted | Qubit | 12 | Unbounded, with two outputs; lower input threshold unresolved |
| Normalized positive, full common support | Qutrit | 2 | Alternative complete four-hypothesis construction |

## Exactness and boundaries

The last fixed-hypothesis gap requires preserving a literal common label shared by all hypotheses; it does not imply an unrestricted size gap at fixed k. Under strictly positive normalized input, the minimum with this common label equals the minimum over fully faithful classical helpers. This is not a general faithful-replacement theorem for arbitrary zeros or success-only comparisons.

All returns stipulated in the paper are exact whole-product identities. A small failure probability does not permit an error on a successful output, and adding a failure output does not require its helper to return. The results concern memory labels/register dimension, not running time, computational complexity, or robust approximate advantage. The normalized ternary-qubit question remains open.

## Evidence

[Paper and full proofs](catalyst_size.pdf) · [Standalone LaTeX](catalyst_size.tex) · [Exact replay suite](verification/README.md) · [Recorded replay](verification/replay.txt) · [Review and scope](verification/REVIEW.md).

All six mathematical arguments received separate internal reviews, followed by an independent integrated manuscript reading. The eleven Python/SymPy suites use exact rational arithmetic, not floating optimization. They test specific algebraic constructions and proof identities; they do not replace arbitrary-size mathematical proofs. No full Lean formalization of this paper or external peer-review verdict is claimed.

## Literature in context

- [Blackwell, *Equivalent comparisons of experiments*](https://doi.org/10.1214/aoms/1177729032), the classical common-map framework; [Farooq, Fritz, Haapasalo and Tomamichel](https://doi.org/10.1109/TIT.2024.3352088) and [Verhagen, Tomamichel and Haapasalo](https://doi.org/10.1109/TIT.2025.3585062) on catalytic and large-sample matrix majorization.
- [Fox and Rubin](https://doi.org/10.1214/aoms/1177698326) and [Dharmadhikari and Nadkarni](https://doi.org/10.1214/aoms/1177697202), early stochastic-process examples; [Fanizza, Lumbreras and Winter](https://doi.org/10.1007/s00220-023-04913-4) develop the non-root-of-unity spectral obstruction and noisy process-size lower bounds. The present finite one-step product-return task differs from reproducing an entire process law.
- [Benvenuti and Farina](https://doi.org/10.1016/S0167-6911(98)00098-X) on large positive realization dimensions; [Monràs and Winter](https://doi.org/10.1063/1.4936935) on completely positive realization.
- [Hellman and Cover](https://doi.org/10.1214/aoms/1177696958), finite-memory testing; [Leighton and Rivest](https://doi.org/10.1109/TIT.1986.1057250), positive stationary tree methods; [Aaronson and Drucker](https://arxiv.org/abs/1101.5355), prescribed-bias sensitivity and rational acceptance (Theorem 1 and Lemma 12).

These are important precedents for the mechanisms, not prior statements of the finite returned-helper thresholds. The full bibliography and distinctions are in the [paper](catalyst_size.pdf).

[Read the plain-language companion](note.md).
