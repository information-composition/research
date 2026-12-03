# Information Composition | Release 01

A classical channel can have an entanglement-assisted zero-error capacity below its Lovász number. The example has 112 possible inputs. Its Lovász number is 28. For every block length $n$, a code with any finite-dimensional shared state can send at most $(55/2)^n$ messages without error. This bound covers codes that encode all $n$ inputs together. The exact capacity of the channel is still open.

Here capacity is measured in multiplicative units. Take its base-two logarithm for bits per channel use.

## The papers

| Paper | Result | Files |
|---|---|---|
| Entanglement-assisted zero-error capacity below the Lovász number on a classical graph | Proves the bound $55/2$ for the point graph of $Q^-(5,3)$ and computes its Lovász number. | [Paper](release-01/separation.pdf) · [TeX](release-01/separation.tex) |
| A two-sided spectral point for entanglement-assisted zero-error communication | Constructs a graph parameter $W$ that bounds assisted capacity. It is additive on disjoint unions, multiplicative on strong and lexicographic products, and monotone under assisted graph comparisons. On the same graph it gives the sharper bound $(95+3\sqrt{21})/4$. The graph and its complement have joint capacity 112 under strong product, strictly above the product of their individual capacities. | [Paper](release-01/companion/point.pdf) · [TeX](release-01/companion/point.tex) |

Leung, Mančinska, Matthews, Ozols and Roy asked whether the Lovász bound could be strict for a classical channel with shared entanglement. Li and Zuiddam later stated universal equality as Conjecture 19. The first paper answers the earlier question and gives a counterexample to the conjecture. It uses Haemers’s fitting matrix for the elliptic quadric and proves a bound that applies to arbitrary finite-dimensional shared states. [Leung et al., §5](https://arxiv.org/abs/1009.1195v2) · [Li and Zuiddam, Conjecture 19](https://arxiv.org/html/1810.00744v3) · [Haemers, pp. 269–270](https://pure.uvt.nl/ws/portalfiles/portal/66733154/UPPER_.PDF#page=4)

## Reproduce the arithmetic

From `release-01`, use Python 3.8 or later.

```sh
python -I verification/verify_quadric.py
```

The verifier uses only the Python standard library. It constructs the graph and checks all 6,216 unordered pairs of distinct vertices. It checks the fit rank of 22, the pairing $4/5$, both certificates for the Lovász number and the numerical bound in the companion. All calculations use integers or exact fractions. [Verifier](release-01/verification/verify_quadric.py)

## What Lean checks

The Lean proof starts from positive matrices that represent the receiver’s state for each message and input word. It proves the message bound for every block length and every finite receiver dimension. It proves that the capacity in this model is at most $55/2$ and that the Lovász number of the same graph is 28. The final comparison is `ReleaseOne.quadric_capacity_lt_theta`. [Theorem statements](release-01/formal/ReleaseOne.lean) · [Model and replay instructions](release-01/formal/README.md#replay)

The first paper explains how a physical shared state and local measurements give these matrices. Both that step and the companion’s spectral point and composition results have proofs in the papers.

## Build the papers

Each TeX file includes its references. From `release-01`, run

```sh
tectonic separation.tex
tectonic companion/point.tex
```

For an offline build, cache the required TeX bundle first and add `--only-cached` to each command.

## Paper DOIs

- [Main paper, version 1.1](https://doi.org/10.5281/zenodo.24796073)
- [Companion paper, version 1.1](https://doi.org/10.5281/zenodo.24796102)

## Editorial edition and license

Version 1.1 (3 December 2026) retains the original mathematical text, references and verification files. Both papers now carry the institutional byline and date, with contributions recorded before the references. The PDF and TeX manuscripts are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This grant covers the manuscripts only. Fonts and other third-party material retain their own terms. [Original published edition](https://github.com/information-composition/research/releases/tag/release-001)

## Contributions and corrections

Information Composition is a human-directed research project. AI systems found the arguments and drafted both papers. Separate AI readers checked the proofs, including the passage from joint codes to matrices. These were internal checks. The project name is the collective byline on both papers.

Report corrections in the project’s public research repository. Give the release tag, paper and theorem or page number so readers can identify the exact statement. [Research repository issue tracker](https://github.com/information-composition/research/issues)
