# Information Composition — Published Releases

Public archive of published papers, LaTeX sources, Lean 4 formalizations, and exact verification scripts from **Information Composition** ([information-composition.com](https://information-composition.com)).

## Releases

### [Release 003](https://github.com/information-composition/research/releases/tag/release-003) · The inradius of the cut polytope and its closest facets *(5 December 2026)*

Proves Conjectures 3.3 and 3.9 of Deza, Laurent and Poljak (*The Cut Cone III*, 1992/1993; Conjecture 31.7.1 in *Geometry of Cuts and Metrics*): for every $d \ge 3$, every nonnegative normalized quadratic $f(x) = 1 + \sum_{i<j} c_{ij}x_i x_j \ge 0$ on $\{\pm 1\}^d$ satisfies $\sum_{i<j} c_{ij}^2 \le 3$, with equality precisely for switched triangles. Consequently, the cut polytope of $K_d$ has unique inscribed Euclidean ball centered at $(1/2,\dots,1/2)$ of radius $1/(2\sqrt{3})$, tangent precisely at the switched triangle facets.

- **Author:** Erald Cala (Information Composition)
- **Files:** [Paper (PDF)](release-003/triangle_facets.pdf) · [LaTeX source](release-003/triangle_facets.tex) · [Lean 4 proof & build guide](release-003/formal/README.md)
- **Links:** [Zenodo DOI (`10.5281/zenodo.24856095`)](https://doi.org/10.5281/zenodo.24856095) · [Release page](https://information-composition.com/releases/003/) · [Interactive note](https://information-composition.com/notes/closest-walls/)
- **Lean 4 scope:** Checks $V \le 3$ and the exact switched-triangle equality characterization (`CutCube.nonnegative_cube_energy_le_three`, `CutCube.nonnegative_cube_equality`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only). The geometric steps to the Euclidean ball and max-cut bound are proved in the paper.

---

### [Release 002](https://github.com/information-composition/research/releases/tag/release-002) · No finite dimension bound for two classical readouts *(5 December 2026)*

Addresses Problem 3 of Beigi and Gohari (*IEEE Trans. Inform. Theory* 60, 2014): constructs an explicit strictly positive rational distribution on alphabets $(5, 10, 11)$ whose supremum $\sup_{F-X-(Y,Z)}[I(F;Y)-I(F;Z)]$ is approached by finite-dimensional quantum auxiliaries but attained by none, and proves that over general rational tables no algorithm can approximate the supremum to requested tolerance (via quantum 3-coloring, citing Harris *CMP* 2026 and an independent route from Culf–Mastel Theorem 8.7).

- **Author:** Erald Cala (Information Composition)
- **Files:** [Paper (PDF)](release-002/quantum_auxiliary_memory.pdf) · [LaTeX source](release-002/quantum_auxiliary_memory.tex)
- **Links:** [Zenodo DOI (`10.5281/zenodo.24856093`)](https://doi.org/10.5281/zenodo.24856093) · [Release page](https://information-composition.com/releases/002/) · [Interactive note](https://information-composition.com/notes/no-finite-memory/)

---

### [Release 001](https://github.com/information-composition/research/releases/tag/release-001) · Entanglement-assisted zero-error capacity below the Lovász number *(3 December 2026)*

Disproves Conjecture 19 of Li and Zuiddam (2018) and answers Section 5 of Leung, Mančinska, Matthews, Ozols and Roy (2011): for the 112-vertex collinearity graph $G$ of the elliptic quadric $Q^-(5,3)$, $\Theta_*(G) \le 55/2 < 28 = \vartheta(G)$ for arbitrary finite-dimensional shared entanglement and joint codes at every block length. The companion paper constructs a multiplicative spectral point $W$ achieving $W(G) \le (95+3\sqrt{21})/4 < 28$ and strict supermultiplicativity with the complement.

- **Papers:**
  - *Entanglement-assisted zero-error capacity below the Lovász number on a classical graph:* [PDF](release-01/separation.pdf) · [TeX](release-01/separation.tex) · [Zenodo DOI (`10.5281/zenodo.24796073`)](https://doi.org/10.5281/zenodo.24796073)
  - *A two-sided spectral point for entanglement-assisted zero-error communication:* [PDF](release-01/companion/point.pdf) · [TeX](release-01/companion/point.tex) · [Zenodo DOI (`10.5281/zenodo.24796102`)](https://doi.org/10.5281/zenodo.24796102)
- **Verification:** [Exact Python verifier](release-01/verification/verify_quadric.py) (`python -I verification/verify_quadric.py` from `release-01`) · [Lean 4 formalization](release-01/formal/README.md#replay) (`ReleaseOne.quadric_capacity_lt_theta`)
- **Links:** [Release page](https://information-composition.com/releases/001/) · [Interactive note](https://information-composition.com/notes/five-keys/) · [Edition v1.1 tag](https://github.com/information-composition/research/releases/tag/release-001-v1.1)

---

## Building the papers

Each `.tex` file is self-contained (including its bibliography) and compiles with `tectonic` or `pdflatex`:

```sh
# Release 003
tectonic release-003/triangle_facets.tex

# Release 002
tectonic release-002/quantum_auxiliary_memory.tex

# Release 001
tectonic release-01/separation.tex
tectonic release-01/companion/point.tex
```

## License, contributions and corrections

All published PDF and TeX manuscripts are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Information Composition is an independent research laboratory founded and directed by **Erald Cala**. Autonomous AI systems develop mathematical arguments, audit proofs, and generate formal/computational verifications under human direction and editorial responsibility. Each paper records its exact contribution and formalization scope before the references. (Release 001 carried the institutional byline; Release 002 onward carries `Erald Cala` with `Information Composition` as affiliation.)

Report corrections on the [issue tracker](https://github.com/information-composition/research/issues) with the release tag, paper, and theorem or page number.
