# Information Composition — Published Releases

Public archive of published papers, LaTeX sources, Lean 4 formalizations, and exact verification scripts from **Information Composition** ([information-composition.com](https://information-composition.com)).

## Releases

### [Release 006](https://github.com/information-composition/research/releases/tag/release-006) · Compressed Gorenstein Hilbert schemes: odd induction and even point-cleaving *(6 December 2026)*

Dual-paper algebraic geometry bundle resolving the odd- and even-degree deformation structure of compressed Artinian Gorenstein algebras. The main paper proves a computer-free $\Sigma_2$-induction theorem for trivial negative tangents across all $n \ge 5, k \ge 2$, resolving Iarrobino–Kanev Conjecture 6.30 (Jelisiejew Problem XVIII) for sixteen complete infinite families beyond cubics ($n \ge 5, j \in \{5,\dots,13\}$ bypassing the smoothable $(7,3)$ exception via $(7,5)$, and all $n \ge 4, j \in \{15,\dots,35\}$) and collapsing the entire remaining two-dimensional conjecture to the one-dimensional fourfold ray $(n = 4, j \ge 37)$, together with computer-free $\mathbb{Z}$-grading and monomial-order obstructions and all-$k$ compression of the $(3k+2)$-monomial Cauchy–Hankel family. The companion paper establishes universal inhomogeneous $1$-point cleaving via the trace identity $\langle \alpha, F_{2k} \rangle = M$, exact $\dim \mathcal{C}^{(1)}_{n,2k} = \dim \mathcal{L}_{n,2k} + n$, the Isotropic-Catalecticant Flat Deformation Theorem (resolving Jelisiejew Problem XIX negatively alongside independent concurrent work by `sntntHb`, Zenodo `10.5281/zenodo.24786351`), the sharp quartic smoothability phase transition across all $n \ge 2$, and the exact connected-sum positive-tangent decomposition pinning down the scope of Oszer's non-reducedness criterion.

- **Author:** Erald Cala (Information Composition)
- **Papers:**
  - *$\Sigma_2$-induction for Iarrobino–Kanev Conjecture 6.30: collapsing the half-plane $n \ge 5$ to the fourfold ray:* [PDF](release-006/conjecture630_sigma2.pdf) · [TeX](release-006/conjecture630_sigma2.tex) · [Zenodo DOI (`10.5281/zenodo.24900363`)](https://doi.org/10.5281/zenodo.24900363)
  - *Universal point-cleaving of even-degree compressed Gorenstein algebras, the quartic phase transition, and the positive-tangent boundary for connected sums:* [PDF](release-006/companion/point_cleaving_connected_sums.pdf) · [TeX](release-006/companion/point_cleaving_connected_sums.tex) · [Zenodo DOI (`10.5281/zenodo.24900370`)](https://doi.org/10.5281/zenodo.24900370)
- **Verification:** [Exact dual-prime Python verifiers & replay guide](release-006/verification/README.md) (`verify_conjecture630.py`, `verify_fourfold_ray.py`, `verify_point_cleaving.py`)
- **Links:** [Release page](https://information-composition.com/releases/006/) · [Interactive note](https://information-composition.com/notes/odd-and-even-points/)

---

### [Release 005](https://github.com/information-composition/research/releases/tag/release-005) · Smooth small elementary components from classical matrix invariants *(6 December 2026)*

Develops a unified local Hilbert-scheme theory for Macaulay apolar Artinian Gorenstein algebras of all five classical matrix invariants ($\det_n, \operatorname{Pf}_{2n}, \det_n^{\mathrm{sym}}, \operatorname{perm}_n, \operatorname{Hf}_{2n}$), arbitrary powers of the three Dyson families ($\beta \in \{1, 2, 4\}$), and connected-torus Segre products $C_{n,r}$. Constructs the first smooth, generically Gorenstein small elementary components beating Iarrobino's $(N-1)(d-1)$ punctual threshold in fixed $\mathbb{A}^{10}$ (all $r \ge 1$, ratio $\to 20/27$) and fixed $\mathbb{A}^9$ ($r \ge 6$, ratio $\to 79/88$), proves unconditional all-$(n, r)$ smoothness of $[A((\det_n^{\mathrm{sym}})^r)]$ via global quadratic linear type, determines exact complete local rings and component dimensions for singular $\det_n^2$ and $\operatorname{Pf}_{2n}^2$, resolves Question 1.6 of Flavi–Jelisiejew–Michałek (2025) for connected tori, and proves the Kadell–Jack–Selberg Dyson trinity driving the sub-Iarrobino ratio to $O(1/N) \to 0$ (Jelisiejew Problem XXII).

- **Author:** Erald Cala (Information Composition)
- **Files:** [Paper (PDF)](release-005/classical_matrix_invariants.pdf) · [LaTeX source](release-005/classical_matrix_invariants.tex) · [Exact Python verifier & replay guide](release-005/verification/README.md) (`2,040/2,040` zero-float exact assertions)
- **Links:** [Zenodo DOI (`10.5281/zenodo.24900358`)](https://doi.org/10.5281/zenodo.24900358) · [Release page](https://information-composition.com/releases/005/) · [Interactive note](https://information-composition.com/notes/small-worlds/)

---

### [Release 004](https://github.com/information-composition/research/releases/tag/release-004) · Generically nonreduced components of Gorenstein Hilbert schemes in dimension four and above *(6 December 2026)*

Proves that generically nonreduced irreducible components of the Gorenstein Hilbert scheme $\operatorname{Hilb}_d^{\mathrm{Gor}}(\mathbb{A}^n)$—and of high-degree Veronese cactus schemes $\mathfrak{K}_d(\nu_D(\mathbb{P}^n))$ ($D \ge 2d$)—exist if and only if $n \ge 4$. Establishes explicit elementary generically nonreduced components in $\mathbb{A}^4$ at lengths $d = 420$ (degree-$2$ injective obstruction), $d = 252$ (characteristic-free Schur elimination), and $d = 244$ (left-inverse projected Schur elimination), yielding generically nonreduced components for all $n \ge 4, d \ge 244$, at least two distinct generically nonreduced components of $\operatorname{Hilb}_{252}^{\mathrm{Gor}}(\mathbb{A}^4)$, a low-length quartic component at $d = 36$ for all $n \ge 7$ (closing every open dimension left by Oszer `arXiv:2601.03179`), and smoothable intersections in $\mathbb{A}^6$ and $\mathbb{A}^7$.

- **Author:** Erald Cala (Information Composition)
- **Files:** [Paper (PDF)](release-004/nonreduced_gorenstein_hilbert.pdf) · [LaTeX source](release-004/nonreduced_gorenstein_hilbert.tex) · [Exact dual-prime Python verifiers & replay guide](release-004/verification/README.md)
- **Links:** [Zenodo DOI (`10.5281/zenodo.24900351`)](https://doi.org/10.5281/zenodo.24900351) · [Release page](https://information-composition.com/releases/004/) · [Interactive note](https://information-composition.com/notes/fuzzy-points/)

---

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
# Release 006
tectonic release-006/conjecture630_sigma2.tex
tectonic release-006/companion/point_cleaving_connected_sums.tex

# Release 005
tectonic release-005/classical_matrix_invariants.tex

# Release 004
tectonic release-004/nonreduced_gorenstein_hilbert.tex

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
