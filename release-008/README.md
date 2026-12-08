# Release 008 | All-cut Schmidt-rank stability and bounded product decompositions

**Erald Cala · Information Composition · 8 December 2026**

- [Paper (PDF)](all_cut_schmidt_rank_stability.pdf)
- [Complete LaTeX source](all_cut_schmidt_rank_stability.tex)
- [DOI: 10.5281/zenodo.24980107](https://doi.org/10.5281/zenodo.24980107)
- [Reproducibility and mathematical checks](verification/README.md)
- [Scoped Lean 4 supplement](formal/README.md)

The exact theorem answers the bounded-border-rank question raised in Sections VIII–IX of [Florido-Llinàs et al., PRX Quantum 6, 040338 (2025)](https://doi.org/10.1103/8sbs-t24w). If every physical bipartition of an arbitrary finite complex tensor has Schmidt rank at most `r`, its border product rank is at most `r^(3(r−1)) r 4^(r−1)`, independent of the number and dimensions of its sites.

The paper also proves a uniform stability theorem. Small root-mean-square rank-`r` Schmidt tails over independent fair cuts imply proximity to a single tensor whose cuts all have rank at most `r` exactly. The same product-count bound therefore works under sufficiently small noise. As a consequence, testing the exact all-cut rank condition on unknown pure states needs a finite number of copies depending only on rank and the distance promise (not system size), with perfect completeness.

The general noise modulus and copy bound are qualitative. The paper does not assert a practical reconstruction algorithm, polynomial dependence on rank, size-independent gate count, or an order-independent ordinary CP rank. A four-site family shows that exact simultaneous repair cannot obey a Hölder exponent greater than one half for ranks at least three.

The mathematical arguments have undergone separate AI-assisted internal reviews. The accompanying finite checks do not constitute a general proof. The Lean supplement proves the exact rank-one case and selected general algebraic lemmas, not the full arbitrary-rank or noisy theorem. There has been no external human peer-review verdict. See the paper's contribution and verification disclosure for details.

Build the paper with:

```sh
tectonic all_cut_schmidt_rank_stability.tex
```

The manuscript and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
