# Release 010 | Exact memory size in catalytic statistical comparison

**Sharp physical-alphabet thresholds · Erald Cala · Information Composition · 9 December 2026**

[ORCID 0009-0001-7907-8294](https://orcid.org/0009-0001-7907-8294)

- [Read the paper, including all proofs (PDF)](catalyst_size.pdf)
- [Self-contained LaTeX source](catalyst_size.tex)
- [Plain-language companion](note.md) · [Official release note and references](release-note.md)
- [Exact replay suite and instructions](verification/README.md) · [Mathematical review and claim boundary](verification/REVIEW.md) · [SHA-256 manifest](SHA256SUMS)
- [Citation metadata](CITATION.cff) · [License](LICENSE.md)

Our [positive-table theorem (Release 007)](https://doi.org/10.5281/zenodo.24978050) and [support-nerve theorem (Release 009)](https://doi.org/10.5281/zenodo.24997400) establish finite classical replacement in their respective scopes. This paper asks how big the replacement must be.

The central theorem uses one fixed qubit instrument, two physical input symbols and one recorded successful outcome. For any prescribed rational loss cap between zero and one, arbitrarily many distinct finite hypotheses can be selected from the same explicitly parametrized family. A classical helper with exact product return on those successful outcomes requires between ceil(k/3) and k labels for k hypotheses, even if the classical helper may reveal the hypothesis. The state on failure is not constrained, and the success probability may vary across hypotheses. With all outcomes returned and strictly positive normalized binary input and target tables, by contrast, the unrestricted classical size is uniformly bounded by ceil((d²+1)/2) for quantum dimension d, and this bound is sharp.

For strictly positive normalized comparisons:

- A qutrit with three physical inputs and two outputs suffices for unbounded unrestricted classical label size. Three is the sharp minimum physical input count for this phenomenon at dimension three.
- A qubit can also require unbounded unrestricted classical size, with twelve physical inputs and two outputs. Ternary qubit sufficiency is unresolved.
- If the helper's full common-support nerve must be preserved, four fixed faithful qubit states, four hypotheses, and two physical inputs/outputs already force unbounded classical size. The unrestricted minimum of those same instances remains exactly two.

The six results have full written proofs and separate AI-assisted internal mathematical checks. Eleven finite exact suites include independent integrated-paper and stationary-tree checks. They are reproducibility aids, not a full Lean formalization or an external peer-review verdict. The raw loss cap is not finite-precision tolerance; no failure-branch return is assumed. Labels are not bits. We make no general computational-complexity, arbitrary-zero faithfulness, or first-ever quantum memory advantage claim.

**Build:** run `tectonic catalyst_size.tex`. The source is self-contained; the byte-reproducible build uses Tectonic 0.17.0 with `SOURCE_DATE_EPOCH=1796810400`. Python and SymPy reproduce the [exact verification suite](verification/README.md).

Manuscript and original accompanying materials: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
