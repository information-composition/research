# Release 009 | Finite quantum and classical catalysts in exact statistical comparison

**Erald Cala · Information Composition · 9 December 2026**  
[ORCID 0009-0001-7907-8294](https://orcid.org/0009-0001-7907-8294)

- [Read the paper (PDF, including proof appendices)](support_nerve.pdf)
- [Self-contained LaTeX source](support_nerve.tex) · [core proof](paper/body.tex) · [technical appendices](paper/appendices.tex) · [readable appendix source](paper/appendices.md)
- [Plain-language article](note.md) · [Official release note and references](release-note.md)
- [Exact regression suite and replay instructions](verification/README.md) · [SHA-256 manifest](SHA256SUMS)

A classical experiment describes what observations are possible under each hypothesis. A catalyst is a borrowed, hypothesis-dependent memory that must be returned unchanged and independent of the successful observation. The theorem determines precisely which **patterns of shared auxiliary support** can occur with finite quantum versus finite classical catalysts: the two sets of patterns coincide, for arbitrary finite physical experiments, including impossible observations on both sides.

“Shared” has a literal meaning. A group of hypotheses shares quantum support when all its helper states have a nonzero vector in common in their ranges. Its classical counterpart is a label that occurs with positive probability under every member of that group. The replacement need not have the same size, support inclusions or ranks. A common classical label does not mean that *every* label is common. Success is exact; no helper is promised on a discarded failure.

This is a separate sequel to [Release 007](https://information-composition.com/releases/007/), not a replacement or a new version of its paper. 007 proves stronger helper-support conclusions for strictly positive physical data. Its [original paper](https://doi.org/10.5281/zenodo.24963138) and [v1.1 with formal supplement](https://doi.org/10.5281/zenodo.24978050) remain separate records.

The mathematical arguments received independent AI-assisted **internal** checks. No external peer-review verdict or formal Lean proof of the present theorem is claimed. Finite exact arithmetic examples are reproducibility aids; the proof for arbitrary finite data is the argument in the PDF.

**Build:** from this directory, run `tectonic support_nerve.tex`. The downloadable TeX is self-contained. The component source and the readable companion under `paper/` are provided for navigation; neither Pandoc nor conversion of the Markdown is needed to build the PDF. Scripts use Python and SymPy; see the linked verifier guide. Manuscript and source: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
