# Author-review draft: ternary-input qubit addendum

This draft accompanies [Daniel Burke's original contribution, PR #1](https://github.com/information-composition/research/pull/1), reviewed at commit 552092606edfbb95ae53ab6c94c6f786c8f3ce8d. The original submission and commits remain intact.

- [Draft PDF](ternary_qubit_addendum.pdf)
- [Editable LaTeX](ternary_qubit_addendum.tex)

The lab independently checked both written theorems and the alternative construction, and rebuilt the 14 pinned Lean modules (2,459 jobs) with Lean 4.28.0 and pinned Mathlib. A trust-zero check passed; all 48 axiom reports contained only propext, Classical.choice, and Quot.sound. Lean covers the universal arbitrary-budget existence and exclusion claim of Theorem 1, not the explicit tuning, quantitative Choi margin, Theorem 2, or the parent's binary upper bound. Exact tests supplement the general proof. This is internal lab verification, not external peer review.

## Author review (publication pending)
Author-provided metadata: [PR #2 comment, 10 December 2026](https://github.com/information-composition/research/pull/2#issuecomment-7595754580).

- [x] Byline: Daniel Burke.
- [x] ORCID: [0009-0004-9223-5655](https://orcid.org/0009-0004-9223-5655).
- [x] Correspondence: dan@information-composition.com.
- [x] Contribution: Original proof and Lean formalization (submission #1).
- [x] AI-use statement for the submitted contribution: AI assistants were used to help draft and check the Lean formalization and edit the text. The author reviewed and takes responsibility for all results.
- [x] License: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- [ ] Review the revised manuscript, including the full mathematical scope and exact attribution/disclosure wording. No affiliation has been supplied or inferred; confirm whether one should be included.
- [ ] Confirm any acknowledgements and approve the final revised PDF and LaTeX files, before merging and issuing a separate DOI linked to Release 010.

The checked boxes record author-provided metadata only, not approval of this revised manuscript or permission to publish.

The original Release 010 is unchanged. This draft is not an official publication.
