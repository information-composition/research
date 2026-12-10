# Author-review draft: ternary-input qubit addendum

This draft accompanies [Dan Burke's original contribution, PR #1](https://github.com/information-composition/research/pull/1), reviewed at commit 552092606edfbb95ae53ab6c94c6f786c8f3ce8d. The original submission and commits remain intact.

- [Draft PDF](ternary_qubit_addendum.pdf)
- [Editable LaTeX](ternary_qubit_addendum.tex)

The lab independently checked both written theorems and the alternative construction, and rebuilt the 14 pinned Lean modules (2,459 jobs) with Lean 4.28.0 and pinned Mathlib. A trust-zero check passed; all 48 axiom reports contained only propext, Classical.choice, and Quot.sound. Lean covers the universal arbitrary-budget existence and exclusion claim of Theorem 1, not the explicit tuning, quantitative Choi margin, Theorem 2, or the parent's binary upper bound. Exact tests supplement the general proof. This is internal lab verification, not external peer review.

## Author review (publication pending)
- [ ] Confirm the manuscript and its mathematical scope.
- [ ] Confirm preferred author name, affiliation (if any), optional ORCID, byline, and acknowledgements.
- [ ] Confirm licensing and AI-assistance disclosure.
- [ ] Approve final files before merging and issuing a separate DOI linked to Release 010.

The original Release 010 is unchanged. This draft is not an official publication.
