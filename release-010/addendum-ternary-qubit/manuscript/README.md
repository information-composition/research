# Author review: Release 010 qubit addendum

These are **two draft options for one separately citable follow-up**, not two releases. Daniel Burke's original proof submissions and commit history remain intact. The original Release 010 is unchanged.

## Proposed combined manuscript (fresh author approval required)

- [Combined author-review PDF (13 pages)](burke_combined_author_review.pdf)
- [Editable combined LaTeX](burke_combined_author_review.tex)

This proposed revision integrates [PR #1](https://github.com/information-composition/research/pull/1) (three-input threshold, tuned exact-cost family and alternative construction; pinned `552092606edfbb95ae53ab6c94c6f786c8f3ce8d`) and [PR #3](https://github.com/information-composition/research/pull/3) (one fixed instrument; pinned `592db4629b9baa10cad056da2b0cebcc6677a3dc`). The fixed-instrument theorem gives `ceil(k/3) ≤ M ≤ k` at distinct real nodes above 1/4; rational nodes give rational tables. Equality in the separate tuned family is not claimed for every fixed-instrument grid.

Both submissions have independently passed mathematical review and exact numerical/algebraic tests. PR #1: the 14-module Lean build (2,459 jobs) and trust-zero replay passed; formalization covers its universal existence/exclusion theorem, not every quantitative formula or exact-cost claim. PR #3: the clean network-disabled Lean 4.28.0 build (20 modules, 2,675 jobs) and independent trust-zero theorem checks passed; all 55 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. Its formal and manuscript proofs use different classical arguments. These are internal checks, not external peer review or a priority determination.

Combined artifact SHA-256:
- PDF: `bc5d6ef364a2d3319569d6021a67ac2b04944be92fdfb25b892e014c795322b6`
- TeX: `a760f9806987f87e0dc4ef336e025fb59cd80a08c5bd5e064d7b6e160a7e7a98`

## Earlier approved manuscript (preserved)

- [Earlier PR #1 author-approved PDF](ternary_qubit_addendum.pdf)
- [Earlier editable LaTeX](ternary_qubit_addendum.tex)

The [author's explicit approval](https://github.com/information-composition/research/pull/2#issuecomment-7610704794) on 11 December covers these earlier files at revision `582da08e2b863ea639911bbb256a074ceee5b248`. They are unchanged. That approval is not transferred to the expanded manuscript.

## Author review (publication pending)

Previously confirmed [author metadata](https://github.com/information-composition/research/pull/2#issuecomment-7595754580): Daniel Burke; ORCID [0009-0004-9223-5655](https://orcid.org/0009-0004-9223-5655); dan@information-composition.com; independent (no affiliation), no acknowledgements. The original PR #1 contribution, AI-use declaration, and CC BY 4.0 were confirmed for the earlier manuscript.

For the combined option, please confirm the expanded scope, exact PDF and LaTeX, sole author byline, contribution and responsibility statements, complete AI/editorial assistance disclosure, and application of CC BY 4.0 to the expanded text before merge and DOI issuance. If you prefer the earlier approved manuscript instead, the earlier files remain available.

**Neither draft is an official release.**