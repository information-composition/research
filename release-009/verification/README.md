# Verification

From the release directory, use Python 3.12 (the recorded run used 3.12.6):

```sh
python -m pip install -r verification/requirements.txt
python verification/run_all.py
```

The only direct third-party Python dependency is SymPy. The runner prints the interpreter and SymPy versions and LF-normalized SHA-256 of each executed script. It exits nonzero on a failing case. No network, private proof tree, solver service, or credentials are needed to run the checks once the dependency is installed. The exact rational bistochastic construction previously used by one fixture is included as the local module `exact_bistochastic.py`.

[Recorded output](replay.txt) · [Proof-review scope](REVIEW.md) · [Mathematical paper](../support_nerve.pdf)

| Script (prefix `verify_`) | What it can detect |
|---|---|
| `raw_face_coordinate` | Two losses agree on every physical column and axis but differ at the raw row-deficit vector. The least common multiplier in this example is 2. |
| `sequel_second` | Five-row singular support nerve with all pair overlaps but no triple for a specified subsystem; a proper-support virtual telescope; retraction exposing just part of a matrix debt; all-shift grade routing and the actual residual budget. |
| `general_implication_inherited_transfer` | Transfer after refining an oblique matrix metric, including cases where equality is false off the selected projection. |
| `raw_tni_nerve_completion` | Actual successful-return quantities, forbidden returned failure, and completion with one unreturned failure column. |
| `raw_tni_restricted_tight_gluing` | Missing physical target masks and invalid surplus-only shorting, among other restricted-loss checks. |
| `general_implication_local_cutoff` | Finite grading cutoffs with shifted supports and genuine lower-dimensional incidence. |
| `general_implication_tni_secondary` | Varying exactness in different graded sectors; unused real input capacity versus booked target debt. |
| `six_conditional_scope_top` | Six-row example with two conditional reversible pairs and overlapping implications. |
| `finite_joint_path_grade_lift` | Finite joint grading for noncommuting reversible-pair contexts. |
| `graded_two_arrow_alignment` | Two simultaneous donor implications, distinct transferred states, and finite shifted support. |

The quantifiers of the theorem are not reduced to any one finite fixture. These programs are examples, equality/inequality checks and counterchecks against false strengthenings. They are not a formal proof assistant and do not establish novelty.
