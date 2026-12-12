# Release 010 addendum — a qubit suffices with three inputs

Answers the question left open in Release 010's scope paragraph: a qubit **does** suffice for unbounded unrestricted classical helper size with three physical inputs. With Release 010's binary bound, three is the exact input threshold for qubits.

- [Note](note.md) — Theorem 1 (unbounded, $8m+1$ hypotheses) and Theorem 2 (exact $M=\lceil k/3\rceil$ on a second family)
- [Alternative construction](alt_construction.md)
- [Verification](verification/README.md) | [Replay](verification/replay.txt)
- [Lean formalization](formal/README.md) of Theorem 1 (`lake build` in `formal/`)
- [Fixed instrument](fixed-instrument/RESULTS.md) — one fixed normalized ternary-input qubit instrument with $\lceil k/3\rceil\le M\le k$ for every $k$ ([Lean](fixed-instrument/LEAN_NOTES.md), [independent review](fixed-instrument/review/REVIEW.md))

Theorem 1 and the fixed-instrument theorem are Lean-formalized; Theorem 2 is checked by exact scripts. The fixed-instrument result had one independent AI review (verdict: correct). Not peer reviewed.
