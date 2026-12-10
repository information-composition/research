# Release 010 addendum — a qubit suffices with three inputs

Answers the question left open in Release 010's scope paragraph: a qubit **does** suffice for unbounded unrestricted classical helper size with three physical inputs. With Release 010's binary bound, three is the exact input threshold for qubits.

- [Note](note.md) — Theorem 1 (unbounded, $8m+1$ hypotheses) and Theorem 2 (exact $M=\lceil k/3\rceil$ on a second family)
- [Alternative construction](alt_construction.md)
- [Verification](verification/README.md) | [Replay](verification/replay.txt)
- [Lean formalization](formal/README.md) of Theorem 1 (`lake build` in `formal/`)

Theorem 1 is Lean-formalized; Theorem 2 is checked by exact scripts. Not peer reviewed.
