# A label all three can share

*A companion to Release 009 · Erald Cala · Information Composition*

Imagine three possible explanations for a reading: A, B and C. You can borrow an extra clue, but it comes with a rule. If your experiment succeeds, you have to give back a clue with exactly its original distribution. And the returned clue cannot be secretly tied to which reading you produced.

Suppose the clue is a colored slip:

- Under A, you might get **red** or **blue**.
- Under B, you might get **red** or **gold**.
- Under C, you might get **blue** or **gold**.

![With red, blue and gold as columns, each row shares a mark with the other two, but no column has a mark in all three rows.](support_nerve_example.svg)

A and B can both get red. A and C can both get blue. B and C can both get gold. Now ask a different question: is there any color *all three* can get? No. Checking all three pairs didn't tell you that. The probabilities on the slips could change without changing this pattern.

That pattern, written down for every group of hypotheses, is called a **support nerve**. A quantum clue has no built-in list of colored slips, but its possible states have ranges. The quantum version asks exactly which groups have a nonzero direction in all their ranges. This is stricter than asking whether two quantum states are hard to tell apart.

**The result:** if finite quantum clues let one classical experiment produce another exactly while realizing a given pattern, finite classical clues can do the same conversion with precisely the same pattern. This does not mean measuring the quantum clue and writing down the answer. The proof can construct a *different* helper, potentially with more labels. What stays the same is the transformation and which groups share a possibility.

Why did this need another paper after [Release 007](https://information-composition.com/releases/007/)? There we assumed that every physical reading could occur under every explanation. A probability of one in a trillion was fine; **never** was not covered. Never changes the rules: moving positive mass to a forbidden outcome, however little, breaks exactness. This sequel allows those zeros on both sides. It also allows a run to fail. We require an unchanged, independent helper on success; we do not quietly demand it back on failure.

On fully positive tables 007 still has something extra to say about the helper's entire support. This paper doesn't establish that every sparse experiment admits a fully shared helper, or that classical memory is always as compact as quantum memory. It establishes the narrower thing you can test with the slips: for this exact task, quantum memory has no extra *pattern of shared possibilities* that finite classical memory cannot match.

[Read the mathematical paper](support_nerve.pdf) · [See the precise statement and references](release-note.md).
