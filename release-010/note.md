# How much memory does a helper need?

*A companion to Release 010 · Erald Cala · Information Composition*

Imagine a small experiment trying to distinguish different explanations for a reading. Borrow an extra clue, carry out the experiment, then give the clue back. The rule is strict: after getting the new reading, the returned clue must have exactly its original probability distribution (or quantum state), independent of which new reading you produced.

Two of our earlier papers asked whether the clue needed to be quantum at all. In their stated domains, some finite classical replacement is always possible. But that leaves a rather different question. How much ordinary memory would the replacement use?

An ordinary helper could be a register of colored slips. If there are thirty possible explanations, an easy but potentially expensive trick is to use thirty labels, each identifying an explanation. The converter can simply sample the desired reading and keep the label. We allow that trick. We also allow a classical replacement to design an entirely different converter and its own distribution of slips.

**What the new theorem shows:** there are families of these experiments for which a single qubit works, yet the classical replacement needs more and more labels as the number of explanations grows. With thirty explanations, the proof forces at least ten classical labels. With three hundred it forces at least a hundred. It is the same fixed quantum instrument for every finite choice of explanations from the family, not a larger quantum memory as the list grows.

There is an important catch. That result uses a success-only return rule. We can choose the probability of failure to be at most one percent (or any other fixed positive rational cap), but the helper is only promised back unchanged on successful runs. The success probabilities may differ between explanations. We do not assume the helper comes back on failure.

Now change the rule: every outcome must return the helper, and the two possible physical inputs have positive probabilities. In this normalized binary setting a qubit is **always** replaceable by at most three unrestricted classical labels, with positive normalized target tables. There are examples that actually need all three.

![Two different exact return rules with two physical inputs: the success-only theorem requires at least ten labels with thirty hypotheses, whereas the strictly positive normalized theorem needs at most three unrestricted labels for any qubit.](memory_size_threshold.svg)

That contrast is the reason this is more than a collection of large examples. The number of input symbols and the exact rule for returning information matter. If you allow three different physical input symbols instead of two, a qutrit (a three-level quantum register) can again need arbitrarily many ordinary labels, even when every output is returned. A qubit can do this with twelve inputs. Whether three already suffice for a qubit is one of the questions we have not answered.

There is another distinction if we insist on keeping a shared possibility from the original helper. Four fixed quantum states can, across a family of two-input/two-output experiments, force a classical helper with a label shared by all four explanations to grow without bound. But remove just that shared-label requirement from those same experiments and two classical labels suffice. This is a different kind of memory cost, not unbounded unrestricted memory with only four explanations.

The mathematics builds on an old phenomenon in finite-state processes: requiring probabilities to be nonnegative can force a much larger ordinary model than its linear dimension suggests. Fox and Rubin, Dharmadhikari and Nadkarni, and more recently Fanizza, Lumbreras and Winter studied such obstructions for stochastic processes. Here the prescribed data are finitely many statistical rows and a specific exact returned-product rule. We don't require the classical converter to reproduce an entire quantum process.

None of this says a qubit performs every classical simulation cheaply, or that it runs a computation faster. The number of labels is a memory-alphabet size; ten labels are not ten bits. An approximate solution can be much cheaper because tiny probability differences need not be reproduced exactly. Our claim is deliberately about the price of exactness.

The relationship between our three papers is now clearer: [007](https://doi.org/10.5281/zenodo.24978050) asks whether a classical helper exists on positive data, [009](https://doi.org/10.5281/zenodo.24997400) asks which patterns of shared possibilities it can preserve, and 010 asks how much memory it may need.

[Read the mathematical paper](catalyst_size.pdf) · [See the precise statements and verification](release-note.md).

## References

- M. Fox and H. Rubin (1968), [*Functions of processes with Markovian states*](https://doi.org/10.1214/aoms/1177698326); S. W. Dharmadhikari and M. G. Nadkarni (1970), [*Some regular and non-regular functions of finite Markov chains*](https://doi.org/10.1214/aoms/1177697202).
- M. Fanizza, J. Lumbreras and A. Winter (2024), [*Quantum theory in finite dimension cannot explain every general process with finite memory*](https://doi.org/10.1007/s00220-023-04913-4).
- S. Aaronson and A. Drucker (2011), [*Advice coins for classical and quantum computation*](https://arxiv.org/abs/1101.5355); F. T. Leighton and R. L. Rivest (1986), [*Estimating a probability using finite memory*](https://doi.org/10.1109/TIT.1986.1057250).
