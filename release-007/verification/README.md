# Release 007 verification

The accompanying `verify_positive_quantum_catalysis.py` is a finite exact-arithmetic adversarial stress suite for the paper **Finite quantum catalysts give no exact advantage in positive classical statistical comparison**.

Run from the `release-007` directory:

```sh
python -I -B verification/verify_positive_quantum_catalysis.py
```

The script uses only the Python standard library. Its self-audit verifies that there are no floating-point or complex literals, forbidden numerical calls, or numerical-library imports. The other five suites stress critical finite instances of the proof's interpolation, harmonic extraction and metric splitting, Newton-hull absorption, graded induction and support-preserving shorting steps. Expected output is recorded in [replay.txt](replay.txt).

This is an independently developed AI-assisted finite stress check, not a formal verification of the general theorem and not external human peer review. The manuscript contains the mathematical proof and defines its precise scope.

The LaTeX source is standalone. Build using XeLaTeX or Tectonic, for example:

```sh
xelatex positive_quantum_catalysis.tex
xelatex positive_quantum_catalysis.tex
# or
tectonic positive_quantum_catalysis.tex
```

