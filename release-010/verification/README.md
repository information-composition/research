# Exact verification

Run the checks with Python 3 and SymPy installed. This bundle has been replayed with Python 3.12.6 and SymPy 1.13.1.

    python -m pip install -r requirements.txt
    python -I -B run_all.py

Do not run with Python's optimization flag (-O), which disables assertions. The driver uses separate isolated interpreters for every checker. All eleven checkers retain their exact signed source; the raw/ternary checker reads the adjacent faithful independent checker for Gaussian-rational matrix helpers only, not its tests. The integrated-paper script's comment refers to the separate internal mathematical review, which is not a file dependency. All needed inputs and algebraic formulas are embedded in these scripts.

| Script | Finite check |
|---|---|
| verify_raw_binary_qubit.py | 1,307 exact controls; rational success eigenvectors, capacity and cubic identities, endpoint phase and reducible-source trap |
| verify_binary_cost_qubit.py | Exact d=2 sharp fixture, full-rank output, 10 quantum Choi blocks, 10 classical branch matrices, 25 exact product identities in each model, three-tag converter |
| verify_qutrit_ternary_threshold.py | 5,021 exact controls; pole/rank obstruction, rational stationary matrices, positive Choi margins |
| verify_qubit_faithful_growth.py | 1,428 exact controls; four fixed faithful qubits, actual branches and original conservative size bound at five deltas |
| verify_unrestricted_qubit_growth.py | 29-function modular determinant certificate, positive Choi matrices and 60 exact product outputs |
| verify_faithful_qutrit_growth.py | Exact limiting determinant, dual functional and product identities for the alternative qutrit construction |
| independent_qubit_audit.py | 835 independent exact controls of the 12-input qubit construction, including fresh determinant and correlation trap |
| verify_qubit_faithful_independent.py | 3,194 independent exact controls including complementary numerators and improved lower constant |
| verify_raw_and_ternary_independent.py | 8,401 independent exact controls shared across raw and normalized ternary theorems, including determinant count and rational tuning |
| verify_integrated_math.py | 20,182 independent integrated-paper exact assertions across A–F, including a fresh d=3 sharp binary fixture and exact rational 29-by-29 determinant |
| verify_stationary_lemmas.py | 2,959 independent integrated-paper exact assertions for stationary trees, tiny transitions, reducible classes and nonorthogonal invariant quantum supports |

[Replay output](replay.txt) records the actual complete successful run. The output from the original fixed-qubit/faithful checker predates the referee's stronger bound; the independent checkers reproduce the improved bound in Theorem D. Do not add both figures as separate estimates of the minimum.

The universal results are established by the argument in the [paper](../catalyst_size.pdf), not by testing all possible classical helpers. Finite checks certify the displayed algebraic fixtures and identities only. The main checks against arbitrary classical parameters use the proof's irreducible component reduction, Perron spectral-circle obstruction, degree intersections, and uniform positive-polynomial derivative estimates. These scripts are not a Lean proof or evidence of external peer review. The [review summary](REVIEW.md) describes the checked proof seams and boundaries.
