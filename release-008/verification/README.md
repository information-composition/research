# Release 008 verification

These programs stress selected finite algebraic, geometric and probabilistic identities from the paper. They do not prove the uniform compactness theorem, estimate its modulus, or certify external novelty.

## Replay

With Python 3.12 (the checked dependency versions are listed in `requirements.txt`), run from the release directory:

```sh
python -m pip install -r verification/requirements.txt
python -I -B verification/run_all.py
```

A reference run is in [replay.txt](replay.txt). `run_all.py` fails on the first unsuccessful suite.

| Script | Scope and arithmetic |
| --- | --- |
| [verify_exact_all_cuts.py](verify_exact_all_cuts.py) | Exact matrix ranks, reconstruction and commuting factors, exceptional sites, retained cores, Laurent jet interpolation; SymPy and rational arithmetic. |
| [verify_uniform_nuclear.py](verify_uniform_nuclear.py) | Exact Gaussian-integer squarefree masks, ordered-slot normalization, three-by-three minors, real-field W-state obstruction. |
| [verify_profiles_exact.py](verify_profiles_exact.py) | Exact Gaussian-rational and algebraic controls for atomic and diffuse limits, singular Gram matrices, Fock factorization and all cuts of a physical fixture; SymPy. |
| [verify_profiles_numeric.py](verify_profiles_numeric.py) | Numerical complex coherent-overlap convergence, and additional finite symbolic and hostile split controls; NumPy and SymPy. **This suite is not all exact arithmetic.** |
| [verify_average_cuts.py](verify_average_cuts.py) | Exact complex crossing-cut contraction and operator norms, sharp two-pair rank fixture, independent fair color unions, rare named-assignment conditional loss. |
| [verify_square_root_obstruction.py](verify_square_root_obstruction.py) | Exact characteristic-polynomial/rank/slice checks and inverse-perturbation constants for the four-site counterexample. |
| [verify_rank_tester.py](verify_rank_tester.py) | Exact antisymmetric projection probabilities by signed permutation cycles, distinct-outcome bound, Jensen inequality and fair-cut fixtures. |

The [review note](REVIEW.md) records the scope of the mathematical adversarial reviews separately from these finite tests. The [formal supplement](../formal/README.md) has its own kernel replay and scope.

Do not treat the number of successful assertions as a mathematical confidence score. In particular, finite numerical convergence fixtures cannot establish the dimension- and order-independent limiting assertion or a usable noise threshold.
