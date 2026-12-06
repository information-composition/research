# Exact verification scripts for Release 004

This directory contains three self-contained Python scripts that reproduce every finite-field, $5$-adic, and numerical diagnostic computation cited in *Generically nonreduced components of Gorenstein Hilbert schemes in dimension four and above* (Information Composition Release 004).

All finite-field certificates are exact over $\mathbb{F}_p$ at two independent primes ($p = 10007$ and $p = 10009$). Blocked `float64` BLAS matrix operations enforce exact integer bounds ($< 2^{52}$) via runtime assertions at every step and are cross-checked against independent pure `int64` Gaussian elimination on representative blocks. The smoothable-intersection certificates use pure integer arithmetic modulo $5$ and explicit Newton--Hensel lifting modulo $5^4 = 625$.

## Scripts

- `verify_paper_a.py` (approx. 8 s):
  - **Block 1 (Theorem 1(a)):** Certifies the $\mathbb{Z}/3\mathbb{Z}$-weighted integer witness $F_{13} \in R_{13}(\mathbb{Z}^4)[0]$ at $d = 420$: compression ($\operatorname{rk}\mathrm{Cat}_6 = 84/84$), generation $I = (I_7)$, injectivity $\operatorname{Sym}^2(I_7) \hookrightarrow S_{14}$ ($666/666$), $S_1 I_7^2 = S_{15}$ ($816/816$), split injectivity of $L$ ($2832/2832$, $\dim\operatorname{Obs} = 3108$), all $50/50$ translation gauge identities, and degree-$2$ injectivity $\operatorname{rk}(\mu_2) = 55/55$.
  - **Block 2 (Theorem 2 and Corollary 2):** Certifies the $\mathbb{Z}/7\mathbb{Z}$-weighted witness $(K_8, F_4)$ at $d = 36$ in $\mathbb{A}^7$: all $11$ exact prerequisite ranks ($\operatorname{rk} L = 1079/1079$, $\dim\operatorname{Obs} = 2365$), all $273/273$ translation gauge identities, $\operatorname{rk}(\mu_2) = 251$, $\dim E_3 = 127$, degree-$4$ emptiness ($635/635$ across all $7$ weights), and Corollary 2 Terracini dominance ($36/36$ and $28/28$).
  - **Block 3 (Theorem 3):** Certifies the explicit $4$-orbit mod-$5$ Hensel witnesses for $n = 6$ ($21$ vectors, $56$ equations) and $n = 7$ ($28$ vectors, $84$ equations) and lifts both modulo $5^4 = 625$.

- `verify_d252.py` (approx. 10 s):
  - **Theorem 1(b):** Certifies the $\mathbb{Z}/23\mathbb{Z}$-weighted integer witness $F_{11} \in R_{11}(\mathbb{Z}^4)[0]$ ($w = (0, 1, 7, 9)$) at $d = 252$: $\operatorname{rk}\mathrm{Cat}_5 = 56/56$, $I = (I_6)$, $\operatorname{Sym}^2(I_6) \hookrightarrow S_{12}$ ($406/406$), $S_1 I_6^2 = S_{13}$ ($560/560$), $\operatorname{rk} L = 1540/1540$ ($\dim\operatorname{Obs} = 1820$), all $190/190$ translation gauge identities, $\operatorname{rk}(\mu_2) = 308$, $\dim E_3 = 2400$, and degree-$4$ emptiness $E_4 = 0$ across all $23/23$ weights via characteristic-free Schur-complement partial-derivative elimination (Lemma 4.1, $|S| = 5$).

- `verify_d244.py` (approx. 13 s):
  - **Block 1 (Theorem 1(c)):** Constructs the exact integer witness $(K_{\mathbb{Z}}, F_{\mathbb{Z}})$ over $\mathbb{Z}$ via exact rational RREF at $M = 13$, $w = (0, 1, 11, 5)$, $W_0 = 2$, $q = 5w = (0, 5, 3, 12)$, and certifies dual-prime: $\operatorname{rk}(K_4) = 4$, $\operatorname{rk}(K_4 S_6) = 312$, $\operatorname{rk}\mathrm{Cat}_{4,7} = 35$, $\operatorname{rk}\mathrm{Cat}_{5,6} = 52$ ($d = 244$), $\operatorname{rk}(S_1 K_4) = 16$, $\operatorname{rk}(S_2 K_4) = 40$, $I_d = S_{d-6} I_6$ ($d = 7, \dots, 12$), $\operatorname{rk}(I_5^2) = 10$, $\operatorname{rk}(I_5 I_6) = 104$, $\operatorname{rk}(I_6^2) = 416$ (exact $36 + 76 = 112$ syzygy sandwich, Lemma 4.3), $\operatorname{rk}(S_1 I_6^2) = 560$, $\operatorname{rk} L = 1200/1200$ ($\dim\operatorname{Obs} = 1380$), $150/150$ translation gauge identities, $\operatorname{rk}(\mu_2) = 140$, $\dim E_3 = 2905$, and $E_4 = 0$ across all $13/13$ weights via Left-Inverse Projected Schur Elimination (Lemma 4.2, $|S| = 8$) and exact recursive Schur nonsingularity, plus an explicit non-homogeneous tangent-dimension check ($\operatorname{rk}(I(F)^2) = 530$, $\dim T = 1046$, Lemma 4.4).
  - **Block 2 (Section 7 diagnostics):** Certifies exact dual-prime invariants for $(6, 4, K_6 \subset I_2, d = 29)$ and runs analytic-Jacobian Levenberg--Marquardt complex zero diagnostics for $(6, 4, K_6 \subset I_2, d = 29)$ and compressed $(4, 7, d = 70)$ (clearly distinguished in the manuscript as strong numerical evidence rather than symbolic proof). Pass `--block 1` to run only the exact finite-field certificate without numerical diagnostics.

## Replay

Requires Python 3.10+ with `numpy` (and `scipy` for Block 2 of `verify_d244.py`). From the `release-004/` root directory, run:

```sh
python -I verification/verify_paper_a.py
python -I verification/verify_d252.py
python -I verification/verify_d244.py
```

All three scripts exit with code `0` upon passing every assertion.
