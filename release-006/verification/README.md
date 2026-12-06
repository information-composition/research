# Verification Suite — Information Composition Release 006

This directory contains three self-contained, deterministic Python verification scripts accompanying **Information Composition Release 006** (*Compressed Gorenstein Hilbert Schemes: Odd vs. Even Socle Degrees*). All linear-algebraic certificates run in exact finite-field arithmetic (with explicit runtime exactness guards `< 2^52` for blocked BLAS-3 elimination, pure-`int64` nullspace residual checks, and independent pure-`int64` Gaussian elimination cross-checks), lifting to $\mathbb{Q}$ and $\mathbb{C}$ by standard rank-sandwiched reduction modulo $p$.

## Prerequisites

- Python 3.10+
- `numpy`

No external computer algebra system or floating-point approximation is required.

## Replay Instructions

Run each script independently from the `release-006/` root directory using isolated mode (`python -I`):

```bash
python -I verification/verify_conjecture630.py
python -I verification/verify_fourfold_ray.py
python -I verification/verify_point_cleaving.py
```

## Script Map

### 1. `verify_conjecture630.py` (~8.5 s)
Replays the algebraic engine cross-checks and the first twelve dual-prime ($p \in \{10007, 10009\}$) base certificates for the main paper (*$\Sigma_2$-induction for Iarrobino--Kanev Conjecture 6.30: collapsing the half-plane $n \ge 5$ to the fourfold ray*):

- **Block 1:** Explicit $8$-term $\mathbb{Z}/4\mathbb{Z}$-cyclic quintic $H_{\mathrm{cyc}}^{(4,5)}$ ($\operatorname{rk}\mathrm{Cat}_2 = 10/10$, explicit $10$-element basis of $I_3$, $S'_1 I_3 = I_4$ of rank $31/31$, $9$ explicit linear syzygies, $\operatorname{rk} L(0, 0, 1, -1) = 9/9$, $\dim V_d = \dim S'_d$ for $-3 \le d \le 3$; Proposition 3.1) and sharpness check at $(m = 4, k = 4)$ ($\operatorname{rk} L(a) = 19/20$, $\dim V_1 = 5 > 4$; Remark 3.5).
- **Block 2:** Exact rational Legendre integral values $S(4), S(6), S(8), S(10) > 0$ (Proposition 3.3); Harmonic Saturation $S''_{k-1}(\mathbb{C}^d)\cdot \mathcal{H}_k(\mathbb{C}^d) = S''_{2k-1}(\mathbb{C}^d)$ ($d = 3, 4$; $k = 2, 3, 4$; Lemma 4.1); $m = 3$ near-socle base ($k = 1, 3, 5$ odd and $k = 4, 6$ even; Proposition 4.2); rank-$2$ two-point limiting system $\mathcal{L}(H; Q_0, r_4^{2k-4}, P_0)$ at $m = 4, k = 3, 4$ (Theorem 1, Case B); and direct $\Sigma_2$-limit $I_{\lim}$ at $(6, 5)$ ($\operatorname{codim} = 6/6$).
- **Blocks 3--5:** Confirmation of the $(7, 3)$ exception ($\operatorname{codim} = 8 > 7$) and bit-exact dual-prime TNT base certificates for $(7, 5)$ (bypassing $(7, 3)$), $(5, 5)$--$(5, 13)$, and $(4, 15)$--$(4, 25)$ (Section 5, Corollaries 1 and 2).

### 2. `verify_fourfold_ray.py` (~9.3 s)
Replays the extended fourfold-ray base certificates and structural threshold/family certificates for the main paper (Sections 5 and 6) at $p \in \{10007, 10009\}$ (plus $p = 10039, 13, 19$ for the period-$6$ boundary-wavelet symbol):

- **Block 1:** Dual-prime cyclic-graded TNT certificates for $(4, 27)$ [$\mathbb{Z}/29\mathbb{Z}$, $140$ mons], $(4, 29)$ [$\mathbb{Z}/31\mathbb{Z}$, $160$ mons], $(4, 31)$ [$\mathbb{Z}/37\mathbb{Z}$, $162$ mons], $(4, 33)$ [$\mathbb{Z}/41\mathbb{Z}$, $174$ mons], and $(4, 35)$ [$\mathbb{Z}/43\mathbb{Z}$, $195$ mons] (Section 5, Corollaries 1 and 2; narrowing the open fourfold ray to $j = 2k + 1 \ge 37$).
- **Block 2:** Deterministic $(3k + 2)$-monomial three-line Cauchy--Hankel family $F_k^{\mathrm{tri3}}$ at $k = 7, 8, 9$ ($\operatorname{codim} = [2, 2] = 4$), Hilbert, binomial, and positive-real $r$-quadric variants at $k = 7, 8$, plus the $\Psi_2$ degree-doubling and four-quadric families at $k = 7$ (Section 6.4, Proposition 6.1).
- **Block 3:** Hypersurface multiplicity threshold $e \ge 5$ on $B = S/(z^d)$: $S/(z^4)$ fails ($\operatorname{codim} = 37, 43$ at $k = 5, 6$), whereas $S/(z^5)$ achieves exact minimal codimension $3$ at $k = 6, 7$ (Section 6.2, Theorem 3).
- **Block 4:** Edge-wavelet $d/8$ threshold on $P_r = (x_0 x_2)^r - (x_1 x_3)^r$: sub-critical $r = 3$ ($d = 6$) three-line family at $k = 7, 8$ ($\operatorname{codim}_S(I^2) = 4$), and overdetermined $r = 6$ ($d = 12$) width-$4$ boundary wavelets ($\dim = 3$), $324 \times 216$ period-$6$ symbol of full rank $216/216$ at $p = 10009, 10039$, and exhaustive $0$-drop scans across all $144$ points of $(\mathbb{F}_{13}^\times)^2$ and all $324$ points of $(\mathbb{F}_{19}^\times)^2$ (Section 6.5, Proposition 6.3).

### 3. `verify_point_cleaving.py` (~3.8 s, 73/73 assertions)
Replays all exact finite-field checks and certificates for the companion paper (*Universal point-cleaving of even-degree compressed Gorenstein algebras, the quartic phase transition, and the positive-tangent boundary for connected sums*):

- **Block 1 (`#01`--`#17`, Theorem A):** Inhomogeneous lengths and tangent excesses, symmetric quartic witness $(I_3)^2 = S_6$ ($n = 3, 4, 5$), and exact Yoneda primary obstruction $\mu_2$ (translation kernel, Veronese nullcone, and Jacobian ranks $0, 12, 25$).
- **Block 2 (`#18`--`#35`, Theorem B):** Universal $1$-point cleaving (homogeneous and inhomogeneous), isotropic-catalecticant flat deformations, and exact tangent-space drops.
- **Block 3 (`#36`--`#64`, Theorem C):** Cauchy Residue Theorem smoothing error checks, Alexander--Hirschowitz Terracini ranks, simultaneous and all-$M$ cleaving at $n = 4, 5, 6$, single-prime TNT certification of the all-$21$ cleaved cubic at $n = 6$ ($p = 10007, 10009$), and IFT simultaneous cleaving certificates (including $\dim \mathcal{C}^{(7)}_{7,4} = 321 > 308$).
- **Block 4 (`#65`--`#73`, Theorem D):** Oszer Theorem 7.1 verification for general quintics in $\mathbb{A}^5, \mathbb{A}^6$ and exact connected-sum positive-tangent computations across $j = 3, 4, 5, 6$.
