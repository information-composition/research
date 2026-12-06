# Exact Verification Suite — Information Composition Release 005

This directory contains the self-contained exact arithmetic verification script accompanying **Information Composition Release 005** (*Smooth small elementary components from classical matrix invariants*, `../classical_matrix_invariants.pdf`).

## Methodology

Every assertion in `verify_classical_invariants.py` uses **exclusively exact arithmetic** with **zero floating-point proof steps**:

- Exact integer ($\mathbb{Z}$) and rational ($\mathbb{Q}$, `fractions.Fraction`) arithmetic;
- Exact symbolic algebra and `DomainMatrix` RREF over $\mathbb{Q}$, $\mathbb{Q}(r)$, and $\mathbb{Q}(s)$ in SymPy;
- Overflow-safe `int64` finite-field linear algebra over the dual primes $P_1 = 1{,}000{,}003$ and $P_2 = 1{,}000{,}033$.

## Exact Scope Verified (`2,040` assertions)

The script mirrors Parts I–IV of the monograph one-to-one:

1. **Part I ($r = 1$ classification and smoothness):**
   - All $9$ degree-$4$ highest-weight identities in $I_2^2$, the $\operatorname{perm}_n$ $k = 3$ and $\operatorname{Hf}_{2n}$ $\mu = (3,3,1^{2m-6})$ subcases, the Pieri decomposition $(2)\otimes(2,2) = (4,2)\oplus(3,2,1)\oplus(2^3)$, and all exact dimensions and Iarrobino thresholds in Table 2 ($n = 2,\dots,10$, including $\operatorname{perm}_6$ gap $166 > 0$ and $\operatorname{perm}_7$ induction base $3{,}771 > 0$).
   - All-$n$ smoothness ingredients for $[A(\operatorname{perm}_n)]$: Type II rank $m$ ($m = 3,\dots,6$), diagonal Kodaira–Spencer bijection ($n = 4, 5, 6$), and the explicit $\mathbb{G}_m$-equivariant local complete intersection $(\mathcal{B}_{c,d})^{\mathbb{G}_m}$ at $n = 4$ (length $70$, $I_{c,d} \subseteq \mathfrak{m}_x^2$, Gorenstein rank $70/70$).
   - Hafnian twin dichotomy: exact $\mathbb{Q}[t]$ lex Gröbner basis of $I_t$ at $n = 2$ (zero $t$-torsion), direct mod-$p$ $\operatorname{Hf}_6$ multidegree shapes ($\dim\operatorname{Hom}_{-1} = 21$, $\operatorname{Hom}_{-2} = 0$), and Kan's $2^{2n-1}$-term Waring identity ($n = 1, 2, 3$).

2. **Part II (All-powers smoothness, fixed-$\mathbb{A}^{10}$ and fixed-$\mathbb{A}^9$ small components, conormal barrier):**
   - Symbolic Cayley $b$-functions ($\det_2, \det_2^{\mathrm{sym}}, \operatorname{Pf}_4$), isotropic-point Laplacian identity ($d_0 = 3, 4, 6$; $r = 1,\dots,5$), and direct $\operatorname{Sym}^2 \mathcal{H}_{r+1}(\mathbb{C}^3) = S_{2r+2}(\mathbb{C}^3)$ ($r = 1,\dots,5$).
   - Theorem 5.2 (Global Quadratic Linear Type $\operatorname{Sym}^2_S(I) \xrightarrow{\sim} I^2$): symbolic Howe duality signs, dual de Rham Case A(ii) sign $+(\nu_c + 1)$, full-degree and weight checks up to $n = 5$, and direct $\operatorname{Tor}_1^S(I^2,\mathbb{C})_M = 0$ boundary checks at $(3,2,8)$ and $(4,1,6)$.
   - Theorem 5.3 and Corollary 5.4: $\operatorname{Sp}_{2n}$ Weyl product $d(n, r)$, fixed-$\mathbb{A}^{10}$ degree-$10$ polynomials and all-$11$-positive shifted coefficients ($r \ge 1$), Table 3 smooth dimensions, symbolic-in-$\mathbb{Q}(r)$ proof of all $8$ closed-form $\mathrm{SL}_2$-curve formulas ($u_{1,0},\dots,u_{2,0}, c_{r,2},\dots,c_{r,4}$), and exact $\mathbb{Q}$-rank `DomainMatrix` proofs $\operatorname{rank}_{\mathbb{Q}}\mathrm{Cat}_3(F_2(1)) = 28$, $\operatorname{rank}_{\mathbb{Q}}\mathrm{Cat}_4(F_3(1)) = 81$, $\operatorname{rank}_{\mathbb{Q}}\mathrm{Cat}_5(F_4(1)) = 186$, $\operatorname{rank}_{\mathbb{Q}}\mathrm{Cat}_6(F_4(1)) = 209$.
   - Theorem 6.2 ($C_{n, r}$ and fixed-$\mathbb{A}^9$): multigraded brute-force checks for $C_{3, 1}$ and $C_{3, 2}$, degree-$5$ polynomials and $r \ge 6$ positivity (Table 4), crossings at $(4, 2)$ and $(5, 2)$, exact rational Irwin–Hall limits $L_n < n^2 - 1$ ($n = 3,\dots,12$), and Family C Segre annihilation $P_{\mathrm{Segre}} \circ G_C = 0$ on $C_{3, 2}$.
   - Theorem 6.3 and Proposition 6.4 (Conormal barrier and Table 6 catalog): $P \cap I^2 = P \cdot I$ across degrees $2,\dots,7$ on the Segre cone, non-Gorenstein twisted cubic witness ($\ell(I/I^2) = 49 > 48$), $H_3^2$ and $H_3^3$ in $\mathbb{A}^5$, $H_4$ in $\mathbb{A}^7$, literal standard-trace and $\mathrm{SO}_4$ $\det_4^{\mathrm{sym}}|_{\operatorname{tr}=0}$, $2$-diagonal $\mathbb{A}^8$ slice, $(\det_4^{\mathrm{sym}}|_{\operatorname{tr}=0})^2$, and $C_{2,2,2; r}$ ($r = 2, 3$).

3. **Part III (Sharp $r = 2$ Dyson dichotomy, singular local rings, non-reducedness diagnostics):**
   - Thrall plethysm ($n = 2,\dots,6$; $r = 1,\dots,5$), $\operatorname{Sym}^2(\mathbb{S}_{(3,3)})$ plethysm over $\mathbb{Q}$, exact $\mathbb{Q}$ $4$-term syzygy obstructions $-\frac{144}{n(n+1)}$ ($\det_n^2$, $n = 2, 3, 4$) and $-\frac{144(2n-3)!!}{2^n n!}$ ($\operatorname{Pf}_{2n}^2$, $n = 2, 3$), Veronese/Grassmannian-Veronese tangent collapse, and $n = 2$ cubic radicality ($596 = 596$).
   - Exact $\mathbb{Q}(s)$ `DomainMatrix` proofs $\operatorname{rank}_{\mathbb{Q}(s)}\mathrm{Cat}_3(F_{\det, s}) = 65$ and $\operatorname{rank}_{\mathbb{Q}(s)}\mathrm{Cat}_3(F_{\mathrm{Pf}, s}) = 190$, mod-$p$ Lie-orbit and $\partial_s$-transversality lower bounds ($73 \to 74$, $204 \to 205$), smooth tangent upper bounds ($73$ over $P_1, P_2$; $204$ over $P_1$), and all $10$ exact singular component dimensions in Table 5.
   - Proposition 8.1: $D_8^2$ in $\mathbb{A}^8$ (Hilbert function, $8$ extra $I_4$ generators, full TNT, $\dim T = 1{,}269$, order-$t^2$ obstruction, exact $\mathbb{Q}$-ranks $\mathrm{Cat}_3(F_8(1)) = 56$ and $\mathrm{Cat}_2(F_8(1)) = 36$, $\dim T_{[F_8(1)]}\mathcal{V}_{56} = 63$) and diagonal-zero slices of $\det_4$ in $\mathbb{A}^{13}$ and $\mathbb{A}^{12}$.

4. **Part IV (Kadell–Jack–Selberg $\beta \in \{1, 2, 4\}$ trinity and optimality witnesses):**
   - Exact `Fraction` evaluations of $C_n^{(1)}$ ($n = 2,\dots,50$), symbolic 2D/3D Selberg integrals, and exact rational bracket for $\frac{e^4 - 1}{4}$.
   - Exact `Fraction` evaluations of $C_n^{(2)}$ ($n = 2,\dots,15$, crossing at $n = 8$), coefficient-by-coefficient rational Weber–Bessel power-series identity ($t^0,\dots,t^{44}$), and rational bracket for $e^4(I_0(4) - I_1(4))$.
   - Exact `Fraction` evaluations of $C_n^{(4)}$ ($n = 2, 3$) and pure $\mathbb{Z}/\mathbb{Q}$ interval proofs for $C_\infty^{(4)} \in (2{,}892.990,\, 2{,}892.992)$, $C_{37}^{(4)} > 2{,}700$, and $C_{38}^{(4)} < 2{,}849$.
   - Optimality witnesses (Remark 9.2): $\det_3^r \to \frac{121}{56}$, Cayley $\Delta^r$ ($r = 1, 2, 3$), Freudenthal $E_6$ cubic ($4{,}031 > 1{,}430$), and $\mathrm{Sp}_6$ Freudenthal quartic ($\operatorname{rank}\mathrm{Cat}_2 = 105/105$).

## Replay

Requirements: Python 3.10+ with `numpy` and `sympy`.

From the release root directory (`releases/release-005/`), run:

```sh
python -I verification/verify_classical_invariants.py
```

Expected runtime: approximately **10–12 seconds** on a standard desktop CPU.

Expected final output line:

```text
ALL 2040/2040 EXACT ASSERTIONS PASSED in ~10s (ZERO floating-point proof steps)!
```
