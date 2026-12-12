# Addendum to Release 010: a qubit suffices with three physical inputs

**Status:** proposed contribution, not yet reviewed by the author of Release 010.

Release 010 ([§ Scope](../catalyst_size.tex#L817)) leaves open whether a qubit suffices for unbounded unrestricted classical helper size with three physical inputs: "The normalized ternary threshold is exact as a physical-input threshold at dimension three, but whether a qubit suffices with three inputs is not proved."

**Answer: yes.** For every $m \ge 1$ there are explicit strictly positive rational normalized tables on $8m+1$ hypotheses, three physical inputs and two outputs, with an exact faithful qubit witness, such that every unrestricted classical helper needs more than $m$ labels (Theorem 1). Combined with Release 010's sharp normalized binary bound (Theorem `thm:binary`, $M \le 3$ for qubits on two inputs), **three is the exact physical-input threshold for qubits.**

A second, independently constructed family attains the exact minimum $M = \lceil k/3 \rceil$ for every $k$ (Theorem 2). That exact count is proved for that family only; it is not claimed as a general growth constant.

Both proofs reuse Release 010's own tools unchanged: the closed-class restriction (Lemma `lem:class`) and the uniform stationary-derivative bound (Lemma `lem:trees`), with the same pole/rank obstruction pattern as `thm:ternary` and `thm:qubit12`.

### Scope

- Universal statements rest on the written proofs. The verification scripts check the displayed algebraic fixtures exactly (rational / Gaussian-rational arithmetic); they do not test all classical helpers.
- Theorem 1 is formalized in Lean 4 (Mathlib v4.28.0): `Release010.Ternary.ternary_qubit_unbounded` in [`formal/`](formal/README.md), no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only. The explicit tuning formula and Theorem 2 are covered by the exact verification scripts, not Lean.
- Not externally peer reviewed.
- The raw growth constant and the minimal faithful hypothesis count remain open, as in Release 010.

See [`verification/README.md`](verification/README.md) to replay.

---

## Definitions

Let `I`, `X`, and `Y` be nonempty finite hypothesis, physical input, and physical output sets. The physical rows `p_i`, `q_i` are strictly positive probability laws on `X` and `Y`. A quantum witness uses density operators `H_i` on a common Hilbert space and completely positive (CP) maps `A_{y,x}` on its matrix algebra. For each `x`, the total `sum_y A_{y,x}` is trace-preserving (TP). Exact product return requires `sum_x p_i(x) A_{y,x}(H_i) = q_i(y) H_i` for every `i,y`. A qubit has Hilbert dimension two. A faithful quantum witness has every `H_i` positive definite.

An unrestricted classical helper uses a finite label set `Z`, probability columns `R_i` on `Z`, and nonnegative matrices `B_{y,x}` on `Z` with column-stochastic totals `sum_y B_{y,x}`. It must satisfy `sum_x p_i(x) B_{y,x} R_i = q_i(y) R_i` for every `i,y`. Matrices have destination rows and origin columns. The supports of the `R_i` are arbitrary, and its instrument can be unrelated to the quantum one. `M(P,Q)` is the minimum number of labels over all such helpers with real parameters. One deterministic label per hypothesis gives `M(P,Q) <= |I|` by sampling the designated target row and retaining the label. These are the normalized-model definitions of [Release 010, Section 2](../catalyst_size.tex#L63).

## Theorem 1 — unbounded size with three inputs and a qubit

**Theorem.** For every integer `m >= 1`, there are explicit strictly positive rational normalized tables on `k = 8m+1` hypotheses, three physical inputs and two outputs, with a faithful qubit witness and `M(P,Q) > m`. All witness states have smallest eigenvalue at least `1/4`. The instrument is common to the hypotheses and can depend on `m` through the rational tuning parameter below.

### 1. A stationary qubit and its outcome pencil

Write `S_0 = I_2`, and let `S_1, S_2, S_3` be the Pauli X, Y, Z matrices. We express a Hermitian matrix as `sum_j v_j S_j / 2` and extend real coordinate maps complex-linearly. Let `a = 1/2`, `sigma = (I_2 + a S_1)/2` and define `K(Z) = -(i/2)[S_3,Z]`. On coefficient pairs `(v_1,v_2)` the map `K` acts as `(-v_2,v_1)`, and it annihilates the other directions. For `0 <= t <= 1`, set

```text
D(t) = 1 + t^2
n(t) = (D(t), a, a t, 0)^T
H_t  = [the Hermitian matrix with coefficients n(t)/D(t)]
c(t) = t^4 / D(t)
h(t) = t^3 / D(t).
```

The Bloch vector of `H_t` has length `a/sqrt(D(t)) <= 1/2`, so `H_t >= I_2/4` in PSD order. Directly, `H_t - t K(H_t) = sigma`.

Use the Hermiticity-preserving maps `B_0` and `B_1` given in the same coordinates by

```text
B_0 v = (-(1+a^2)v_2/a, -2v_2, -a v_0 + v_1, 0)^T
B_1   = Id + a J_1,     J_1(Z) = (S_1 Z + Z S_1)/2.
```

Then `(B_0 + t B_1)n(t) = t^3 (1,a,0,0)^T` and `K n(t) = (0,-a t,a,0)^T`. Hence

```text
(B_0 + t B_1 + c(t) K)n(t)
    = (t^3, a(t^3-t c(t)), a c(t), 0)^T
    = h(t)n(t).
```

The last equality follows from `hD=t^3`, `t^3-t c=h`, and `c=t h`. Dividing by `D(t)` proves the whole-matrix eigen-equation on `H_t`.

### 2. The three physical inputs implement both branches

Let `mu = 1/64`, `kappa = 1/1024` and `0 < delta <= 1/216`. On the three input symbols, in order, put

```text
s = (mu, -mu, 0),       e = (1/6, 1/6, -1/3)
p_t = (1/3, 1/3, 1/3) + delta v(t)
v(t) = (32t+c(t), -32t+c(t), -2c(t)).
```

Since `0 <= c(t) <= 1`, `||v(t)||_infty <= 33`. Every coordinate on the segment from `p_* = (1/3,1/3,1/3)` to `p_t` exceeds `1/6`. The coordinates sum to one and satisfy `p_t · s = delta t`, `p_t · e = delta c(t)`. Use `R(Z) = sigma tr(Z)` as the reset map. For physical input `x` and output sign `b in {+1,-1}` define

```text
T_x    = (1-delta^2) Id + delta^2 R + delta s_x K
A_{b,x} = T_x/2 + b kappa delta^2 B_0
               + b kappa delta (s_x B_1 + e_x K).
```

The total `T_x` is TP since `R` is TP and `K` is trace-annihilating. The stationary equation from §1 gives `sum_x p_t(x) T_x(H_t) = H_t`. Averaging each branch and using the outcome pencil gives exact product return with

```text
q_t(b) = 1/2 + b kappa delta^2 h(t).
```

Both physical laws have strictly positive entries. For outputs this follows from `0 <= h(t) <= 1` and the tuning bound. At rational `t,delta` the laws are rational, and all entries of the states and superoperators are Gaussian rational.

**Complete positivity at physical inputs.** Use the paper’s unnormalized Choi convention `Ch(A) = sum_{j,l} E_{jl} tensor A(E_{jl})`, with `|U> = sum_j e_j tensor U e_j`. The identity and reset contribution to each branch Choi matrix is bounded below by

```text
(1-delta^2)|I><I|/2 + delta^2 I_4/8,
```

because `sigma >= I_2/4`. For a map `Z -> V Z + Z V*` the Choi matrix is `|V><I| + |I><V|`. The maps `K` and `B_1` have this form with `V_K = -i S_3/2` and `V_1 = (I_2 + a S_1)/2`, respectively. Thus the entire order-`delta` Choi term is `delta (|W><I| + |I><W|)`, where

```text
W = (s_x/2 + b kappa e_x) V_K + b kappa s_x V_1.
```

Their squared Frobenius norms are `1/2` and `5/8`, so `||W||_F <= mu/2 + kappa/3 + kappa mu < 1/64`. At any vector `xi`, the absolute quadratic form of the cross term is bounded by

```text
2 delta |<I,xi>| |<W,xi>|
    <= |<I,xi>|^2/8 + 8 delta^2 ||W||_F^2 ||xi||^2.
```

The unnormalized Pauli Choi formula `Ch(B) = (1/2) sum_{j,l} B_{jl} S_l^T tensor S_j` gives `||Ch(B_0)|| <= 3` by the absolute entry sum. The isotropic floor lost to the cross term and `B_0` is at most `delta^2 (8/64^2 + 3 kappa) = 5 delta^2/1024 < delta^2/16`. The original rank-one coefficient exceeds `1/8`. Therefore every actual branch has `Ch(A_{b,x}) >= delta^2 I_4/16` and is CP. This verifies the instrument on all three physical symbols.

### 3. The signal escapes every quadratic in the physical input directions

Let `W_2` be the real span of `1,t,c,t^2,tc,c^2`. These are all degree-at-most-two features of the two controls appearing in `p_t`. The six functions and `h` are linearly independent. Indeed, suppose

```text
h = A + B t + C t^2 + (E + F t)c + G c^2.
```

At the two simple poles `t = i,-i` of `c`, which have nonzero residues, the left side has only simple poles, so `G=0`. The ratio of the residues of `h` and `c` is `1/t = -t` at each pole. Thus `E=0`, `F=-1`. But `h+tc=t^3` and has degree three, a contradiction. For a linear dependence among the first six functions alone, the double and simple poles in turn give `G=0` and `E=F=0`, leaving `A=B=C=0`.

Multiplication by `D(t)^2` turns those seven rational functions into integer-coefficient polynomials of degree at most eight. Every nontrivial combination is a nonzero polynomial. Therefore on any nine distinct real nodes the seven evaluation columns have rank seven.

**A uniform rational distance bound on the grid.** Fix `m`, take `k=8m+1`, `N=k+1`, and take the nodes `t_i=i/N` for `i=1,...,k`. On any nine-node subset, choose a nonzero seven-row minor of the seven evaluation columns. In that minor, scale each row by `N^8 D(t_i)^2`, which makes it integral and is at most `4 N^8`. The absolute unscaled determinant is at least `(4 N^8)^(-7)`. Each base-function value has magnitude at most one. As a result, the cofactors of the `h` column, extended by zeros on other rows, give a left annihilator `ell` of the first six columns with `||ell||_1 <= 7 * 6!`. Pairing with `h` gives the signed determinant. Consequently the max-norm distance of the `h`-vector from the evaluation space of `W_2` is at least `1/L`, where

```text
L = (4 N^8)^7 * 7 * 6!.
```

### 4. Uniform classical lower bound with arbitrary supports

Suppose a classical helper uses at most `m` labels. Its averaged total transition is `T(p) = sum_x p(x) sum_y B_{y,x}`. At each hypothesis the helper is stationary for `T(p_t)`, by summing the product equations over outputs. For every strictly positive `p`, the graph of `T(p)` is the union of the three physical total graphs, so the closed irreducible classes are common. A stationary law has no transient mass and restricts to a multiple of the stationary law on each closed class. No physical total transition leaves such a class because it is closed for the positive average, and each individual nonnegative branch has the same restriction. Restricting and renormalizing the product equations therefore lets us assign each hypothesis to any one of its active classes. On that class, its target plus-output probability is the probability `g(p_t)` obtained by applying the instrument to the class stationary law. There are at most `m` classes, so at least nine nodes share a class when `k=8m+1`.

For completeness, the uniform derivative estimate used here is the positive-tree argument of [Release 010, Lemma 4.2](../catalyst_size.tex#L325). For a closed irreducible class of `b <= m` labels, the directed matrix-tree formula gives the stationary coordinates as `U_z(p)/D_C(p)`, where each `U_z` is a sum of products of `b-1` affine transition entries with nonnegative coefficients in `p`, and `D_C = sum_z U_z` is positive. For `b=1` the empty tree has weight one. Multiplying `U_z` by the physical-plus emission at label `z`, namely `sum_x p(x) e_{x,z}` with `e_{x,z}` in `[0,1]`, and summing gives the numerator `N_C` of `g = N_C / D_C`. Both polynomials have nonnegative coefficients and degrees at most `m`, and `0 <= N_C <= D_C` on the probability simplex.

Along `p_* + s v(t)` with `0 <= s <= delta`, all coordinates are at least `1/6` and `||v(t)||_infty <= 33`. The absolute value of the `j`-th derivative of a nonnegative-coefficient polynomial `F` of degree at most `m` is at most `(198m)^j F` on these segments. Each differentiation of a monomial selects a factor and costs at most `33/(1/6)` relative to that factor, with at most `m^j` ordered choices. Differentiating `g D_C = N_C` and successively using `|g| <= 1` gives constants `2,6,26` for the first three derivatives in units of the corresponding powers of `198m`. These bounds hold for every class and every instrument, regardless of its transition magnitudes.

For a class assigned at least nine nodes, take its second-order Taylor polynomial at the same center `p_*`. Evaluating it at `p_t` gives a quadratic in the directions parametrized by `t,c(t)`, hence a function in `W_2`. The uniform remainder bound on each segment is `C_m delta^3`, where `C_m = (26/6)(198m)^3`. At every assigned node, `g(p_t)=1/2+kappa delta^2 h(t)`. Subtracting `1/2` from the Taylor polynomial and scaling by `1/(kappa delta^2)` therefore yields a vector in the evaluation space of `W_2` at distance at most `C_m delta/kappa` from the `h`-vector. The explicit rational choice

```text
delta = min(1/216, kappa/(2 C_m L))
```

makes this at most `1/(2 L)`, contradicting §3 on any nine of the assigned nodes. Hence `M(P,Q) > m`. The deterministic-label construction gives `M(P,Q) <= k`. The binary bound of [Release 010, Theorem B](../catalyst_size.tex#L95) gives `M <= 3` for qubits with two physical inputs. One input also satisfies the bound by splitting it into two identical copies of probability `1/2` at every hypothesis and averaging the two classical converters back to one. Thus three is the smallest physical input count for the unbounded unrestricted qubit phenomenon.

## How the compression works

The qutrit proof of Release 010 uses two distinct conjugate frequency pairs in one stationary resolvent. Directly retaining only one pair in that proof makes its output a quadratic in the two input controls, because two residue conditions allow a linear coefficient multiplying the input control. The present pencil uses a different trace-changing term `t B_1`. It makes `h+tc=t^3`, so the two pole conditions force a cubic polynomial part and exclude a quadratic in the actual two controls. The term `c K` uses the same rotation axis as the stationary pencil, allowing the six independent controls of the twelve-input construction to be replaced here by two. Individual complete positivity follows from the above cross-term estimate.


---

## Theorem 2 — a second family with exact cost ⌈k/3⌉

Fix $\mu=1/64$, $\kappa=1/4096$, and rational $0<\delta\le1/240$. On $0\le t\le1$, define
$$
D=1+t^2,\qquad H_t=\tfrac12(I+(tY_{\rm P}+Z_{\rm P})/(2D)),\qquad
c(t)=-4D+t/D,\qquad h(t)=t^2/D.
$$
Here $X_{\rm P},Y_{\rm P},Z_{\rm P}$ denote the Pauli matrices. Put $\sigma=(I+Z_{\rm P}/2)/2$, $\mathcal L(B)=i[X_{\rm P}/2,B]$ and $J(B)=(Z_{\rm P}B+BZ_{\rm P})/2$. Then $H_t-t\mathcal L(H_t)=\sigma$ because $\mathcal L$ maps the $Y_{\rm P},Z_{\rm P}$ coefficients $(y,z)$ to $(z,-y)$. The Bloch length of $H_t$ is $1/(2\sqrt D)\le1/2$, so $H_t\succeq I/4$.

Use physical inputs $+,-,0$ in this order and set
$$
p_t=(1/3,1/3,1/3)+\delta(32t+c(t),-32t+c(t),-2c(t)),
\qquad
s=(\mu,-\mu,0),\qquad e=(1/6,1/6,-1/3).
$$
The input rows are normalized and every entry is at least $1/6$, since $-8\le c(t)\le0$ and the direction has infinity norm at most 40. Write $B_0$ on the Pauli coefficient column $(v_0,v_x,v_y,v_z)$, in the convention $B=(v_0I+v_xX_{\rm P}+v_yY_{\rm P}+v_zZ_{\rm P})/2$, as
$$
 B_0=
 \begin{pmatrix}1&0&-2&-2\\0&0&0&0\\-2&0&1&0\\0&0&0&0\end{pmatrix}.
$$
The whole-product pencil identity is
$$
 [B_0+2tJ-c(t)\mathcal L](H_t)=h(t)H_t.
$$
Multiply the density coefficient column by $D$ and omit its zero $X_{\rm P}$ coordinate to get $(D,t/2,1/2)$. Applying the pencil to this scaled column gives
$$
 (D-1,\ -2D+t/2-c/2,\ 2tD+ct/2).
$$
Substitution gives $(t^2,t^3/(2D),t^2/(2D))$, as required.

At each physical input use the total map and branch maps
$$
\begin{aligned}
T_x(B)&=(1-\delta^2)B+\delta^2\sigma\operatorname{tr}B+
                 \delta s_x\mathcal L(B),\\
A_{\pm,x}&=T_x/2\ \pm\ \kappa\big[\delta^2B_0+
                         \delta(2s_xJ-e_x\mathcal L)\big].
\end{aligned}
$$
The sums of the branches are TP. For CP, use vectorization $\lvert V\rangle=\sum_a e_a\otimes Ve_a$, $V=iX_{\rm P}/2$, and the unnormalized Choi convention of Release 010. The Choi matrix of each branch is
$$
\tfrac{1-\delta^2}{2}|I\rangle\langle I|+
\tfrac{\delta^2}{2}I\otimes\sigma
+\delta (|W\rangle\langle I|+|I\rangle\langle W|)
\pm\kappa\delta^2\operatorname{Ch}(B_0),
\quad W=(s_x/2\mp\kappa e_x)V\pm 2\kappa s_x Z_{\rm P}/2 .
$$
Here $\|\operatorname{Ch}(B_0)\|\le4$ by half the absolute sum of its Pauli-coordinate entries, and
$\|W\|_F\le 1/128+\kappa/3+2\kappa/64<1/64$ because both $V$ and $Z_{\rm P}/2$ have Frobenius norm at most one. Young's inequality bounds the unsigned cross term on a test vector $\xi$ by
$$
\tfrac18|\langle I,\xi\rangle|^2+8\delta^2\|W\|_F^2\|\xi\|^2.
$$
The rank-one part absorbs the first contribution. The reset gives an isotropic floor $\delta^2/8$, and $8/64^2+4\kappa<1/16$. Thus every physical branch Choi matrix is at least $\delta^2 I_4/16$.

Since $p_t\cdot s=\delta t$ and $p_t\cdot e=\delta c(t)$, the averaged total has $H_t$ stationary, and the displayed pencil identity gives
$$
 \sum_x p_t(x)A_{\pm,x}(H_t)
 = (1/2\pm\kappa\delta^2 h(t))H_t .
$$
These target rows are positive and normalized since $0\le h(t)\le1/2$. The states and maps have Gaussian rational entries at rational $t,\delta$, and the physical tables are rational.

### Nonquadratic signal

Let $W_2=\operatorname{span}_{\mathbb R}\{1,t,c,t^2,tc,c^2\}$. At the two poles $t=\pm i$ the function $c$ has a nonzero simple pole and the ratio of the residues of $h$ and $c$ is $t$ at that pole. If $h=a+bt+dt^2+(e+ft)c+g c^2$, the double poles force $g=0$, then the simple poles force $e=0,f=1$. But $h-tc=4tD$ is cubic. Comparing poles in a putative zero combination of the six features forces $g=e=f=0$, after which $a=b=d=0$. In particular the six features and $h$ are independent over $\mathbb R$.

Multiplying any combination of the seven functions by $D^2$ produces a polynomial of degree at most eight. The independence therefore holds after evaluating on any nine distinct real nodes. On general-position sets, seven nodes suffice, by the same finite-product-of-determinants argument used in the paper. Explicitly, independence implies the existence of a nonzero seven-node determinant formed from these functions. For any finite number of nodes, the product of these nonzero rational determinants over all seven-subsets is nonzero. Density then gives a rational node choice in $(0,1)$ where every such determinant is nonzero.

### Exclusion of every bounded classical competitor

Fix an integer $m\ge1$ and $k=8m+1$ rational nodes $t_i=i/(k+1)$ for $1\le i\le k$. Let $N=k+1$. By Release 010's closed-class lemma, any putative classical competitor on at most $m$ labels assigns every hypothesis to an active closed irreducible class satisfying the exact equations on that hypothesis. Some class must receive a nine-node subset. Its stationary plus-output function is a positive tree quotient, so the paper's uniform derivative bound applies on the whole segment from $(1/3,1/3,1/3)$ to every input row. The direction has infinity norm at most 40 and the input coordinates on the segment are at least $1/6$. Its Taylor polynomial of order two at the common center evaluates to a single member of $W_2$ at the nodes. The Taylor error is at most $C_m\delta^3$, where $C_m=26(240m)^3/6$. At each assigned node subtract $1/2$ and divide by $\kappa\delta^2$. This would put $h$ within $C_m\delta/\kappa$ in maximum norm of $W_2$ on the subset.

The distance has an explicit uniform rational lower bound. On any nine-node subset choose a nonzero seven-by-seven minor of the seven evaluated functions. Multiplying its row at $t$ by $N^8D(t)^2$ gives integers, since the cleared polynomials have integer coefficients and degree at most eight. Each row factor is at most $4N^8$. The determinant is therefore at least $(4N^8)^{-7}$ in absolute value. Cofactors of the column of $h$ give a left annihilator of the six feature columns. The entries in those six columns are at most 64 in absolute value, so the annihilator has $\ell^1$ norm at most $7\cdot6!\cdot64^6$. Extending by zeros to the full subset yields the lower bound $1/L_N$ on the distance, with
$$
L_N=(4N^8)^7\,7\cdot6!\cdot64^6 .
$$
Thus $\delta=\min\{1/240,\ \kappa/(2C_m L_N)\}$ contradicts any competitor on at most $m$ labels. The deterministic hypothesis-tag construction still gives $M\le k$. The argument gives $k=6m+1$ with generic rational nodes and finitely many exact nonzero minors in place of the uniform grid bound.

The paper's normalized binary theorem now gives the exact input-alphabet threshold three for unbounded unrestricted classical size with a qubit. The exhibited maps depend on the tuning parameter. The proof requires exact product return on both outcomes.

### Exact minimal cost on an explicit family

On $0<t\le1/100$, every seven distinct nodes already certify the nonquadratic signal. For a polynomial $\sum_{j=0}^8 a_jt^j$ in the span of the seven functions cleared by $D^2$, direct coefficient comparison gives the two constraints
$$
 L_o=-a_1+a_3-a_5+a_7=0,\qquad
 L_e=16(a_0-a_2+a_4-a_6)+17a_8=0.
$$
If it vanishes on seven such nodes $r_i$, write it as $(At+B)F(t)$ with $F(t)=\prod_i(t-r_i)$, and denote the elementary symmetric functions of the $r_i$ by $e_j$. Then
$$
 L_o(F)=1-e_2+e_4-e_6>0,\qquad
 L_o(tF)=-e_1+e_3-e_5+e_7<0 .
$$
The first sign follows from $e_j\le\binom7j100^{-j}$. For the second, $j e_j\le \binom6{j-1}100^{1-j}e_1$ gives $e_3+e_7<e_1$. Also $L_e(F)=-16 L_o(tF)>0$ and $L_e(tF)=16L_o(F)+1>0$. Consequently $L_o((At+B)F)=0$ forces $A,B$ to have the same strict sign unless both vanish, and $L_e((At+B)F)=0$ forces both to vanish. Independence of the underlying functions finishes the seven-node claim.

The analogous columns $1,t,c,h$, after clearing $D$, satisfy $4a_1-4a_3+a_4=0$ in degree at most four. A nonzero polynomial in their span vanishing on four nodes in the small interval would be a multiple of their monic product, for which $4a_1-4a_3+a_4=1+4(e_1-e_3)>0$. This is impossible because $e_3<e_1$ by the same estimate. The underlying four functions are independent by the seven-function result. Thus a closed class with one label can cover at most three nodes, since its response is affine in the input features. Any class with two or more labels can cover at most six nodes, by the Taylor argument with a seven-node subset.

Take any $k\ge1$ and $t_i=i/[100(k+1)]$ for $1\le i\le k$. Use $m=k$ in $C_m$ and use $N=100(k+1)$ in $L_N$ and the tuning bound. Any minimum classical witness uses at most $k$ labels by tagging, so the Taylor exclusion applies. Each class of size $b$ covers at most $3b$ nodes, which gives $M\ge\lceil k/3\rceil$.

For the reverse inequality, group the nodes into triples and possibly one smaller group. The function $c$ is strictly concave on this interval, since $c''=-8+2t(t^2-3)/D^3<0$. Thus each triple's three rows $(1,t,c)$ are independent, and each smaller group has full row rank as well. Fit $h=a+bt+dc$ separately on each group, with rational coefficients. On each label, output plus with probability
$$
 1/2+\kappa\bigl(\delta^2a+\delta b s_x+\delta d e_x\bigr)
$$
at physical input $x$, and retain the label. This exactly matches the group's whole-product equations. If needed, decrease $\delta>0$ further so all these finitely many probabilities are in $(0,1)$. For instance also take the minimum with $1/[4\kappa(1+\max_{\rm groups}(|a|+|b|+|d|))]$, using $\delta\le1$ and $|s_x|,|e_x|\le1$.

This proves $M=\lceil k/3\rceil$ for the fully specified rational family after that tuning. In particular $k=3m+1$ gives $M=m+1$. The linear growth here is for the normalized ternary construction. The raw growth constant is a separate question.
