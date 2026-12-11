STATUS: SOLVED
One fixed normalized ternary-input, binary-output qubit instrument works for all experiment sizes.
Every finite selection of $k$ distinct rational parameters $u>1/4$ gives strictly positive rational tables.
The faithful states satisfy $H_u\succeq I_2/4$, with exact product return on both outputs.
Every unrestricted classical helper for those $k$ hypotheses needs at least $\lceil k/3\rceil$ labels.
The third input supplies a normalization correction while preserving an endpoint spectral obstruction.

# A single fixed quantum instrument with unbounded classical memory

## Model

Let $I,X,Y$ be nonempty finite sets of hypotheses, physical inputs, and physical outputs. Each row $p_i$ of $P$ and each row $q_i$ of $Q$ is a strictly positive probability law on its alphabet. A faithful qubit witness has trace-one positive-definite matrices $H_i$ on $\mathbb C^2$ and common complex-linear completely positive (CP) maps $A_{y,x}$ on $2\times2$ matrices. For each input $x$, $T_x=\sum_y A_{y,x}$ is trace-preserving (TP). Exact product return requires
$$
\sum_x p_i(x)A_{y,x}(H_i)=q_i(y)H_i
\qquad(i\in I,\ y\in Y).
$$
The helper is returned unchanged and independent of the output conditional on the hypothesis.

An unrestricted classical helper has a nonempty finite label set $Z$, arbitrary real probability columns $R_i$ on $Z$, and common nonnegative real matrices $B_{y,x}$ with destination rows and origin columns. The sums $\sum_y B_{y,x}$ are column stochastic, and $\sum_x p_i(x)B_{y,x}R_i=q_i(y)R_i$ holds for every $i,y$. The supports of $R_i$ are arbitrary, and the quantum and classical instruments can be unrelated. The minimum $M(P,Q)$ is the smallest $|Z|$ over all such witnesses, with $+\infty$ for an empty minimum. Using one deterministic label per hypothesis, retaining the label, and sampling its target row gives $M(P,Q)\le |I|$. The normalized model allows any finite hypothesis count. [Release 010, Model and statements](../../catalyst_size.tex)

## PROVED

**Theorem.** There are six fixed CP maps $A_{y,x}$ for $x\in\{0,1,2\}$, $y\in\{+,-\}$, with TP totals at every input, and a family $(p_u,q_u,H_u)_{u>1/4}$ of strictly positive normalized physical rows and faithful qubit states with $H_u\succeq I_2/4$. The same six maps give exact product return at every parameter. At rational $u$ the rows are rational and the states and fixed maps have Gaussian-rational entries. For every $k\ge1$ and every choice of $k$ distinct parameters, the tables satisfy
$$
\lceil k/3\rceil\le M(P,Q)\le k.
$$
In particular, for each integer $m\ge1$, take $k=3m+1$ and $u_j=3/4+j/[2(k+1)]$ for $1\le j\le k$. Every unrestricted classical helper on any label count $1\le |Z|\le m$ is excluded. A zero-label set carries no probability column.

### Fixed maps and exact quantum returns

Write $X_{\rm P}=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, set $a=1/4$, $e=1/2$, $\nu=1/4$, and define
$$
\zeta=(3+4i)/5,\quad U=\operatorname{diag}(1,\zeta),\quad
\mathcal U(Z)=UZU^*,\quad
\sigma=(I_2+X_{\rm P}/2)/2,\quad
E=eI_2+\nu X_{\rm P}.
$$
Use $R_F(Z)=\operatorname{tr}(FZ)\sigma$ and write $\mathrm{id}$ for the identity map. The six maps are
$$
\begin{array}{c|ccc}
 &0&1&2\\ \hline
+ &a\mathcal U&R_E&0\\
- &(1-a)\mathrm{id}&R_{I_2-E}&\mathcal U
\end{array}
$$
All six are CP. In the unnormalized Choi convention $\operatorname{Ch}(A)=\sum_{j,l}E_{jl}\otimes A(E_{jl})$, $R_F$ has Choi $F^T\otimes\sigma$, which is positive semidefinite for $F=E,I_2-E$ since $I_2/4\preceq E\preceq 3I_2/4$. The other maps are nonnegative multiples of unitary channels or zero. The totals at inputs $0,1,2$ are $a\mathcal U+(1-a)\mathrm{id}$, $R_{I_2}$, and $\mathcal U$, respectively. Each is TP.

For real $u>a$, define the resolvent and state by
$$
L(u)=(u\mathrm{id}-a\mathcal U)^{-1},\qquad
H_u=(u-a)L(u)\sigma .
$$
The geometric series for $H_u$ is a convex combination of $\mathcal U^n(\sigma)$ with weights $(u-a)a^n/u^{n+1}$ for $n\ge0$. This gives trace one and $H_u\succeq I_2/4$. Define
$$
f(u)=\operatorname{tr}(EH_u),\qquad
v(u)=\frac{u-a}{f(u)},\qquad
w(u)=a\left(\frac{1}{f(u)}-1\right),\qquad
\ell(u)=1+v(u)+w(u).
$$
Since $1/4\le f(u)\le3/4$, both $v,w$ are positive. In the displayed input and output orders the physical rows are
$$
p_u=\frac{(1,v(u),w(u))}{\ell(u)},\qquad
q_u=\frac{(u,\ 1-a+w(u)u/a)}{\ell(u)} .
$$
The output entries are positive and their numerators sum to $\ell(u)$, by $u-a+w(u)(u-a)/a=v(u)$. The input row is positive and normalized by definition. Its ratios $v=p_u(1)/p_u(0)$, $w=p_u(2)/p_u(0)$ determine $u=a+av/(a+w)$.

For the explicit grid, $3/4<u<5/4$ gives $2/3\le v\le 4$ and $1/12\le w\le 3/4$ using the bounds on $f$. Thus $\ell\le 23/4$, every input entry is at least $1/69$, and every output entry is at least $3/23$ since both output numerators are at least $3/4$.

The equation $(u\mathrm{id}-a\mathcal U)H_u=(u-a)\sigma$ and $v(u)f(u)=u-a$ give the unnormalized plus product
$$
(a\mathcal U+v(u)R_E)(H_u)=uH_u .
$$
For the minus branch, replace $\mathcal U(H_u)$ by $(u/a)H_u-(u-a)\sigma/a$. The $\sigma$ coefficient in $((1-a)\mathrm{id}+v(u)R_{I_2-E}+w(u)\mathcal U)(H_u)$ is $v(u)(1-f(u))-w(u)(u-a)/a=0$. The remaining term is $(1-a+w(u)u/a)H_u$. Dividing by $\ell(u)$ proves both product equations. The resolvent matrix has Gaussian-rational entries at rational $u>a$ by inversion over $\mathbb Q(i)$, so every claimed rationality follows.

### Polynomial identities at the real and complex specializations

Put
$$
D(u)=(u-a\zeta)(u-a\bar\zeta)=u^2-\tfrac65au+a^2,\qquad
P_0(u)=(u-a)D(u),
$$
$$
P_1(u)=eD(u)+\tfrac{\nu}{4}(u-a)(2u-\tfrac65a).
$$
On $I_2,E_{10},E_{01}$ the unitary channel has eigenvalues $1,\zeta,\bar\zeta$, respectively. The diagonal term of $\sigma$ is $I_2/2$, its off-diagonal entries are $1/4$, and the trace against $E$ of each off-diagonal matrix unit is $\nu$. Therefore
$$
\operatorname{tr}(E L(u)\sigma)=
\frac{e}{u-a}+\frac{\nu/4}{u-a\zeta}+\frac{\nu/4}{u-a\bar\zeta}
=\frac{P_1(u)}{P_0(u)} .
$$
It follows that on $u>a$,
$$
f(u)=P_1(u)/D(u),\qquad
v(u)=P_0(u)/P_1(u),\qquad
w(u)=a(D(u)-P_1(u))/P_1(u).
$$
Here $P_1(u)>0$, since $D(u)>0$ and $f(u)>0$. At $u=a$, $P_1(a)=eD(a)\ne0$, $v(a)=0$ and $w(a)=a$. At $u=a\zeta$, the term $(\nu/4)(u-a)(u-a\bar\zeta)$ gives $P_1(a\zeta)\ne0$, and $v(a\zeta)=0$, $w(a\zeta)=-a$. These last evaluations use the rational formulas for $v,w$.

### Exclusion of all small classical helpers

Consider an arbitrary classical witness with $n\ge1$ labels for any $k$ distinct sampled parameters. Write $B_x=B_{+,x}$. Its plus equations give, after multiplying by $\ell(u)>0$,
$$
(B_0+v(u)B_1+w(u)B_2)R_u=uR_u .
$$
All three scalar coefficients are positive for real $u>a$, so the positive-entry graph is the union of the three plus graphs, with edges from origin to destination. At a sampled node, positivity in $R_u$ propagates along every edge, since the eigenvalue $u$ is positive. Each strongly connected component thus has either all or none of its coordinates positive. The finite directed acyclic graph on the active components has a source. Assign the sample to one such component $C$. Incoming edges from inactive components contribute zero, so the equation restricted to $C$ has a strictly positive eigenvector with eigenvalue $u$. The diagonal block $B_{0,C}+v(u)B_{1,C}+w(u)B_{2,C}$ has spectral radius $u$ at that sample by Perron–Frobenius. This step uses the plus graphs and applies to all supports of the classical law.

For each component $C$ of size $b$ with at least one assigned sample, set
$$
G_C(u)=\det\!\left(
uP_1(u)I_b-P_1(u)B_{0,C}-P_0(u)B_{1,C}
-a(D(u)-P_1(u))B_{2,C}
\right).
$$
The degree is at most $3b$, and assigned samples are roots. Suppose $G_C$ is identically zero. Then $u$ is an eigenvalue of
$$
F_C(u)=B_{0,C}+v(u)B_{1,C}+w(u)B_{2,C}
$$
for every real $u>a$. The fixed graph makes this block irreducible throughout the interval for $b>1$. At an assigned sample $\rho(F_C(u))=u$. The equality set is closed in the interval by continuity, and is open because the positive Perron eigenvalue at each equality is algebraically simple. Its neighborhood contains a unique nearby eigenvalue, which both the continuous spectral radius and the continuous eigenvalue $u$ must follow. A singleton has just one eigenvalue. Connectedness gives $\rho(F_C(u))=u$ for all real $u>a$.

At the real endpoint, continuity gives
$$
\rho(M_C)=a,\qquad M_C=B_{0,C}+a B_{2,C}.
$$
At the complex specialization $u=a\zeta$, the polynomial identity and $P_1(a\zeta)\ne0$ imply that
$$
S_C=B_{0,C}-a B_{2,C}
$$
has eigenvalue $a\zeta$. Its entrywise absolute value satisfies $|S_C|\le M_C$ because $B_{0,C}$ and $B_{2,C}$ are nonnegative.

For any eigenpair $S_C z=\lambda z$ with $z\ne0$, entrywise absolute values give $|S_C|\,|z|\ge|\lambda|\,|z|$. Iterating and using the spectral-radius formula with the induced infinity norm gives $\rho(|S_C|)\ge|\lambda|$. Also $0\le |S_C|^j\le M_C^j$ entrywise for $j\ge1$, so $\rho(|S_C|)\le\rho(M_C)=a$. Split $S_C=S_C^+-S_C^-$ into its entrywise nonnegative positive and negative parts and form
$$
W_C=\begin{pmatrix} S_C^+&S_C^-\\ S_C^-&S_C^+\end{pmatrix}.
$$
It is nonnegative and is similar to $\operatorname{diag}(|S_C|,S_C)$ by the direct sum of the subspaces $\{(z,z)\}$ and $\{(z,-z)\}$. It therefore has spectral radius $a>0$ and eigenvalue $a\zeta$ on that circle. For a finite nonnegative matrix, every eigenvalue on a nonzero spectral circle is the radius times a root of unity. Indeed, put the matrix in block triangular form by strongly connected components and apply the irreducible peripheral-spectrum theorem to a diagonal block containing that eigenvalue. But $\zeta$ is not a root of unity, since otherwise the rational number $\zeta+\zeta^{-1}=6/5$ would be an algebraic integer and hence an integer. This contradiction proves $G_C$ is nonzero.

Each assigned component covers at most $3b$ distinct samples. Summing over the disjoint components yields $k\le3n$ for every classical witness. The deterministic-label upper bound completes the proof.

### Lean formalization

`Release010.fixed_instrument_unbounded` proves `Release010.FixedInstrumentUnbounded` with the six maps quantified before the label budget. `Release010.FixedInstrument.rational_experiment` gives the state floor and the two classical label bounds for every finite selection of distinct rational nodes. The lower-bound proof interpolates the whole plus product on a positive stationary cofactor column in each active closed class. It uses a signed row-sum limit and the phase relation on maximum-modulus coordinates at the endpoint. [Proof outline and replay](LEAN_NOTES.md)

### Relation to the tuned constructions

In Theorem 1 of Dan Burke's addendum, the tuning parameter $\delta$ multiplies the deviations from a strictly positive input center. It also changes the total maps $(1-\delta^2)\mathrm{id}+\delta^2R+\delta s_xK$ and the separate outcome perturbations. The classical quadratic approximation gives a rescaled error bound of $C_m\delta/\kappa$, with $C_m=(26/6)(198m)^3$. At fixed $\delta>0$ this bound eventually exceeds even the distance to the zero quadratic, which is at most one for that signal. This explains the budget dependence of the addendum's Taylor certificate. Theorem 2 of the same addendum already attains the exact minimum $M=\lceil k/3\rceil$, on a different family, again with tuning that depends on $k$. What is new here is that one normalized instrument is fixed for every $k$ while the $\lceil k/3\rceil$ lower bound is kept. The fixed construction above uses the resolvent from Release 010's raw theorem and corrects the complementary output with input $2$. Its classical obstruction uses the plus graph and the two algebraic specializations. [Dan Burke's addendum](../note.md) · [Release 010, raw binary theorem](../../catalyst_size.tex)

## CHECKED-ON-EXAMPLES

The exact checks passed for all six fixed Choi matrices, the three trace-preserving totals, both symbolic product equations, and the spectral specializations. The default grids passed 54 full product checks on 27 rational rows, with a separate rank obstruction to one label on each grid. Run the following command from the worktree root. [Verification scope and expected output](verification/README.md)

```sh
python -I -B release-010/addendum-ternary-qubit/fixed-instrument/verification/verify_fixed_instrument.py
```

## CONJECTURED

No conjectures are used.
