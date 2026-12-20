# Follow-up #1: the two-thirds lower bound (D2)

§1 gives the general reductions that hold for every classical helper. §2 checks an ε^(-1/2) lower bound (D1) whose degree, adjugate and circulation arguments (§2.2–§2.3) are reused by D2. §3 proves D2, which gives the ε^(-2/3) headline. The universal ε-form is derived in [corollary.md](corollary.md). The midpoint construction in §1 gives the upper bound ⌈1/(2ε)⌉, so the exponent is still open between 2/3 and 1.

## PREMISES

| Premise | Scope and source |
|---|---|
| Definitions | Release 010 §2, [paper](../../catalyst_size.tex#L63), [addendum](../../addendum-ternary-qubit/note.md#L24), the Model section below, and Lean [ApproxFeasible](../formal/CatalystSize/Approximate.lean#L24) and [worstCost](../formal/CatalystSize/Approximate.lean#L408). |
| Full supremum | W(ε) is a supremum over all admissible tables, so a lower bound for any one family is a lower bound for W. The midpoint upper bound is rederived in §1 for every binary output table. |
| Class restriction | Release 010 Lemma 4.1 [paper](../../catalyst_size.tex#L314), rederived in §1 for the competitor's actual output, including zeros. |
| New results | The premise tables and proofs in §§1–3. No cost at a fixed family is used as a universal upper. |

## Model

Let \(I\) be finite and nonempty, \(X=\{1,2,3\}\), \(Y=\{+,-\}\). Each \(p_i\) on X and \(q_i\) on Y is a strictly positive normalized probability row. An admissible table has trace-one positive definite \(H_i\in M_2(\mathbb C)\) and common complex-linear completely positive maps \(A_{y,x}:M_2(\mathbb C)\to M_2(\mathbb C)\). Each \(\sum_y A_{y,x}\) preserves trace. For every i,y,
\[
 \sum_x p_i(x)A_{y,x}(H_i)=q_i(y)H_i.
\]
Independently a competitor chooses a finite nonempty alphabet Z, probability columns \(R_i\) on Z with arbitrary supports, common real entrywise nonnegative matrices \(B_{y,x}\) with destination rows and origin columns and each \(\sum_y B_{y,x}\) column stochastic. It may choose probability rows \(\widetilde q_i\) on Y with zeros allowed. For every \(i,y\) the requirements at tolerance \(\varepsilon>0\) are
\[
 \sum_xp_i(x) B_{y,x}R_i=\widetilde q_i(y)R_i,\qquad
 \operatorname{TV}(\widetilde q_i,q_i)=|\widetilde q_i(+)-q_i(+)|\le\varepsilon.
\]
Thus the original helper returns exactly in product with the approximate output. The minimum \(|Z|\) is \(M_\varepsilon(P,Q)\), finite by deterministic identifying labels. At error zero write \(M(P,Q)\). \(W(\varepsilon)\) is the supremum over all admissible finite tables, without uniform floors or a bound on the number of rows. Retaining a label means keeping it unchanged. The minimization permits changes of label.

## 1. PROVED · General reductions

A deterministic retained label per interval of the equal partition of \([0,1]\) into \(\lceil1/(2\varepsilon)\rceil\) pieces can emit that interval's midpoint at every input. Assign each target to a containing interval. This meets both identities and gives the indicated universal ceiling.

For any competitor, summing its two identities makes \(R_i\) stationary for the averaged total transition. The support graph is the union of the three physical graphs since each physical input is positive. A stationary law has no transient mass since every transient vertex has a path to a closed class with positive probability, so a common finite power strictly decreases nonzero transient mass. Each active closed irreducible class has a unique positive stationary law. No branch leaves any closed class by nonnegativity. Restriction to any active class and division by its mass preserve both identities with the same actual outputs. Assign each row to one such class. The sizes of the assigned classes sum to at most the budget.

## 2. PROVED · An ε^(-1/2) lower bound (D1)

| Premise | Scope |
|---|---|
| Candidate formulas | The V1 table below. The products, continuation, circulation and count are verified here. |
| General input | §1. [vertex.py](verification/vertex.py) with [certificates](verification/vertex17.log) checks polynomial identities, interval constants, a two-dimensional interpolation LP, capacity LPs and the fit. |

**D1.** For every integer \(m\ge1\) set \(\epsilon_m=2^{-118}/m^2\). For every \(0<\varepsilon\le\epsilon_m\), the V1 table below has \(M_\varepsilon>m\). For the five-row clusters below \(M_\varepsilon=m\) whenever \(\epsilon_m/8\le\varepsilon\le\epsilon_m\). Hence for every \(0<\varepsilon\le2^{-118}\), \(W(\varepsilon)>2^{-59}\varepsilon^{-1/2}\), using \(m=\lfloor 2^{-59}/\sqrt\varepsilon\rfloor\). D2 in §3 improves this power to 2/3.

### 2.1 Physical data

Put \(L=2^{24},\ \eta=2^{-20},\ h=1/100\),
\[
 a=\tan(1718262\pi/L+1/(96mL)),\quad b=\tan(1308273\pi/L),\quad
 t=(1+ab)/(1+a^2),\quad d=a(1+b^2)/(b(1+a^2)).
\]
The arctangent series with 14 and 15 terms at reciprocals of 3,4,5,239 and Machin's formula for \(\pi\) certify the two integers as nearest to \(L\arctan(1/3)/\pi,L\arctan(1/4)/\pi\). The derivative of tangent is at most two here. Thus \(a,b\) lie within \(\eta\) of \(1/3,1/4\). On \(J=[3/8,3/8+\eta]\) take \(12m+1\) equidistant samples z including endpoints. Define
\[
\begin{gathered}
 C=2(a-b)/(1+a^2),\quad S=((1-a^2)(1-b^2)+4ab)/((1+a^2)(1+ab)),\\
 P_1=hz(z-b)(z-a)/(2ta),\quad P_2=h(z-b)((5-Ca-S)z^2+(aS-C)z+5)/(2b),\\
 P_3=1+z^2,\quad F=\sum P_j,\quad Q_-=hz(z-b)(z+a)/(2a),\quad Q_+=F-Q_- .
\end{gathered}
\]
Divide both rows by F. On \(.33<a<.34,\ .24<b<.26,\ .375\le z<.376\), rational bounds give \(.96<t<.98,\ 1<d<2,\ 0<C<.2,\ .8<S<1\), the last upper via \(|C+iS|=(1+b^2)/(1+ab)\). Thus \(5-Ca-S>3,\ aS-C>0\), all physical entries are positive and \(1<F<5/4,\ 0<Q_-<.01,\ |Q_-'|<1/20,\ |F'|<2\). In particular \(|(Q_-/F)'|<1\).

Write \(H(w)=\frac12\left(\begin{smallmatrix}1+\Re w&\Im w\\\Im w&1-\Re w\end{smallmatrix}\right)\), \(w=(1+ib)/(1+iz)\) with \(|w|<63/64\). Put \(v_- =1,v_+=-1,\ u_1=(1+ia)/(1-ia),\ u_2=-(1+ib)/(1-ib)\). At inputs 1,2 the minus probabilities are \(t,0\). For either sign multiply the corresponding real rotation conjugation by its probability, with rotation angle half the argument of \(v_y/u_j\) so that w is multiplied by \(v_y/u_j\). At 3 take
\[
 A_{-,3}(X)=2hX_{22}H(t-iC/2),\qquad
 A_{+,3}(X)=D X D+h X_{22}\begin{pmatrix}2+t&-C/2\\-C/2&6-t-25h\end{pmatrix},
 \quad D=\operatorname{diag}(1,1-5h).
\]
The two preparations are positive definite since \(t^2+C^2/4=(1+b^2)/(1+a^2)<1\) and the matrix is strictly diagonally dominant with positive diagonal. These maps are CP with TP totals by summing effects. The script clears denominators on the minus trace and both \(X_{11}-X_{22}+2iX_{12}\) identities. These coordinates and TP recover the two full real symmetric matrix equations, proving admissibility.

### 2.2 Continuation and interpolation LP

In an assigned class of size n, let \(M_y=\sum_jP_j B_{y,j}\), \(T=FI-\sum_y M_y\), and R be any column of \(\operatorname{adj}T\) (1 for a singleton). For \(z>a\) the input is positive. Irreducibility and the constant left kernel make R a nonzero scalar multiple of the positive stationary column. If \(TM_-R\) is nonzero as a polynomial vector, the class receives at most \(3(n+1)\) distinct nodes by degree, and \(n\ge2\). Otherwise call the class continuing. Then \(M_yR=\widetilde Q_y R\) identically for rational functions \(\widetilde Q_y\) summing to F. Each is a polynomial by its monic characteristic equation, since the reduced denominator divides a power of the numerator. Growth at infinity bounds degree by three. At any complex parameter, the first nonzero Taylor vector of R gives both eigenvalues simultaneously, even at zeros of R.

Write \(E=\widetilde Q_--Q_-\), \(R_0=i(i-b)(i+a)\), \(M=|R_0|,\ v=R_0/M,\ \sigma=hM/(2ta),\ s=\sigma(1+d)>1/128\). At i the input and output polynomials are \(\sigma v(u_1,d u_2,0)\) and \(\sigma v(t,-(1-t+d))\) in minus-first order. Three real inequalities are
\[
 E(b)\ge0,\qquad -2\Re(\bar R_0 E(i))\ge0,\qquad
 M^2 [z^3]E-\Re(\bar R_0 E(i))\ge0.                     \tag{2.1}
\]
At b only input 3 survives and \(|F(b)-E(b)|\le F(b)\) by the plus matrix norm. At i the common eigenvector and column sums give \(\sum_y|\widetilde Q_y(i)|\le s\). Projecting onto \(v,-v\) gives the second inequality. On \(z>a\) the positive eigenvector gives \(\rho(M_-)=\widetilde Q_-\) by diagonal scaling, so \(\rho([z^3]M_-)=[z^3]\widetilde Q_-\) by continuity. Since \([z^3]P_2/[z^3]P_1=ta(5-Ca-S)/b>3>d\), entrywise \(|M_-(i)|\le M[z^3]M_-\). Domination of powers implies \(|\widetilde Q_-(i)|\le M[z^3]\widetilde Q_-\). The target attains equality, giving the third inequality.

For assignments \(u<w_0\) put \(\Delta=w_0-u,\ \mathcal E=\Delta E/\varepsilon\). Its line interpolant J at these two points has slope at most 4 in modulus and \(|J(u)|\le2\eta\). In particular \(|J(b)|<1,\ |J(i)|<6\). Write
\[
 \mathcal E-J=(z-u)(z-w_0)(B+A z).
\]
Divide the first test of (2.1) by \((u-b)(w_0-b)>1/128\). On the factored part the three tests are then \(\Re(w_j(B+iA))\) with
\[
 w_1=1-ib,\quad w_2=-2\bar R_0(i-u)(i-w_0),\quad w_3=w_2/2-i M^2.
\]
Thus \(-\Re(w_j(B+iA))\le r_j,\ r=(128,24,12)\). Replacing \(a,b,u,w_0\) by \(1/3,1/4,3/8,3/8\) changes each complex coefficient by at most \(32\eta\), by product differences using \(|R_0|,|(i-u)(i-w_0)|\le2\), changes at most \(3\eta,4\eta\), respectively. For each of the four sign objectives on \((B,A)\), [the log](verification/vertex17.log) gives a feasible primal attaining the nonnegative dual value F' at these central coefficients, with dual sum G'. Using the dual for the actual signs gives
\[
 |B|+|A|\le F'+32\eta G'(|B|+|A|),\quad
 |B|+|A|\le3011510272/8146031,\quad |E(i)|\le 1024\varepsilon/\Delta .    \tag{2.2}
\]
No assumption on the actual optimizer's signs enters the four dual checks.

### 2.3 Circulation and prices

Normalize the pole column to \((\nu_j e^{i\psi_j})_j\) with \(\sum\nu_j=1,\ \nu_j\ge0\), arbitrary angles at zeros. Use the edge law \(\pi_x\nu_j B_{y,x}(k,j)\), \(\pi=(1,d)/(1+d)\) on inputs 1 and 2, and \(\theta=\arg u_x-\arg v_y+\psi_j-\psi_k\). Summing the law times \(e^{i\theta}\) at destination \((y,k)\) gives \(\nu_k\widetilde Q_y(i)/(s v v_y)\). Thus for \(e=2|E(i)|/s\)
\[
 \mathbb E(1-\cos\theta),\quad|\mathbb E\sin\theta|\ \le e.
\]
The arrival marginal dominates \((1-e)\nu\), so is within TV e of the source. The same trigonometric bounds with \(L\theta,L^2 e\) hold by \(|z^L-1|\le L|z-1|\) and \(|z^L-1-L(z-1)|\le L(L-1)|z-1|^2/2\) on the unit circle, both by telescoping. With \(\zeta=1/(48m),\ \phi=L(\psi_j-\psi_k)\), \(L\theta=\phi+\zeta{\bf1}_{x=1}\) modulo a turn. Sine subtraction and the squared chord triangle inequality give
\[
 |\mathbb E\sin\phi+\pi_1\sin\zeta|\le 2L^2e+\zeta^2/2,\quad
 \mathbb E(1-\cos\phi)\le 2L^2e+\zeta^2 .
\]
Indeed in the sine subtraction the corrections beyond \(\sin(L\theta)\) and \(-\sin\zeta\,{\bf1}_{x=1}\) are bounded by \(1-\cos\zeta\) and \(1-\cos(L\theta)\).

Add edges from surplus arrivals to deficits of total mass at most e. The resulting circulation is a sum of simple cycles, by repeatedly subtracting the minimum edge weight on a cycle. On a cycle of length \(k\le n\), the sum of \(e^{i\phi}\) is a nonnegative linear combination of kth roots of unity with weights summing to k, by diagonalizing cyclic shift on the vector with entries \(e^{iL\psi_j}\). Each root satisfies \(|\sin|\le k(1-\cos)\), including loops. Thus absolute sine sum costs at most n times the total cosine deficit. Including the added mass gives
\[
 \pi_1\sin\zeta\le n(7L^2 e+2\zeta^2),\qquad
 |E(i)|\ge 1/(5376\cdot128\,m n L^2),
\]
since \(\pi_1>1/3,\ \sin\zeta\ge\zeta/2,\ 2n\zeta\le1/24\) for \(n\le m\).

By (2.2) any two assignments then have \(\Delta<n\eta/(48m)\) for \(\varepsilon\le\epsilon_m\). On the V1 grid this allows at most n nodes per continuing class. Other classes have \(3(n+1)\le9n/2\) nodes. For an LP minimizing \(\sum n x_n\) against demand \(12m+1\) and these capacities, the price \(2/9\) per node gives lower bound \(2(12m+1)/9>m\). Only classes of size at most m need testing for this contradiction.

Instead put five nodes at offsets \(j\epsilon_m/32,\ -2\le j\le2\), from each midpoint of m equal subdivisions of J. The gap between different clusters exceeds \(\eta/(2m)\), so continuing capacity is at most \(5(1+\lfloor n/24\rfloor)\). The LP with separate nonnegative variables for the two types of class and demand \(5m\) has feasible price \(1/5\) per node for either type. The primal with m retained singletons emitting the corresponding center's output on every input is feasible by the derivative bound. All rows have error at most \(\epsilon_m/16\), proving D1.

**CHECKED-ON-EXAMPLES.** Exact LP certificates and the slope of \(\log_2 M_\varepsilon\) against \(\log_2(1/\varepsilon)\), with intercept, are in [vertex17.log](verification/vertex17.log).

| \(\varepsilon\) | V1 grid lower price | Five-row cluster minimum |
|---:|---:|---:|
| \(2^{-120}\) | 50/9 | 2 |
| \(2^{-122}\) | 98/9 | 4 |
| \(2^{-124}\) | 194/9 | 8 |
| \(2^{-126}\) | 386/9 | 16 |
| \(2^{-128}\) | 770/9 | 32 |
| \(2^{-130}\) | 1538/9 | 64 |
| \(2^{-132}\) | 3074/9 | 128 |
| \(2^{-134}\) | 6146/9 | 256 |
| \(2^{-136}\) | 12290/9 | 512 |
| Fitted slope | | \(1/2\) |

## 3. PROVED · A two-angle obstruction with growing word length

| Premise | Scope |
|---|---|
| Self-contained | §§3.1–3.5 supply the proofs, including the tilt estimate. |
| General inputs | §1, the degree and adjugate argument of §2.2 with degree four, and the finite circulation inequality of §2.3. |
| Arithmetic | [words.py](verification/words.py) and [words.log](verification/words.log) verify the signed products and residues, the projection LP, the capacity price and fits. |

**D2.** Fix \(D=2^{32}, c=2^{-320}\). For every pair of positive integers \(m,r\) and real \(u\) satisfying \(1/m\le u,\ ru\le2^{-64}\), put
\[
 v=\tan(r\arctan u)+1/(Dm),\quad
 \Lambda=\min\{1,1/(m r^2 u^2)\},\quad
 \delta=c u\Lambda/m,\quad \eta=c u^4/m^2 .
\]
For every \(\delta/8\le\varepsilon\le\delta\), the \(6m\) rows below are admissible and \(M_\varepsilon=m\). Take the m equal subdivision midpoints of \([u/4,u/2]\), and at each take the six t values with offsets \((2j-5)\delta/40,\ 0\le j\le5\). For rational u the rows are rational by the tangent addition formula. We use \(ru\le v\le 2ru\), since tangent is convex on this interval and \(\tan x\le x/(1-x^2/2)\).

**CHECKED-ON-EXAMPLES.** The table uses \(m=2^j,\ u=m^{-\rho},\ r=r_0m^\chi\). Each x entry denotes the exact tolerance \(2^{-x}=\delta\) and the last column the minimal number of labels. The last line fits j against x with intercept. All computations on logarithms here use their integral values.

| \(r_0=2,\chi=0,\rho=1/2\) | \(r_0=1,\chi=1/8,\rho=5/8\) | \(r_0=1,\chi=1/4,\rho=3/4\) | \(M_\varepsilon\) |
|---:|---:|---:|---:|
| 610 | 632 | 656 | \(2^{192}\) |
| 634 | 658 | 684 | \(2^{208}\) |
| 658 | 684 | 712 | \(2^{224}\) |
| 682 | 710 | 740 | \(2^{240}\) |
| 706 | 736 | 768 | \(2^{256}\) |
| 730 | 762 | 796 | \(2^{272}\) |
| 754 | 788 | 824 | \(2^{288}\) |
| **2/3** | 8/13 | 4/7 | slopes |

For constant \(r_0\) the asymptotic coefficient of j in x is \(\max(1+\rho,2-\rho+2\chi)\). Its minimum subject to \(0\le\chi\le\rho\le1\) is \(3/2\), attained at \((0,1/2)\) in \((\chi,\rho)\) order. The best fitted power sits at **\(2/3\)**. This optimization is over the schedule in D2.

### 3.1 Disk witness

Let \(j=1,2\) index marks (2 means plus), \(e_j=(-1)^{j-1}\), \(s_1=u,\ s_2=v,\ h_j=e_js_j\), \(a=1/2\). Represent a complex number x in the unit disk by the density with both diagonal entries \(1/2\) and upper entry \(x/2\). The hypothesis has \(x=a/(1+it)\). Define
\[
 Y_1=-\eta/(4u),\quad Y_2=\eta/(16v),\quad
 \omega_j=(1-i h_j)/(1+i h_j),\quad \gamma_j=1-(1-\eta)\omega_j,\quad
 x_j^0=a Y_j/(Y_j+i),\quad \beta_j=e_j i/8,
\]
\[
 g_j=1/2+2\Re(\beta_j x),\qquad
 A_j=j-1+\frac{t}{4h_j(1-Y_jt)}-2\Re\frac{\beta_j(x-a)}{\gamma_j}.
\]
Normalize raw input \((A_1,A_2,1)\) and raw output \((A_1+g_1,A_2+g_2)\) by \(S=1+A_1+A_2\).

Input j emits mark j deterministically and acts by \(x\mapsto (1-\eta)\omega_j x+\gamma_j x_j^0\), via unitary conjugation by \(\operatorname{diag}(\omega_j,1)\) or, with probability \(\eta\), preparation of the density of \(\gamma_j x_j^0/\eta\). The reset parameter has modulus below one by \(|\gamma_j|\le3s_j,\ |x_j^0|\le\eta/(8s_j)\). On input 3 take trace \(g_j\), equal diagonal entries \(g_j/2\), and upper entry \(U_j/2\). Suppressing j in the right side, set
\[
 V=a(x+\bar x)/2,\quad K=\gamma/(4h(Y+i)),\qquad
 U_j=x/2-\beta V+(j-1)\gamma(x-x^0)+K(a-x)
       +\beta(ax+xx^0-ax^0)+\frac{\gamma}{\bar\gamma}\beta(V-ax-\bar x x^0+ax^0).
\]
Extend by trace and complex linearity. On the circle \(U_j=g_jx+\gamma_j A_j(x-x_j^0)\) by clearing denominators, so both products hold. For CP, \(|\gamma_j-2ih_j|\le3s_j^2\) follows from \(\gamma_j=(2ih_j+\eta(1-ih_j))/(1+ih_j)\). Thus \(|\gamma/\bar\gamma+1|\le6s_j,\ |K-1/2|\le2s_j\). At \(\gamma=0,\ x^0=0,\ K=1/2,\ \gamma/\bar\gamma=-1\) in the displayed expression the result is \(ag_j\). Consequently the three complex coefficients \(b_0,b_1,b_2\) of \(U_j-ag_j\) on \(1,\Re x,\Im x\) have modulus \(\le512 v\), by the triangle inequality termwise using \(|x^0|\le v\). Take effect \(g_j-\lambda\) with preparation a, and four effects \(\lambda(1\pm X_k)/4\) with preparations \(a+(b_0\pm 2 b_k)/\lambda\), \(X_1=\Re x,\ X_2=\Im x,\ \lambda=1/16\). All effects are nonnegative on the Bloch ball and preparations are interior by \(1536v<1/32\). This implements the declared map on all matrices and the two traces sum to the input trace.

For \(0\le t\le u/2\) we have
\[
 1/8< h_j A'_j<1,\qquad 1/16<e_j g'_j<1,\qquad |2\beta_j x'|\le1 .
\]
Indeed \(e_j g_j'= (1-t^2)/(8(1+t^2)^2)\), and \(h_j/\gamma_j\) differs from \(1/(2i)\) by at most \(3s_j/2\). In \(h_j A_j'\) the first term is \(1/(4(1-Y_jt)^2)\), within \(3v\) of \(1/4\), and the remaining term is \( -2\Re(\beta_j x' h_j/\gamma_j)\), zero at \(x'=-ia,\ h_j/\gamma_j=1/(2i)\). Use \(|x'+ia|\le2v\). Integrating from zero yields \(0<A_j<1,\ S<3\) on the selected interval. The states are faithful and all physical entries strictly positive.

### 3.2 Continued tests

Clear both rows by multiplying the raw expressions by \(B=(1+t^2)(1-Y_1 t)(1-Y_2 t)\). The argument of §2.2 with degree four bounds a noncontinuing n-class by \(4(n+1)\) assignments and \(n\ge2\). A continuing class gives simultaneous polynomial eigenvalues of degree at most four, summing to BS. At \(1/Y_j\) only input j survives after clearing. The first nonzero adjugate Taylor coefficient argument shows that dividing the eigenvalues there by this surviving input gives two numbers summing to one with sum of moduli at most one. They form a probability pair. Write \(d_j\in[0,1]\) for the opposite-mark probability there. Removing the two real poles from the raw mark-2 error E leaves a function bounded at infinity with only simple poles at \(\pm i\). Thus
\[
 E=d_1 A_1-d_2 A_2+e_0+2\Re(h\beta_2 x),\qquad h=H+iJ.              \tag{3.1}
\]
Complex conjugation on rational functions conjugates coefficients. At assigned nodes \(|E|\le3\delta\), hence \(|e_0|\le4+|h|\). With \(U=1+|H|+|J|\) the residual mark-2 emission \(g_2+e_0+2\Re(h\beta_2 x)\) and its complement have absolute value at most \(16U\) on the real line.

At i the raw residues are \(\operatorname{res} A_j=-\beta_j\operatorname{res}(x)/\gamma_j\). Divide by their sum. Define
\[
 P_1=\gamma_2/(\gamma_2-\gamma_1),\quad P_2=1-P_1,\quad
 R_j=|P_j|,\quad \nu_j=\omega_j P_j/R_j,\quad d=\gamma_1P_1=-\gamma_2P_2 .
\]
The simultaneous eigenvalues of \(\sum_{k=1,2}P_k B_{j,k}\) are then
\[
 \lambda_1=(1-\eta)R_1\nu_1-Z,\quad \lambda_2=(1-\eta)R_2\nu_2+Z,\quad
 Z=d_1 P_1-d_2P_2+h d .                                             \tag{3.2}
\]
Since \(\gamma_j/(2ih_j)\) is within \(3v/2\) of 1, \(P_j\) differs from \(u v/((u+v)s_j)\) by at most \(4v\) in relative modulus of the difference. Hence
\[
 .49\le R_j s_j/u\le1.01,\quad |\arg P_j|\le 8v,\quad |d|\le4u,
\quad \frac12\le\frac{a_j}{u s_j},\frac{b_j}{u}\le3,\qquad
 a_j=-e_j\Re(\bar\nu_j d),\quad b_j=\Im(\bar\nu_j d).
\]
The last two estimates follow from \(\bar\nu_j d=e_j R_j(\bar\omega_j-1+\eta)\).

For \(t=-4u w/\eta,\ 3/2\le w\le16\) let \(q=u/v\). Then \(\eta A_1\) differs from \(w/(w-1)\) by \(\le2\eta/u\), and \(\eta A_2/q\) differs from \(w/(1+q w/4)\) by \(\le2\eta/u\). This uses \(|x-a|\le1\). Here \(A_1>1/\eta,\ A_2>0\), and \(A_2/A_1\) brackets \(e^\tau R_2/R_1\) for each \(\tau=0,\pm t_0,\ t_0=\log(4/3)\). Indeed the ratio divided by q is below .51 at the left endpoint and above 2.9 at the right, whereas \(R_2/(q R_1)\in[.99/1.01,1.01/.99]\). At each chosen ratio the adjugate gives a positive common eigenvector since the normalized input is positive, even though the clearing factor can be negative. Deleting the nonnegative third input gives a positive column \(w_\tau\) such that
\[
 C_j(\tau) w_\tau\le L_j(\tau) w_\tau,\qquad
 C_j(\tau)=R_1 B_{j,1}+e^\tau R_2 B_{j,2},
\]
\[
 L_1(\tau)=(1-d_1)R_1+d_2 e^\tau R_2+128\eta U,\quad
 L_2(\tau)=d_1 R_1+(1-d_2)e^\tau R_2+128\eta U .
\]
Thus each word has radius bounded by the product of corresponding L's by scaling. Complex domination gives \(|\lambda_j|\le L_j(0)\).

### 3.3 A four-variable LP uniform in r

Suppose two assignments of a continuing class of size \(n\le m\) have distance at least \(nu/(1024m)\). Define \(T=c\Lambda/n,\ z=d_1/u+d_2/v,\ Y=|J|/v,\ H_\pm=\max(0,\pm H)\). Project (3.2) onto \(\nu_j\) and use the zero-tilt bounds. The leakage from each wrong mark is at most \(d_k R_k\) times half the squared chord between \(P_k/R_k\) and \(\nu_j\), of size at most \(2^{12}uv^2 z\) in total because their angle is at most \(18v\). The remaining terms give
\[
 a_j H+ e_j b_j J \le 2^{12}uv^2 z+512\eta U .
\]
Since \(\eta/(uv)\le T\le c\), after dividing by uv the right side is at most \(R=2^{12}v z+512 T+512 c(H_++H_-+vY)\). If \(H\ge0\), the index with \(e_j J\ge0\) gives \(Y\le2R\). Index 2 then gives \(H/2\le R+3Y\). For \(H<0\) the same selected index gives \(Y\le2R+6H_-\). Combining with the average derivative of (3.1) between the assignments gives
\[
 H_+\le14R,\qquad Y\le 2R+6H_-,\qquad
 z/8+H_-/16-H_+-vY\le8192T .                                      \tag{3.3}
\]
The derivative bound uses \(|E|\le3\delta\) at each endpoint. Divide the variables by T and increase v on the right to \(2^{-62}\), including the \(vY\) moved to the right in the last inequality. The rational LP maximizing the sum of the four nonnegative variables in this relaxation has ceiling 1728513 by [matched primal and dual](verification/words.log). Hence
\[
 z+Y+H_++H_-\le 2^{24}T,\quad U\le2,\quad |Z|\le2^{27}u T .
\]
In particular \(R_j/2\le L_j(0)\le2 R_j\), by the expression for \(L_j\) and \(d_j\le 2^{24}s_j T\). The zero-tilt radial deficit before division is bounded by
\(2^{12}uv^2 z+512\eta U+3u s_j|H|+3u|J|\le2^{28}uvT\).
The angle perturbation is at most \(4 |Z|/R_j\) by (3.2). Thus, modulo a full turn,
\[
 \frac{|\lambda_j|}{L_j(0)}\ge1-2^{31}s_jvT,\qquad
 |\arg\lambda_j-\arg\nu_j|\le2^{32}s_j T .                        \tag{3.4}
\]
At \(\tau=\pm t_0\),
\[
 e^{-(j-1)\tau}L_j(\tau)/L_j(0)\le 1+2^{30}s_jT ,
\]
by direct subtraction. The numerator excess before division is at most \(2(d_{3-j}R_{3-j}+128\eta U)\).

### 3.4 Tilt estimate used for long words

Here is a proof for finite sums \(N(t)=\sum_i e^{a_i t}N_i\) with \(a_i\) real and \(N_i\) nonnegative \(n\times n\) matrices. Suppose \(\rho(N(0))\le1,\ \rho(N(\pm t_0))\le1+\sigma,\ t_0>0,\ \sigma\ge0\). For every \(|\phi|\le t_0\) and every eigenvalue \(\lambda\) of \(N(i\phi)\) with \(\Re\lambda\ge1/2\),
\[
 |\Im\lambda|\le1000 n(1-\Re\lambda+|\phi|\sigma/t_0).              \tag{3.5}
\]
Rescale to \(t_0=1\). In the row graph on the nonzero coordinates of its eigenvector keep a terminal strong component. The eigen-equation survives on it, and the radii at real arguments can only decrease. Write the vector as \(b_j e^{i\theta_j}, b_j>0\). Normalize the weights \((N_i)_{jl} b_l/b_j\) at each row by their sum \(d_j\ge|\lambda|\), and take stationary expectation on this finite irreducible row chain, retaining the letter i. For a positive Perron vector at real t let \(f_j(t)\) be the logarithm of its jth coordinate divided by \(b_j\) inside the logarithm. Then
\[
 \mathbb E[\exp(t a_i+f_l(t)-f_j(t))\mid j]=\rho(N(t))/d_j
\]
using the restricted matrices. At zero Jensen gives \(\log|\lambda|\le\mathbb E\log d_j\le0,\ 1\le B=\mathbb E d_j^{-1}\le1/|\lambda|\). At both signs Jensen gives \(|\mathbb E a_i|\le\sigma+2(1-|\lambda|)\). With \(V=a_i+f_l(1)-f_j(1)\), this yields \(\mathbb E(e^V-1-V)\le4(\sigma+1-|\lambda|)\).

Put \(m(t)=\min(t^2,|t|)\). The bounds \(e^t-1-t\ge m(t)/4,\ 1-\cos t,|\sin t-t|\le2m(t)\) follow by Taylor on \([-1,1]\) (for negative t, use the cubic lower bound for the exponential), then convexity or the absolute elementary bounds. Since \(m(\phi t)\le|\phi|m(t)\), for \(A=1-\Re\lambda+|\phi|\sigma,\ Y=\phi V\), \(\mathbb E(1-\cos Y)\le32A,\ |\mathbb E\sin Y|\le34A\). Put \(X=\theta_l-\theta_j+\phi a_i\). The eigen-equation gives \(\mathbb E e^{iX}=B\lambda\), so \(\mathbb E(1-\cos X)\le A\). Consequently \(\mathbb E(1-\cos(X-Y))\le66 A\) by squared chord subadditivity. The two sine expectations of X and \(X-Y\) differ by at most \(32A+34A+A\) by sine subtraction. Since \(X-Y\) is the difference of vertex phases, the cycle argument of §2.3 on the stationary edge law gives (3.5).

### 3.5 Count the full word length

Apply (3.5) to mark 1 alone and to the word consisting of r first marks followed by one second mark. With k second marks in the word, take
\[
 N(\tau)=e^{-k\tau}\prod_j C_j(\tau)/L_j(0)
\]
where each factor is divided by its own \(L_j(0)\). At zero the radius is at most one. At the other two tilts the excess is at most \(2^{32}S_w T\) with \(S_w\) the sum of the \(s_j\) along this word. Indeed the product is at most \(\exp(2^{30}S_w T)\), and \(S_w\le 2v\), including when r diverges. Put \(\phi=\arg P_2-\arg P_1,\ |\phi|\le16v,\ t_0>1/4\). Then \(C_j(i\phi)\) equals the pencil of (3.2) times \(e^{-i\arg P_1}\). Its common eigenvector gives a product eigenvalue of modulus at least \(1-2^{31}vS_wT\), with argument \(\Theta\) within \(2^{32}S_w T\) of respectively
\[
 -2\arctan u,\qquad 2\arctan v-2r\arctan u .
\]
Indeed the scalar \(e^{-ik\phi}\) removes the second-input phase. Choose the nearby real representative, which has modulus below \(1/2\), so the real part of the eigenvalue exceeds \(1/2\). Using \(1-\cos\Theta\le\Theta^2/2\), (3.5) gives
\[
 |\Theta|\le2^{14}n\Theta^2+2^{84}c\Lambda v^2 .                   \tag{3.6}
\]
For the first word retain \(S_w=u\), so the last term in (3.6) can be replaced by \(2^{84}c\Lambda u v\). Since \(u\le|\Theta|\le3u\) for that word, \(n\ge2^{-18}/u\). The angular error for the long word is now at most \(2^{51} c\Lambda vu\le 2^{53} c/m\). The unperturbed difference is between \(3/(2Dm)\) and \(2/(Dm)\) by the definition of v. Thus \(1/(Dm)\le|\Theta|\le3/(Dm)\). Equation (3.6) contradicts \(9\cdot2^{14}/D+4D2^{84}c<1\) since \(n\le m\) and \(\Lambda v^2\le4/m\). This excludes the assumed distant pair.

Different clusters have gap greater than \(u/(8m)\). In the capacity LP of §2.3 use demand \(6m\), continuing capacities \(6(1+\lfloor n/128\rfloor)\), and other capacities \(4(n+1)\) for \(n\ge2\). Price \(1/6\) is feasible. Indeed within each floor interval the smallest n gives the strongest constraint, and \(1+k\le128k\) for positive integers k. The other constraint is strongest at \(n=2\). A primal solution with m retained singletons emits the original active marks at 1,2 and the center's \(g_j\) at 3. Its error is at most \(\delta/8\) by §3.1 and it returns exactly. Hence the LP yields the exact minimum of D2.

