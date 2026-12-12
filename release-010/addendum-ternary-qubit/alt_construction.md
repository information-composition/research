# Alternative construction for Theorem 1

A third, independently found construction of the same theorem (different outcome pencil). Verifier: `verification/verify_ternary_alt_construction.py`.

Three strictly positive normalized inputs and two outputs suffice for unbounded unrestricted classical helper size with a faithful qubit.
For every budget \(m\ge1\), an explicit construction with \(8m+1\) rational hypotheses forces \(M(P,Q)>m\).
All six physical branch maps are completely positive and obey the whole returned-state equations exactly.
The output signal lies outside the quadratic span of both physical input features.
Together with Release 010's binary bound, this gives the sharp input threshold of three for qubits.

## Exact model

Let \(I,X,Y\) be nonempty finite sets of hypotheses, physical inputs, and physical outputs. Each row of \(P=(p_i(x))\) and \(Q=(q_i(y))\) is a probability vector, and all physical entries are strictly positive. A quantum helper consists of density operators \(H_i\) on a common \(d\)-dimensional Hilbert space, with common completely positive maps \(A_{y,x}\) on its matrices. For each \(x\), \(T_x=\sum_y A_{y,x}\) is trace preserving. Exact product return means
\[
\sum_x p_i(x)A_{y,x}(H_i)=q_i(y)H_i\qquad(i\in I,\ y\in Y).
\]
A classical helper uses a finite label alphabet \(Z\), probability columns \(R_i\) on \(Z\), and nonnegative outcome matrices in place of the CP maps. The totals are column stochastic and the same product equations hold for \(R_i\). The unrestricted minimum \(M(P,Q)\) is the smallest such \(|Z|\), allowing all real instruments and all distributions, including deterministic labels. An empty minimum is \(+\infty\). A faithful quantum helper has every \(H_i\) positive definite. A faithful classical helper has every \(R_i(z)>0\), and its minimum is \(M_f(P,Q)\). The support-intersection nerve of the quantum helper is the family of nonempty \(J\subseteq I\) with \(\bigcap_{i\in J}\operatorname{ran}(H_i)\ne\{0\}\). For a classical helper the intersection is over positive-label sets. A full classical nerve is equivalent to one positive label common to all rows, and \(M_\cap(P,Q)\) is its minimum. [Release 010, Model and statements](../catalyst_size.tex#L64)

## PROVED

For each integer \(m\ge1\) there are strictly positive rational normalized tables with \(|X|=3\), \(|Y|=2\), \(k=8m+1\), admitting a faithful qubit witness and satisfying \(m<M(P,Q)\le k\). With generic rational nodes, \(k=6m+1\) also works.

### Stationary qubit pencil

Let \(S_0=I_2,S_1=X_{\mathrm P},S_2=Y_{\mathrm P},S_3=Z_{\mathrm P}\) be the Pauli basis. Real coordinates \(v=(v_0,v_1,v_2,v_3)\) represent \(\frac12\sum_a v_a S_a\). Coordinate matrices below extend complex linearly. Put
\[
\beta=\frac{20}{101},\qquad s=\frac{99}{101},\qquad
F(t)=1+\frac65t+t^2,\qquad 1\le t\le 2 .
\]
Thus \(\beta^2+s^2=1\). Define the invertible linear map \(L(v)=(v_0-\beta v_1,v_1-\beta v_0,sv_2,sv_3)\) and vectors
\[
n'(t)=\big(F(t),\ \beta t(t+3/5),\ (4\beta/5)t,\ 0\big)^T,\qquad n(t)=L n'(t).
\]
Let \(H_t\) have coordinates \(n(t)/n_0(t)\). Explicitly its Bloch vector is
\[
D(t)=1+\frac{3(2-\beta^2)}5t+s^2t^2,\qquad
r(t)=\frac{1}{D(t)}\left(-\beta(1+3t/5),\ \frac{4\beta s}{5}t,\ 0\right)^T.
\]
Here \(D=n_0>0\). The squared trace minus squared spatial length of \(n'(t)\) is \(F(t)(F(t)-\beta^2t^2)>0\), since \((t+3/5)^2+(4/5)^2=F(t)\). The map \(L\) multiplies that difference by \(s^2>0\). Thus \(H_t\) is a faithful density.

Let \(R(v_1,v_2)=(-v_2,v_1)\) and \(S(v_1,v_2)=(v_2,v_1)\), extending both by zero along \(v_3\). Let
\[
a=\frac{4}{5s},\qquad
g=\frac{3(1+s^{-2})}{10},\qquad
d_0=\frac{3(s^{-2}-1)}{10},\qquad
A=aI_3+gR+d_0 S,\qquad
w=a(-\beta,-3\beta/(4s),0)^T .
\]
The off-diagonal entries of \(A\) on the first two spatial coordinates are \(-3/5\) and \(3/(5s^2)\), respectively. Directly multiplying \(A+tR\) by the numerator of \(r(t)\) gives \(D(t)w\), so \((A+tR)r(t)=w\).

Define trace-annihilating maps by
\[
\mathcal K(v_0,v)=(0,-Rv),\qquad
\mathcal G(v_0,v)=(0,v_0 w-Av),\qquad
\mathcal E(v_0,v)=(0,-d_0 S v).
\]
In operator notation \(\mathcal K(C)=i[Z_{\mathrm P},C]/2\). For the reset density \(\sigma\) with Bloch vector \(w/a\),
\[
\mathcal G(C)=a(\sigma\operatorname{tr}C-C)+g\mathcal K(C)+\mathcal E(C),
\qquad
(\mathcal G+t\mathcal K)(H_t)=0 .
\]
Since \(\|w/a\|_2\le\beta(1+3/(4s))<1/2\), we have \(\sigma\succeq I_2/4\).

### Exact outcome pencil

Set
\[
c(t)=\frac{1}{tF(t)},\qquad h(t)=\frac{7/20-3t/4}{F(t)},\qquad
N(t)=\frac7{20}t-\frac34t^2.
\]
Let \(J'\) act by \(R\) on the spatial coordinates and vanish on the trace coordinate. Let \(B'\) have its last row and column zero and upper-left block
\[
\begin{pmatrix}
7/20&-707/400&-303/50\\
16/101&-4/5&-123/80\\
-12/101&3/5&9/20
\end{pmatrix}.
\]
Direct multiplication gives the polynomial identity
\[
B'n'(t)=
\begin{pmatrix}7/20-3t/4\\ (16-15t)/101\\ -12/101\\0\end{pmatrix}
=\frac{N(t)n'(t)-J'n'(t)}{tF(t)} .
\]
Thus \(B=LB'L^{-1}\) and \(J=LJ'L^{-1}\) satisfy \((B+c(t)J)(H_t)=h(t)H_t\) as an entire matrix identity. For the CP estimates their physical coordinate matrices are
\[
B=\begin{pmatrix}
0&-65007/40400&-6459/1100&0\\
0&-9/20&-303/880&0\\
0&297/505&9/20&0\\
0&0&0&0
\end{pmatrix},\qquad
J=\begin{pmatrix}
0&0&\beta/s&0\\
0&0&-1/s&0\\
\beta/s&1/s&0&0\\
0&0&0&0
\end{pmatrix}.
\]
The second matrix is the map \(C\mapsto V_J C+C V_J^*\) with \(V_J=(\beta Y_{\mathrm P}-i Z_{\mathrm P})/(2s)\). Likewise \(\mathcal K\) has this form with \(V_K=iZ_{\mathrm P}/2\).

### Three physical inputs and positivity

Take \(\mu=1/64\), \(\kappa=1/4096\), \(0<\delta\le1/390\), and use \(X=\{+,-,0\}\), \(Y=\{+,-\}\). The input row in order \(+,-,0\) and the outputs are
\[
\begin{split}
p_t&=(1/3,1/3,1/3)+\delta(32t+c(t),-32t+c(t),-2c(t)),\\
q_t(\pm)&=1/2\pm\kappa\delta^2 h(t).
\end{split}
\]
Since \(0<c(t)<1\) on \([1,2]\), each input offset has magnitude at most \(65\), each coordinate is at least \(1/6\), and the row sums to one. The outputs are positive and normalized since \(|h(t)|<2\). Let \(s_x=(\mu,-\mu,0)_x\) and \(e_x=(1/6,1/6,-1/3)_x\) in the same order. Put
\[
 T_x=\mathrm{id}+\delta^2\mathcal G+\delta s_x\mathcal K,\qquad
 A_{\pm,x}=\tfrac12 T_x\ \pm\kappa\delta^2 B\ \pm\kappa\delta e_x J .
\]
The branches sum to \(T_x\), which is TP by trace annihilation. The averages of \(s_x\) and \(e_x\) are respectively \(\delta t\) and \(\delta c(t)\). The two pencil identities give \(\sum_xp_t(x)A_{\pm,x}(H_t)=q_t(\pm)H_t\).

Use the paper's unnormalized Choi convention \(\operatorname{Ch}(D)=\sum_{a,b}E_{ab}\otimes D(E_{ab})\) with \(\lvert V\rangle=\sum_a e_a\otimes Ve_a\). A Pauli-coordinate matrix \(D\) satisfies \(\|\operatorname{Ch}(D)\|\le\frac12\sum_{a,b}|D_{ab}|\), by expansion in Pauli tensor products. This gives
\[
 \|\operatorname{Ch}(\mathcal E)\|\le d_0<1/12,\qquad
 \|\operatorname{Ch}(B)\|\le129339/27775<5.
\]
The identity and reset parts of every branch contribute
\[
 \frac{1-a\delta^2}{2}|I\rangle\langle I|+
 \frac{a\delta^2}{2}(I_2\otimes\sigma).
\]
The leading coefficient exceeds \(1/8\), and the reset floor is at least \(\delta^2 I_4/10\) since \(4/5<a<1\) and \(\sigma\succeq I_2/4\). The cross term is \(\delta(|V\rangle\langle I|+|I\rangle\langle V|)\) with
\[
 V=(s_x/2+\delta g/2)V_K\pm\kappa e_x V_J .
\]
The Frobenius norms satisfy \(\|V_K\|_F^2=1/2\), \(\|V_J\|_F^2=(1+\beta^2)/(2s^2)<1\), and \(0<g<1\). Hence \(\|V\|_F\le 1/128+1/780+1/12288<1/64\). Young's inequality bounds the absolute quadratic form of the cross term at \(\xi\) by \(\frac18|\langle I,\xi\rangle|^2+8\delta^2\|V\|_F^2\|\xi\|^2\). After the identity contribution absorbs the first term, the total isotropic cost of the cross term, \(\delta^2\mathcal E/2\), and \(\pm\kappa\delta^2 B\) is less than
\[
 \delta^2(1/512+1/24+5/4096)<\delta^2/20 .
\]
Thus \(\operatorname{Ch}(A_{\pm,x})\succeq\delta^2 I_4/20\) at all six branches, and the totals are channels. Rational \(t,\delta\) give rational physical probabilities and Gaussian-rational matrix data.

### The signal is outside the quadratic feature span

Let \(W=\operatorname{span}_{\mathbb R}\{1,t,t^2,c,tc,c^2\}\). The rational function \(c\) has three simple poles, \(0\) and the roots \(z_\pm=(-3\pm 4i)/5\) of \(F\). At each pole \(h\) has at most a simple pole, so an identity
\[
 h=a_0+a_1t+a_2t^2+(b_0+b_1t)c+b_2 c^2
\]
forces \(b_2=0\). The ratio of residues of \(h\) and \(c\) equals \(N(t)=h(t)/c(t)\) evaluated at the pole. At \(z_\pm\), this equals \((5t+3)/4\) because \(N(t)=(5t+3)/4-(3/4)F(t)\). The two distinct poles therefore determine \(b_0+b_1t=(5t+3)/4\). At \(0\), however, \(h\) is analytic and \(c\) has a simple pole, so the coefficient must vanish there. Its value is \(3/4\), a contradiction. The same argument with zero on the left proves independence of the six members of \(W\). These identities over \(\mathbb C(t)\) establish independence over \(\mathbb R\).

Put \(D_1(t)=5tF(t)=5t^3+6t^2+5t\). Multiplying each of the seven functions by \(4D_1(t)^2\) gives an integer-coefficient polynomial of degree at most eight since \(c=5/D_1\) and \(h=(7t-15t^2)/(4D_1)\). Thus the seven evaluation columns have full rank on any nine distinct nodes of \([1,2]\). A nonzero combination would otherwise yield a nonzero polynomial of degree at most eight with nine roots. Generic rational choices give full rank on every seven-node subset. Independence implies the evaluation functionals on \((1,2)\) span the dual, so the product of the seven-node determinants over all subsets is a nonzero rational function of all nodes. Such a function is nonzero at some rational tuple in \((1,2)^k\).

### Uniform lower bound against arbitrary classical helpers

Let \(m\ge1\), \(k=8m+1\), \(N_1=k+1\), and \(t_i=1+i/N_1\) for \(1\le i\le k\). Denote by \(p_*\) the uniform input row and by \(v(t)\) the vector multiplying \(\delta\) in \(p_t\). On every segment \(p_*+u v(t_i)\), \(0\le u\le\delta\), each coordinate is at least \(1/6\), and \(\|v(t_i)\|_\infty\le65\).

In any classical competitor on at most \(m\) labels, the total averaged transition has the same graph for every positive input law, namely the union of the graphs of the physical totals. Its returned memory is stationary. The stationary law gives mass only to closed irreducible classes and is a scalar multiple of the unique stationary probability column on each active class. An outcome matrix is entrywise dominated by its total, so no branch can carry mass between distinct closed classes. Restricting and renormalizing the whole output equations shows that each active class individually gives product return. Assign each hypothesis to one active class. Some class receives at least nine distinct nodes.

For that class let \(b\le m\) be its number of labels and \(g_C(p)\) the plus-output probability from its unique stationary law at the positive row \(p\). The Markov chain tree formula writes \(g_C=N_C/D_C\). Each stationary tree weight is a homogeneous polynomial of degree \(b-1\) in the physical probabilities with nonnegative coefficients. Their sum is \(D_C>0\) on the positive simplex. The numerator \(N_C\) sums each tree weight times its label's plus-emission probability, a nonnegative linear form in \(p\). Hence \(N_C\) has nonnegative coefficients, degree at most \(b\), and \(0\le g_C\le1\). This defines \(g_C\) even outside the rows assigned to the class. [Release 010, Classical tools for normalized return](../catalyst_size.tex#L316)

Along each segment, a polynomial \(U\) with nonnegative coefficients and degree at most \(m\) satisfies \(|U^{(j)}|\le B_m^j U\) for \(j\le3\), with \(B_m=390m\). Each differentiated factor costs at most \(65/(1/6)=390\), and there are at most \(m^j\) ordered choices in a monomial. Differentiating \(g_C D_C=N_C\) and using \(0\le g_C\le1\) inductively gives \(|g_C^{(j)}|\le C_j B_m^j\) with \(C_0=1,C_1=2,C_2=6,C_3=26\). These constants are uniform over all transitions and output probabilities.

The second-order Taylor polynomial of \(g_C\) at \(p_*\), evaluated at \(p_*+\delta v(t_i)\), belongs to the evaluated space \(W\) because \(v(t)\) is linear in \(t,c(t)\). Its error is at most \(C_m\delta^3\), where \(C_m=26(390m)^3/6\). At the assigned samples \(g_C(p_{t_i})=1/2+\kappa\delta^2h(t_i)\). Subtracting \(1/2\) from the Taylor polynomial and dividing by \(\kappa\delta^2\) gives an element of the evaluated \(W\) at maximum-norm distance at most \(C_m\delta/\kappa\) from the vector of \(h\)-values. The polynomial is common to all nodes assigned to that class even when the instrument depends on \(\delta\).

For an explicit distance bound on each nine-node subset, take a nonzero \(7\times7\) minor of the seven columns. At each selected \(t_i\) multiply the row by \(4D_1(t_i)^2N_1^8\), giving integer entries by the polynomial degree bound. As \(D_1(t_i)\le74\), each scale factor is at most \(22000N_1^8\). The unscaled minor has absolute determinant at least \((22000N_1^8)^{-7}\). The cofactors of its \(h\)-column give a left annihilator \(y\) of the evaluated \(W\), extended by zero on unselected nodes. The other six columns have entries of magnitude at most \(4\), so \(\|y\|_1\le7\cdot6!\cdot4^6\). It follows that on every nine-node subset
\[
 \operatorname{dist}_\infty(h,W)\ge\frac{|y\cdot h|}{\|y\|_1}\ge\frac1{L_*},
 \qquad L_*=(22000N_1^8)^7\cdot7\cdot6!\cdot4^6 .
\]
Choose the positive rational \(\delta=\min\{1/390,\kappa/(2 C_m L_*)\}\). The Taylor estimate would then give distance at most \(1/(2L_*)\) on nine assigned nodes, a contradiction. The upper bound \(M\le k\) follows from deterministic hypothesis labels, each retaining its label and sampling its target row. For generic nodes one uses \(6m+1\) hypotheses, checks seven-node subsets, and chooses \(\delta\) using the positive minimum distance over that finite family.

### Where the binary argument breaks

Release 010's common reducing sector argument applies for any number of strictly positive inputs. The supports are invariant under every Kraus operator. On their span, a faithful stationary state at one positive input law gives an orthogonal decomposition into common irreducible reducing sectors, and compression in any active sector preserves the product equations. Here the Choi bounds are strict, so a one-dimensional invariant sector is impossible. An instrument preserving a one-dimensional subspace has a Kraus span contained in the proper subspace of matrices preserving that line, inconsistent with full Choi rank.

In the binary proof, the cyclic stationary numerator \(n(w)\) on an irreducible sector has degree at most \(r-1\) for a cyclic dimension \(r\le d^2\). Its coefficients form a basis of the cyclic subspace, so linear functionals give every polynomial \(f(w)\) of degree at most \(r-1\). Exact products require \(q_i(y)f(w_i)\) to match some degree-\(r\) polynomial for every such \(f\). At \(r+2\) distinct nodes, first take \(f=1\) to obtain a degree-\(r\) candidate for \(q(y)\). If its degree is \(e\ge2\), taking \(f=w^{r+1-e}\) contradicts the degree-\(r\) agreement. Thus the output is affine, and the vector polynomial identity extends to the full interval. Positivity at its endpoints gives one stochastic converter. With at most \(r+1\) distinct nodes, partition the nodes into pairs and a possible singleton. Each pair's likelihood ratio inequalities from the product equations give a stochastic converter by inversion of the two independent input columns. One deterministic label per group then suffices, and summing sector budgets gives \(\lceil(d^2+1)/2\rceil\).

For ternary qubits the stationary numerator is polynomial in two input coordinates after clearing the stationary denominator, and return equations can hold along a nonlinear curve. The construction gives exact return on \(tF(t)c=1\) in the two affine input features, with an output \(h\) that fails even quadratic interpolation.

The Release 010 qutrit ternary construction uses two distinct conjugate Hamiltonian frequency pairs to obstruct affine interpolation of the residue ratios. Keeping only one pair of frequencies \(\pm i\omega\) in its formulas gives \(c=2/(1+\omega^2t^2)\) and \(h=-\omega^2tc\), which is already quadratic in the two input features. The qubit construction here uses three simple control poles with incompatible ratios. Its stationary drift is anisotropic and its tangent outcome map combines a Hamiltonian term with a Pauli anticommutator. The twelve-input qubit construction in Release 010 supplies three Hamiltonian and three outcome control features and proves independence modulo all their quadratic products. This construction uses one Hamiltonian input feature and one outcome input feature. [Release 010, normalized binary, ternary and twelve-input sections](../catalyst_size.tex#L357)

### Construction lemma

Fix a positive normalized center \(p_*\), a linear map \(L_0\) into its simplex's tangent space, finite feature vectors \(f_i\in\mathbb R^\ell\), scalars \(h_i\), and constants \(q_*\in(0,1)\) and \(\kappa\ne0\). Suppose a quantum instrument, allowed to depend on \(\delta\), gives exact product return from \(p_*+\delta L_0f_i\) to binary outputs with first probability \(q_*+\kappa\delta^2h_i\) for arbitrarily small \(\delta>0\). Suppose the \(h_i\)-vector on every \(r\)-element subset is outside the evaluations of degree-at-most-two polynomials in \(f_i\). For every \(m\) with \(k>(r-1)m\), the unrestricted minimum exceeds \(m\) for all sufficiently small such \(\delta\).

Indeed some active classical class would receive \(r\) nodes. The tree derivative estimate is uniform on those segments since the fixed center is positive and there are finitely many bounded directions. Subtracting \(q_*\) and dividing its second-order Taylor approximation by \(\kappa\delta^2\) would place the given \(h\)-vector within \(O_m(\delta)\) of the closed evaluated polynomial space. Its distance is positive, with a positive minimum over all the \(r\)-element subsets. In this construction one takes \(\ell=2\), \(f_i=(t_i,c(t_i))\), and \(r=9\) on the explicit grid.

## CHECKED-ON-EXAMPLES

Run from the worktree root with

```sh
python -I -B verification/verify_ternary_qubit.py
```

The replay passed the symbolic pencil and branch identities, the rational Choi-bound inequalities, 24 Gaussian-rational Choi margin checks, exact products on 34 tuned rational rows, and cofactor checks on six nine-node subsets. It uses no floating point. The uniform assertions follow from the displayed polynomial identities, Choi estimates, and stationary-tree argument. [verify_ternary_qubit.py](verification/verify_ternary_qubit.py)

## CONJECTURED

No conjecture is needed for the ternary qubit size conclusion. The minimum hypothesis count forcing unbounded faithful size and the optimal growth constant for the raw family remain open here.
