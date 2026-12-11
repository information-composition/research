VERDICT: CORRECT
The six fixed completely positive maps realize strictly positive normalized tables and exactly return a faithful qubit on both outcomes.
Every finite classical competitor, with arbitrary real entries and arbitrary helper supports, needs at least \(\lceil k/3\rceil\) labels.
The key step is the signed endpoint obstruction for each assigned plus-outcome block, which makes its cleared determinant a nonzero polynomial.
Deterministic hypothesis labels give \(M\le k\), and the six quantum maps are independent of both \(u\) and \(k\).
Exact checks passed on 50 rows, including the four requested grids, and excluded every label count below the bound for \(k=2,\dots,7\).

## Exact model

Let \(I,X,Y\) be nonempty finite sets of hypotheses, physical inputs, and physical outputs. In the strictly positive normalized setting, \(p_i(x)>0\), \(q_i(y)>0\), \(\sum_xp_i(x)=1\), and \(\sum_yq_i(y)=1\) for every \(i\). A faithful qubit witness consists of Hermitian positive-definite trace-one matrices \(H_i\in M_2(\mathbb C)\) and a common complex-linear completely positive map \(A_{y,x}:M_2(\mathbb C)\to M_2(\mathbb C)\) for each \(y,x\). The unnormalized Choi matrix is \(\sum_{j,l} E_{jl}\otimes A_{y,x}(E_{jl})\), with the input factor first. Complete positivity is equivalent to positive semidefiniteness of this matrix. For each \(x\), \(\sum_y A_{y,x}\) preserves the trace of every matrix. The equation

\[
\sum_x p_i(x)A_{y,x}(H_i)=q_i(y)H_i\qquad(i\in I,\ y\in Y)
\]

specifies exact return of the whole helper state conditional on the output and the hypothesis.

For every finite nonempty classical label set \(Z\), a competitor may use any family of real probability columns \(R_i\in\mathbb R^Z_{\ge0}\) with \(\sum_zR_i(z)=1\), including arbitrary zeros, and any common family of real nonnegative matrices \(B_{y,x}\) with destination rows and origin columns. For every input \(x\) and origin \(z\), \(\sum_{y,z'}B_{y,x}(z',z)=1\). The whole product equations are \(\sum_xp_i(x)B_{y,x}R_i=q_i(y)R_i\) for every \(i,y\). The classical matrices may be chosen independently of the quantum maps. The unrestricted minimum \(M(P,Q)\) ranges over all such witnesses and every finite label count, with value \(+\infty\) for an empty minimum. Classical faithfulness would require every \(R_i(z)>0\) and a full support-intersection nerve would require a common positive label. Here deterministic and disjoint supports are allowed. The zero-label case is impossible because a probability column must sum to one. [Release 010, §2 and Choi conventions](../../release-010/catalyst_size.tex#L63) · [Dan Burke's addendum, Definitions](../../note.md#definitions)

## PROVED

1. **NOTE — Model and quantifiers, RESULTS.md lines 12–27.** The theorem is a statement about \(X=\{0,1,2\}\), \(Y=\{+,-\}\) and every \(k\ge1\) distinct real parameters \(u_j>1/4\). For every \(n\ge1\) and every candidate normalized classical helper of size \(n\), an exact witness implies \(k\le3n\). Its quantum witness is faithful and both output equations are required. The model agrees with both sources. Suggested edit — give the displayed classical product equation the same prominence as the quantum equation. [Model and theorem](../RESULTS.md#model)

2. **NOTE — All six branches and all three totals, RESULTS.md lines 31–46.** Put \(a=1/4\), \(e=1/2\), \(\nu=1/4\) and \(\zeta=(3+4i)/5\). Then \(|\zeta|^2=1\) and \(U=\operatorname{diag}(1,\zeta)\) is unitary. The Choi matrices of \((A_{+,0},A_{+,1},A_{+,2})\) are \(a|U\rangle\langle U|\), \(E^T\otimes\sigma\), and \(0\). Those of \((A_{-,0},A_{-,1},A_{-,2})\) are \((1-a)|I_2\rangle\langle I_2|\), \((I_2-E)^T\otimes\sigma\), and \(|U\rangle\langle U|\). Here \(|V\rangle=\sum_j e_j\otimes Ve_j\). The reset Choi formula follows from \(\operatorname{tr}(FE_{jl})=F_{lj}\). The eigenvalues of \(\sigma,E,I_2-E\) are each \(1/4,3/4\) in the eigenbasis of \(X_{\rm P}\). Each Choi matrix is therefore positive semidefinite. The three total maps have trace \((a+1-a)\operatorname{tr}Z\), \(\operatorname{tr}Z\operatorname{tr}\sigma\), and \(\operatorname{tr}(UZU^*)\), respectively, all equal to \(\operatorname{tr}Z\) for every \(Z\). The zero branch at input 2 is admissible under the stated Choi and row conditions. Suggested edit — display the Choi matrices of the rank-one and zero branches if listing all six explicitly. [Instrument](../RESULTS.md#fixed-maps-and-exact-quantum-returns)

3. **NOTE — Faithfulness, normalization and whole product return, RESULTS.md lines 48–73.** The diagonal of \(H_u\) is \((1/2,1/2)\) and its \(10\) entry is \((u-a)/[4(u-a\zeta)]\), with the \(01\) entry its conjugate. These entries solve the resolvent equation, since the conjugation multipliers of \(E_{00},E_{11},E_{10},E_{01}\) are \(1,1,\zeta,\bar\zeta\). For \(D=|u-a\zeta|^2\) at real \(u>a\), \(D-(u-a)^2=4au/5>0\). Thus the diagonals of \(H_u-I_2/4\) are \(1/4\) and its determinant is \(au/(20D)>0\). This independently proves trace one and even \(H_u\succ I_2/4\) on the stated interval. With \(f=\operatorname{tr}(EH_u)\in[1/4,3/4]\), \(v=(u-a)/f>0\), \(w=a(1-f)/f>0\), \(\ell=1+v+w\). The plus branch equals \(a\mathcal U(H_u)+vf\sigma=uH_u\) before normalization. For the minus branch, eliminating \(\mathcal U(H_u)\) leaves \((1-a+wu/a)H_u\) plus \([v(1-f)-w(u-a)/a]\sigma\). The bracket is zero by the definitions of \(v,w\). Both outcome weights are positive and sum to \(\ell\) since \(v=(u-a)(1+w/a)\). Dividing both matrix equations by \(\ell\) therefore gives the exact normalized product returns. The input ratios recover \(u=a+av/(a+w)\). On the displayed grid, \(3/4<u<5/4\) implies \(2/3\le v\le4\), \(1/12\le w\le3/4\), and \(\ell\le23/4\), yielding the stated lower bounds \(1/69\) and \(3/23\). At rational \(u\), the conjugate entries of the state are Gaussian rational, the trace against \(E\) is real rational, and the physical weights are formed by rational operations with nonzero denominators. Suggested edit — the explicit determinant gives a short second certificate of the state floor. [State and product equations](../RESULTS.md#fixed-maps-and-exact-quantum-returns)

4. **NOTE — Algebraic denominators and node distinctness, RESULTS.md lines 79–97 and 109–114.** Tracing the explicit state gives
   \[
      f=e+\frac{\nu}{4}(u-a)
       \left(\frac1{u-a\zeta}+\frac1{u-a\bar\zeta}\right)=\frac{P_1}{D}.
   \]
   The pair of simple fractions has sum \((2u-6a/5)/D\). Hence \(P_0=(u-a)D\), \(P_1=eD+(\nu/4)(u-a)(2u-6a/5)\), \(v=P_0/P_1\), \(w=a(D-P_1)/P_1\). We have \(P_1(u)>0\) on the physical interval, \(P_1(a)=1/40\), \(P_1(a\zeta)=-(2+i)/400\), and \(P_1(a\bar\zeta)=-(2-i)/400\). These are all three distinct roots of \(P_0\), so \(P_0\) and \(P_1\) are coprime over \(\mathbb C\). The specialized pairs \((v,w)\) are \((0,a)\) at \(a\) and \((0,-a)\) at either complex root. The specializations are of the rational input ratios. The real sample denominator \(\ell\) is positive, and the exact grid step \(1/[2(k+1)]\) makes the nodes distinct. The four types of cleared coefficients \(uP_1,P_1,P_0,a(D-P_1)\) have respective degrees \(3,2,3,2\). Suggested edit — put the nonzero values of \(P_1\) beside the two endpoint substitutions. [Polynomials and endpoints](../RESULTS.md#polynomial-identities-at-the-real-and-complex-specializations)

5. **NOTE — Graph and support reduction, RESULTS.md lines 101–105.** Strict positivity of \(1,v,w\) fixes the plus graph on the entire interval. In \((B_0+vB_1+wB_2)R_u=uR_u\), a positive coordinate contributes positively along each outgoing edge. Since \(u>0\), the destination coordinate is positive. Each component is entirely active or entirely inactive. An active source in the condensation graph exists because that finite graph is acyclic. All off-block incoming terms vanish, either by the source property or because the originating coordinate is zero. The block thus has a strictly positive eigenvector of eigenvalue \(u\), giving radius \(u\). A zero singleton cannot receive a sample, and outgoing flow from a source is allowed. This is Theorem A's plus-graph argument with the additional positive weight. Release 010's normalized closed-class lemma and the addendum's stationary argument concern the total transition graph. Those results have strictly positive normalized inputs and column-stochastic totals as hypotheses, satisfied here, but the claimed universal proof needs only the plus equations. Suggested edit — cite Theorem A's source-component subsection here and state which graph is in use. [Claimed reduction](../RESULTS.md#exclusion-of-all-small-classical-helpers) · [Release 010, source components and closed classes](../../release-010/catalyst_size.tex#L250)

6. **NOTE — Degree count, continuation and endpoint exclusion, RESULTS.md lines 107–136.** The eigenvector and nonzero \(P_1\) give a zero of \(G_C\) at each assigned sample. Each determinant term uses \(b\) entries of degree at most three, so \(\deg G_C\le3b\) when \(G_C\) is nonzero. To test that proviso, suppose \(G_C\) vanishes identically. Then \(u\) is an eigenvalue of \(F_C(u)\) for every real \(u>a\). For \(b>1\) the same strongly connected positive-entry graph makes that block irreducible on the whole interval. At any equality \(u=\rho(F_C(u))\), the positive Perron root is algebraically simple even for a periodic block. The characteristic polynomial has a unique real root nearby by the implicit function theorem at that simple root. Both \(u\) and the spectral radius are continuous, real roots nearby. Thus their equality set is open as well as closed and contains an assigned sample. For \(b=1\) the scalar eigenvalue identity gives the same result directly.

   Continuity to \(a\) gives \(\rho(M_C)=a\) with \(M_C=B_{0,C}+aB_{2,C}\), even if the endpoint is reducible. Substitution at \(a\zeta\) gives \(S_C=B_{0,C}-aB_{2,C}\) with eigenvalue \(a\zeta\). Its entrywise absolute value satisfies \(|S_C|\le M_C\). If \(S_Cz=a\zeta z\), then \(a|z|\le|S_C|\,|z|\). Iterating and taking roots of induced infinity norms gives \(a\le\rho(|S_C|)\), whereas \(|S_C|^j\le M_C^j\) gives \(\rho(|S_C|)\le a\). The nonnegative lift with diagonal blocks \(S_C^+\) and off-diagonal blocks \(S_C^-\) restricts to \(|S_C|\) on vectors \((z,z)\) and to \(S_C\) on \((z,-z)\). Consequently it has radius \(a\) and eigenvalue \(a\zeta\) on that spectral circle. In block triangular form some strongly connected diagonal block has that eigenvalue, and its radius equals \(a\). Its peripheral eigenvalues divided by \(a\) are roots of unity by irreducible Perron–Frobenius. A root of unity \(\zeta\) would make \(\zeta+\zeta^{-1}=6/5\) a rational algebraic integer, contrary to \(6/5\notin\mathbb Z\).

   The contradiction directly proves nonvanishing of \(G_C\). Theorem A's binary physical-factor exclusion and the formal intersection result with that exclusion as a hypothesis cannot be plugged in with three physical weights. Here the signed endpoint proof supplies the needed nonvanishing directly, so neither divisibility by a physical factor nor a coprimality assumption is needed for the count. Each assigned block covers at most \(3b\) distinct nodes, and the components of the common graph are disjoint. Summing gives \(k\le3|Z|\) for every classical witness. Suggested edit — explicitly name nonvanishing of \(G_C\) as the replacement for Theorem A's factor exclusion. [Claimed count and endpoint proof](../RESULTS.md#exclusion-of-all-small-classical-helpers) · [Release 010, raw factor and count](../../release-010/catalyst_size.tex#L270) · [Addendum formal coverage](../../release-010/addendum-ternary-qubit/formal/README.md#coverage)

7. **NOTE — Upper bound and fixed maps, RESULTS.md lines 19, 23–27, 31–46 and 136.** Take \(Z=I\), \(R_i=e_i\), and \(B_{y,x}=\operatorname{diag}(q_j(y):j\in I)\) at each input. These are nonnegative with totals equal to identity. The input row sum is one, so both products are \(q_i(y)e_i\). The six quantum branches depend only on the displayed constants. The parameter \(u\) specifies the experiment rows and state, and \(k\) specifies how many rows are used. Suggested edit — display the diagonal classical matrices for the upper bound. [Model and theorem](../RESULTS.md#model)

8. **MINOR — Relation to the addendum, RESULTS.md line 140.** The discussion of the tuning-dependent certificate for Dan Burke's Theorem 1 is sound. Theorem 2 of that addendum also already attains \(M=\lceil k/3\rceil\) on a different family via \(k\)-dependent tuning. The advance here is making the normalized instrument fixed while retaining the lower bound. Suggested edit — mention Theorem 2 alongside Theorem 1 and distinguish its exact minimum from the fixed-instrument result. [Prior construction discussion](../RESULTS.md#relation-to-the-tuned-constructions) · [Dan Burke's Theorem 2](../../note.md#L153)

## CHECKED-ON-EXAMPLES

9. **NOTE — Independent exact verification, RESULTS.md lines 46–97 and 144–148.** The independent check reconstructs the branch superoperators in row-major matrix coordinates, reshuffles to Choi form, certifies six positive semidefinite Gram decompositions and verifies the three trace identities. It checks Hermiticity, trace one, the state floor by a determinant identity, the strictly positive rational functions on \(u>a\), both whole returned-state identities, the coefficient degrees, and the three specializations. It also checks 100 exact product returns on 50 rows, using the displayed grid for \(k=2,3,4,5,6,7,10,13\). This includes \(k=3m+1\) for each \(m=1,2,3,4\). Both the default replay of the manuscript check and the requested four budgets passed. Suggested edit — add the four-budget command if documenting coverage of \(m=1,\dots,4\). [Independent verification and expected output](README.md) · [Manuscript verification](../verification/README.md)

10. **NOTE — Adversarial classical search, RESULTS.md lines 23–27 and 99–136.** The positive-label budgets strictly below \(\lceil k/3\rceil\) are empty for \(k=2,3\), are \(\{1\}\) for \(k=4,5,6\), and are \(\{1,2\}\) for \(k=7\). For one label the exact feasibility problem is \(P c=q_+\), \(c\in[0,1]^3\). A nonempty intersection of a cube with this affine space has a vertex, so enumeration of square systems obtained by adjoining coordinate faces is exhaustive. Every four-row augmented minor is nonzero on these grids for \(k\ge4\), excluding one label even with arbitrary real coefficients. On the \(k=3\) grid the exact cube check separately excludes one label. Searching partitions into feasible groups produces exact deterministic-label witnesses and certifies their normalized product equations. The results are

    | \(k\) | Lower bound under review | One-label check | Deterministic-label witness size | Unrestricted \(M\) established here |
    |---:|---:|:---|---:|:---|
    | 2 | 1 | Feasible | 1 | 1 |
    | 3 | 1 | Infeasible | 2 | 2 |
    | 4 | 2 | Infeasible | 2 | 2 |
    | 5 | 2 | Infeasible | 2 | 2 |
    | 6 | 2 | Infeasible | 3 | \(2\le M\le3\) |
    | 7 | 3 | Infeasible | 3 | 3 |

    The two-label exclusion at \(k=7\) was rederived using the total transition rather than plus components. Write \(r=(r_0,r_1,r_2)=2560(P_1,P_0,a(D-P_1))\), so \(p_u=r/\sum_xr_x\) and \(q_u(+)=u r_0/\sum_xr_x\). Let \(T_x=B_{+,x}+B_{-,x}\). For two labels the positive weights give a common graph of total transitions. If the graph is reducible, stationarity and the closed-class lemma restrict each row to one active singleton. Since each singleton can cover at most three nodes by the four-row minors, two cannot cover seven.

    If the graph is irreducible, the stationary column is proportional to
    \[
        z(u)=\left(\Big[\sum_xr_x(u)T_x\Big]_{12},
                  \Big[\sum_xr_x(u)T_x\Big]_{21}\right)^T>0
        \qquad(u>a).
    \]
    The sampled plus equation is \([\sum_xr_x(u)B_{+,x}-u r_0(u)I_2]z(u)=0\). Each coordinate is a polynomial of degree at most six. Seven distinct rational test nodes force both residuals to vanish identically over \(\mathbb R\). For all real \(u>a\) the resulting plus matrix \(\sum_x r_x B_{+,x}/r_0\) has a positive eigenvector of eigenvalue \(u\). Diagonal similarity by that vector gives row sums \(u\), proving the radius is \(u\) without any assumption on irreducibility of the plus graph. Taking the limit at \(u=a\) yields \(\rho(M)=a\) with \(M=B_{+,0}+aB_{+,2}\).

    The determinant of \(\sum_xr_xB_{+,x}-ur_0I_2\) vanishes on the real interval and is identically zero. At \(u=a\zeta\) this makes \(\zeta,\bar\zeta\) the eigenvalues of the real matrix \(J=(B_{+,0}-aB_{+,2})/a\). Therefore \(\operatorname{tr}J=6/5\) and \(\det J=1\). If the diagonal entries are \(d_1,d_2\), then \(d_1d_2\le9/25\) and the off-diagonal product equals \(d_1d_2-1\le-16/25\). The larger eigenvalue of \(|J|\) is at least \((|d_1|+|d_2|+2\sqrt{|J_{12}J_{21}|})/2\ge7/5\). This contradicts \(|J|\le M/a\) and \(\rho(M/a)=1\). The small-case exclusion uses only real nonnegativity and stationarity of the competitor and exact polynomial and algebraic constraints. No floating point, LP or SDP was used. Suggested edit — add the small-grid exact minima if reporting finite-grid costs beyond the universal inequalities. [Exact search and replay](README.md)

### Manuscript checker replay

From the worktree root, the command

~~~sh
python -I -B release-010/addendum-ternary-qubit/fixed-instrument/verification/verify_fixed_instrument.py
~~~

exited successfully and printed

~~~text
Fixed maps: six exact Choi PSD checks and three TP checks passed
Symbolic normalization and both entire returned-state equations passed
Cleared determinant degrees, signed endpoint specializations, and lift passed
m=1: 4 distinct rational rows, 8 exact product returns, one-label rank obstruction passed
m=2: 7 distinct rational rows, 14 exact product returns, one-label rank obstruction passed
m=5: 16 distinct rational rows, 32 exact product returns, one-label rank obstruction passed
~~~

The same command with the arguments `--m 1 2 3 4` exited successfully, printing the same first three lines followed by

~~~text
m=1: 4 distinct rational rows, 8 exact product returns, one-label rank obstruction passed
m=2: 7 distinct rational rows, 14 exact product returns, one-label rank obstruction passed
m=3: 10 distinct rational rows, 20 exact product returns, one-label rank obstruction passed
m=4: 13 distinct rational rows, 26 exact product returns, one-label rank obstruction passed
~~~
