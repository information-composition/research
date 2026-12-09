# Finite decision losses and notation

This appendix also fixes the convention for the success budget. Symbols in different local constructions may be reused: \(E\) in the raw theorem is the set of rows with matched \emph{physical totals}; \(E_{\rm loc}\) in Appendix D is the set of required-exact rows of a single family of graded comparisons. The latter need not consist of all physically matched rows.

## Finite comparison and the restricted cone

Let \(U_1,\ldots,U_m,V_1,\ldots,V_n\in\mathbb R_+^k\) be columns with \(\sum U_a=\sum V_b\). The feasible output tables \(V'_b=\sum_a t_{ba}U_a\), \(t_{ba}\ge0,\ \sum_b t_{ba}=1\), form a compact convex polytope. Its minimum against a linear functional \((c_b)_b\) is \(\sum_a\min_b c_b\cdot U_a\), because the source slots decouple. If \(V\) is infeasible, strict separation gives \(c_b\) with \(\sum_b c_b\cdot V_b<\sum_a\min_b c_b\cdot U_a\). Taking \(g(v)=\min_b c_b\cdot v\) then witnesses a negative gap. Conversely stochastic mixing cannot decrease the sum of a concave homogeneous loss. Subtracting \(\sum_i g(e_i)v_i\) from \(g(v)\) leaves the gap unchanged. Each resulting coefficient vector is nonnegative, and the normalized loss vanishes on axes. This is the finite decision form of Blackwell comparison [Blackwell, 1953]. No quantum decision theorem is assumed.

For any finite set of input, output, translated-probe, boundary and axis coordinates \(\mathscr V\), adjoin the raw deficit \(d\) as a test point. Define the evaluation cone as in Lemma 2: at each point a nonnegative supporting vector achieves the stored value and majorizes the stored values at all other points. The pointwise minimum of those vectors proves sufficiency, and any finite minimum supplies supporting vectors proving necessity. Finite weight choices follow by checking finitely many generators. In particular, if \(p\ge0\) on this cone and \(q\ge0\) on \(p=0\), take \(\epsilon>0\) strictly less than each ratio \(p/(-q)\) on the generators with \(q<0\); if there are no such generators any positive weight works. Then \(p+\epsilon q\ge0\) and its zero set is \(p=q=0\). The large-weight version used to remove the restriction \(g(d)=0\) is the same argument with \(p=g(d)\). Whenever a new probe is required, its coordinates are included before the weights are chosen.

## Reading the analytic notation

A physical letter is an actual input \(x\) or output \(y\); a flag is a finite auxiliary subspace or label. A \*grade\* is an element of a finitely generated torsion-free additive group. For finite shift support \(B\), the erosion \(U\ominus B=\{t:t-b\in U\text{ for every }b\in B\}\) specifies exactly the total grades retained after tensoring; it is not set subtraction. A finite row grade law is expressed as a polynomial in formal group monomials: products are finite convolutions, and the support of a product of positive laws is the Minkowski sum of their supports. In operator formulas \(K^*\) denotes adjoint, \(H>0\) means strictly positive on its stated flag, and an \*underfill\* is an actual completely positive, trace-nonincreasing map whose difference from each requested output is positive semidefinite. A \*debt\* is that output difference. It need not equal unspent input capacity. "Real" refers to an actual available input or operation, not restriction of the underlying vectors to the real field.

In Appendices B–G, local formula numbers and subsection numbers mentioned without an appendix refer to the indicated module; a reference to a numbered formula of the positive theorem refers to the fixed Release 007 paper (v1.1). Short labels \(G(n)\) and \(I(n,E)\) refer respectively to its positive Theorem 3 and the strengthened underfill theorem in Appendix D. TP and TNI stand for trace preserving and trace nonincreasing. A positive measure on a finite set assigns positive mass to each of its stated support points. Scalar restrictions \(g_B,h_B\) are always evaluated after extension by zero. The notation \([0]=0\) applies only to the free group of nonzero column vectors.

# Shorted supports and relative cocycles

First consider a genuine trace-preserving restriction on the common physical columns. In the raw problem this applies on every mask meeting a matched physical row, and not on arbitrary wholly surplus masks (Appendix F). In this appendix the first two lemmas are stated in matched notation; the proof of the precise restricted-union version is given in Appendix F.

## The maximal positive short and downset masses

Let \(P,Q\) be normalized finite classical experiments on \(k\) states, with arbitrary physical zeros and an exact finite-dimensional quantum catalyst \((\tau_i)_{i=1}^k\) with **common support intersection**
\[
 W_{[k]}=\bigcap_i \operatorname{supp}\tau_i\ne\{0\}.
\]
Write \(V_i=\operatorname{supp}\tau_i\), \(W_A=\bigcap_{i\in A}V_i\) for nonempty \(A\), \(X_{\uparrow A}=\{x:A\subseteq S_x\}\), \(Y_{\uparrow A}=\{y:A\subseteq T_y\}\), and for \(i\in A\)
\[
 s_i^A=\sum_{x\in X_{\uparrow A}}p_i(x),\qquad
 t_i^A=\sum_{y\in Y_{\uparrow A}}q_i(y),\qquad d_i^A=t_i^A-s_i^A.
\]
These are the row masses restricted to the shared physical support of A; the corresponding raw positive subtable is denoted \(P_A\) or \(Q_A\).

Let \(H_i^A\) be the short of \(\tau_i\) to \(W_A\), i.e. The unique maximum PSD operator bounded by \(\tau_i\) and supported on \(W_A\). It is faithful on \(W_A\) (the shorted operator of Anderson and Trapp; see the explicit formula below). Fix \(x\in X_{\uparrow A}\). For any Kraus \(K_{y|x}\), positivity and the exact product return imply:
- if \(y\notin Y_{\uparrow A}\), then \(K_{y|x}W_A=0\), since some \(i\in A\) has \(p_i(x)>0,q_i(y)=0\);
- otherwise \(K_{y|x}W_A\subseteq W_A\), as \(K_{y|x}V_i\subseteq V_i\) for every \(i\in A\).
Restriction to \(W_A\) is therefore TP per input and yields
\[
 \sum_{x\in X_{\uparrow A},\nu}p_i(x)K_{y|x,\nu}H_i^A K_{y|x,\nu}^\dagger
 \preceq q_i(y)H_i^A\quad (y\in Y_{\uparrow A},\ i\in A). \tag{1}
\]
Indeed the left side is supported on \(W_A\), bounded by q\_i(y) tau\_i, and maximality of its short applies. Normalize each \(H_i^A\) by its positive trace. Taking and summing traces in (1) gives all \(d_i^A\ge0\). If \(P_A\) nonempty then \(Q_A\) nonempty.

In particular \(P_A\) admits an actual faithful quantum **TP underfill** comparator into \(Q_A\). The input restriction is TP (do not confuse this with raw TNI exact output). Add one known-state private input of mass \(d_i^A\) for every positive gap; this fills the PSD residuals exactly by trace-preparation. After common row scaling by \(t_i^A\), this is an exact faithful quantum witness from a sparse classical source to a positive target, with only private singleton input masks besides full A. If \(|A|\le3\), the existing binary and ternary sparse-source/positive-target faithful dequantization theorem gives a finite faithful classical catalyst for this completed comparison. Delete the artificial private input columns: we retain a TP per-input classical underfill of \(Q_A\) from \(P_A\). Empty \(P_A\) requires no map (empty sums); empty \(Q_A\) implies empty \(P_A\).

### Short and metric-retraction formulas

On \(V=\operatorname{ran}H\) write \(J:W\hookrightarrow V\) for the isometric inclusion. Then \(A=(J^*H^{-1}J)^{-1}>0\) and \(\operatorname{Short}_W(H)=JAJ^*\). Indeed, for \(B\ge0\), \(JBJ^*\le H\) if and only if \(H^{-1/2}JBJ^*H^{-1/2}\le I\); by the equivalence of the norm bounds for an operator and its adjoint this is equivalent to \(B\le(J^*H^{-1}J)^{-1}\). The metric retraction \(G=AJ^*H^{-1}:V\to W\) satisfies \(GJ=I\), \(GHG^*=A\), and \(G(H-JAJ^*)=0\). The ranks sum to \(\dim V\): in whitened coordinates the residual is \(I\) minus the orthogonal projection onto \(H^{-1/2}JW\). Hence \(\ker G=\operatorname{ran}(H-JAJ^*)\). Maximality also proves transitivity of shorting to nested subspaces. In general \(G\ne J^*\).

## Tight union and the inverse-state retraction

Suppose \(i\in A\), \(j\in A\cap B\), \(W_{A\cup B}\ne0\), and
\[
 d_i^A=0,\qquad d_j^B=0.
\]
Then \(d_i^{A\cup B}=0\), even if i≠j and i is not in B. This holds at any k, under arbitrary singular quantum catalysts with the stated intersection; no assumption of common support outside A∪B. It is also exactly the corresponding constraint for classical catalysts sharing common support on A∪B. The same-row closure under unions is a special case.

**Quantum proof.** Work first on \(V_j\), where \(\tau_j\) is faithful. Let \(U_B=\tau_j^{-1/2}W_B\) and \(E_B\) its orthogonal projector. The shorting identity is \(H_j^B=\tau_j^{1/2}E_B\tau_j^{1/2}\), by transposing PSD domination to the positive operator interval below I in the faithful metric. Set the generally oblique projection \(G=\tau_j^{1/2}E_B\tau_j^{-1/2}\) onto \(W_B\) along its \(\tau_j^{-1}\)-orthogonal complement.

Fix \(y\in Y_{\uparrow B}\). For each x active in j let
\[
 L_{y|x,\nu}=\sqrt{p_j(x)/q_j(y)}\,\tau_j^{-1/2}K_{y|x,\nu}\tau_j^{1/2}
\]
On \(V_j\). All these K send \(V_j\) into itself; exact return gives \(\sum_{x,\nu}LL^\dagger=I_{V_j}\). The tight mass \(d_j^B=0\) forces equality in every shorted (1) for this row and mask, hence
\[
 \sum_{x\in X_{\uparrow B},\nu} L E_B L^\dagger=E_B.
\]
Test on the range of \(E_B\), subtract from the preceding identity, and use nonnegative square norms. For x active in j but not in the B-downset, \(E_B L=0\); for x in the B-downset, \(E_B L(I-E_B)=0\). The invariance of \(W_B\) on these latter inputs also gives \((I-E_B)L E_B=0\). Thus for y in the B-downset and x active in j we have the exact operator rules
\[
 \begin{cases}
  GK=KG,&x\in X_{\uparrow B},\\
  GK=0,&x\notin X_{\uparrow B}.
 \end{cases}\tag{3}
\]
These are equations on \(V_j\), with G not assumed orthogonal in the original Hilbert metric.

Now use \(d_i^A=0\). For all \(y\in Y_{\uparrow A\cup B}\), equality of (1) in row i and mask A is
\[
 q_i(y)H_i^A=\sum_{x\in X_{\uparrow A},\nu}p_i(x)K H_i^A K^\dagger .
\]
The operators here have support within \(W_A\)⊆\(V_j\) (j belongs to A), so apply the positive congruence \(Z\mapsto GZG^\dagger\) on \(V_j\). By (3) this becomes
\[
 q_i(y)H=\sum_{x\in X_{\uparrow A\cup B},\nu}p_i(x)K H K^\dagger,
 \qquad H=G H_i^A G^\dagger\succeq0 .
\]
H is supported in \(W_B\) and is nonzero because \(H_i^A\) is faithful on \(W_A\) and G is the identity on their nonzero common intersection W\_{A∪B}. For each x in the union downset the original K are TP on \(W_B\), with only B-downset outputs there; summing over the smaller output union downset gives a trace inequality
\[
 t_i^{A\cup B}\operatorname{tr}H\le s_i^{A\cup B}\operatorname{tr}H.
\]
The reverse inequality holds from the ordinary shorted witness (1) on W\_{A∪B}. Thus the mass gap is zero. The argument specifically used the oblique metric projection in (3); replacing it by a Euclidean projection without proof would be invalid. \(\square\)

**Classical check.** In an ordinary product-return converter, any input combined-support mask contains only states that must also be active in its output combined mask. For a tight row i/A mass, all output mass of i on combined masks containing A comes from input masks containing A, since their total masses agree (multiply the physical mass by the helper's strictly positive common-A mass of row i). Likewise row j/B. For an output combined mask containing the union, any positive i-contribution must come from an input mask containing A; because j∈A, this column contributes positively to row j at that output as well. It must therefore also contain B, hence the union. All row-i union output mass comes from union inputs. Cancellation of the nonzero common-union helper mass proves the same propagation.

## Relative modular blocks of a reversible pair

Fix a pair with faithful matrices on each of finitely many flags. On each family of successful flag comparisons suppose that the two tied rows are exact with matched input/output totals. On their common active physical occurrences the channel is consequently trace preserving. If the normalized joint pair has equal relative entropy before and after the channel, equality in Petz's sufficient-channel theorem applies. Other rows need not be invariant or exact. The construction below supplies the grade intertwiners of the two tied rows; it keeps the entire block for every spectator. The positive-paper references for finite-dimensional Petz sufficiency are Release 007, §2 and §7.3.

### Intrinsic relative cocycle algebra of a faithful pair

For any two positive matrices A,B on one flag, let \(U(t)=A^{it}B^{-it}\) and \(\mathcal A=C^*(U(t):t\in\mathbb R)\). The cocycle identity
\[
 U(t+s)=U(t) B^{it}U(s)B^{-it}
\]
implies modular conjugation by \(B^{it}\) preserves \(\mathcal A\) (inverse t). In finite-dimensional Wedderburn decomposition \(\mathcal A=\oplus_r M_{d_r}\otimes I_{m_r}\), each central block projection commutes with B (continuous automorphism of finite center cannot permute it). On a block, commutator of \(\log B\) with \(M_{d_r}\otimes I\) belongs to that algebra. Subtract the normalized partial trace of \(\log B\) over its multiplicity factor, tensored with identity: the remaining operator commutes with \(M_{d_r}\otimes I\), hence has form \(I\otimes C\). Explicitly the commutator identity follows by taking partial trace of that commutator. Thus \(\log B=L_b\otimes I+I\otimes C\). Also \(\log A-\log B=\frac1i U'(0)\in\mathcal A\) (finite-dimensional closed algebra). Hence both logs separate and their exponentials factor:
\[
 A=\bigoplus_r A_r\otimes\omega_r,\qquad
 B=\bigoplus_r B_r\otimes\omega_r ,
\]
where the common positive passive density \(\omega_r\) can be normalized by shifting raw scales into both active factors. On each active irreducible matrix block, \(U_r(t)=A_r^{it}B_r^{-it}\) generates the full matrix algebra. Do not assume A,B commute.

#### Scale equivalence lemma

If two irreducible faithful pair cocycle families \(U(t),V(t)\) intertwine via a nonzero fixed linear map up to scalar phase \(e^{it\kappa}\) for all t, their active dimensions coincide and the intertwiner is scalar unitary (both modulus squares commute with their irreducible families). Moreover the phase is exactly the difference of their log trace ratios. To see this, normalize each active state's trace separately and write \(\lambda=\operatorname{tr}A/\operatorname{tr}B\), so normalized cocycle removes scalar \(e^{it\log\lambda}\). Suppose normalized irreducible cocycles related by phase and unitary. Align unitaries and absorb phase into a scalar multiple of one numerator. Then their raw cocycles equal. The identity above gives equality of conjugations by the two denominator modular groups on the generated full matrix algebra. Their quotient is scalar for each t, so their log denominators differ only by a constant identity (differentiate). Both denominators trace1 ⇒ identical. Cocycle equality then identifies the numerators up to the absorbed phase factor; both original numerator traces1 ⇒ phase zero. This proves the asserted scale and normalized-active-pair equivalence. It also shows a flag has at most one Wedderburn block of a given normalized cocycle type and raw trace ratio: two separately equivalent raw generating families would not be separated by any polynomial in the generators/adjoints, hence cannot be different central factors (equivalent copies are multiplicities within one block).

### Recoverability imposes actual block intertwiners

Restrict each comparison to common pair-active source occurrences. Since a,b deficits zero and H faithful, the instrument is TP on every such occurrence. Inputs outside have both pair coefficients zero. Target pair exact. Both joint pair matrices faithfully positive on these restricted direct-sum spaces. By Petz equality/sufficiency, the adjoint sends each output relative modular cocycle to the input cocycle (after row normalization if needed). These are unitaries. Thus every actual homogeneous Kraus intertwines them: sum of squared norms of \(U_\mathrm{out}K v-K U_\mathrm{in}v\) is zero by TP and adjoint identity. A branch from (x,c) to (y,d) has
\[
 U_d(t) K=e^{it(\ell_x-\ell'_y)} K U_c(t),\qquad
 \ell_x=\log(a_a(x,c)/a_b(x,c)),\quad
 \ell'_y=\log(b_a(y,d)/b_b(y,d)).
\]
Row normalization scalar phases cancel because same totals input/output. Same all-t relation for every comparison u.

On each flag apply the preceding cocycle decomposition to its tied pair, with central blocks r and raw ratios \(\lambda_{c,r}\). Decompose a Kraus between active factors by its passive matrix entries. Each nonzero active component is a scalar unitary intertwiner of irreducible cocycle families with required phase. By scale lemma it connects only matching normalized types and
\[
 \log\lambda_{d,s}-\log\lambda_{c,r}=\ell_x-\ell'_y.
\]
This is exact conservation of total charge \(\ell_x+\log\lambda_{c,r}=\ell'_y+\log\lambda_{d,s}\). With a fixed aligned basis for each normalized type, all permitted Kraus subblocks are \(I_{\rm active}\otimes L\). For any particular physical branch phase and source block there is at most one compatible output block, and vice versa, by uniqueness of type+ratio within flag.

Project into each block and trace out the active factor. Tied reduced states on passive block become proportional:
\[
 \widetilde H_{b,c,r}=(\operatorname{tr} B_r)\omega_r,\qquad
 \widetilde H_{a,c,r}=\lambda_{c,r}\widetilde H_{b,c,r}.
\]
Spectator \(\widetilde H_{h,c,r}\) is partial trace of its block compression, faithful positive. Its offdiagonal correlations between distinct original cocycle blocks need not vanish in the original state. They do not enter a projected output block equation: each given branch enters it from at most one compatible source block. Then partial trace of \((I\otimes L)Z(I\otimes L)^*\) equals \(L(\operatorname{Tr}_{\rm active}Z)L^*\). Actual reduced CP equations therefore survive on pair-active sources. Anchor exact, omitted pair exact, spectator underfills by positive output deficits from outside private h sources. Capacity on each passive input occurrence holds: project original TNI capacity to that block and use branch form \(I\otimes L\) with unique matching output block, giving \(\sum L^*L\le I\). TP on pair-active if original TP; no metric or oblique compression.

# Finite joint paths and partially exposed transfers

We construct a joint grading directly from products of the physical Kraus operators. The grading is finite even when the individual reversible decompositions are incompatible. The passage to a scalar auxiliary in arbitrary width uses Appendix D, not a simultaneous diagonalization or a binary-only theorem.

## Actual setup and bounded shifts

Let finite normalized P,Q have an exact quantum product-return comparison on helpers \(H_i\) with common nonzero support W=intersection\_i V\_i. Full physical source X and target Y have every row positive. For any full-source x, each actual Kraus K\_{yx,l}|W lies in W for y in Y and kills W outside Y by positivity of all original output equations. The collection on Y is TP on W. Choose one finite actual Kraus decomposition throughout.

For each selected tree edge \(e=(a_e,b_e)\), choose one context \(D_e\) witnessing reversibility in the definition of the conditional graph. It may contain rows other than the tied pair; the different \(D_e\) need not be the same. Put \(U_e=\bigcap_{i\in D_e}\operatorname{ran}H_i\), \(X_e=X_{D_e}\), and \(Y_e=Y_{D_e}\). Both tied rows have matched input/output masses on these shared physical columns, and their two-row restriction is physically reversible after row normalization. Trace preservation on \(U_e\), exactness of the two short-state output equations, and the inherited branch action follow from Appendix B (or Appendix F for raw totals). Consequently the normalized flagged pair has zero change in joint relative entropy. The relative modular argument of Appendix B gives finitely many orthogonal relative-cocycle blocks on \(U_e\), with grade the logarithm of the raw trace ratio in each block. Merge blocks of equal grade. Every actual pair-active branch into Y\_e maps the source grade-g\_e subspace into the unique grade


\[
g'_e=g_e+u_e(x)-v_e(y),\quad u_e(x)=\log\frac{p_{a_e}(x)}{p_{b_e}(x)},\quad v_e(y)=\log\frac{q_{a_e}(y)}{q_{b_e}(y)}.
\]


If no such block, branch kills that input subspace. This applies in particular on full x,y, even though W need not be reducing (or invariant) for the charge block projections. Let G\_e be the finite set of grades of the actual pair catalyst.

For real full x,y put joint vector delta(x,y)=(u\_e(x)-v\_e(y))\_e in the finite-rank additive group generated by the finitely many real physical log ratios. Take any product of actual full-W Kraus branches K\_{y\_n x\_n,l\_n}|W ... K\_{y\_1 x\_1,l\_1}|W, calling it a path. Each source label can be chosen arbitrarily; all intermediate states lie in W. Its joint cumulative shift gamma=sum delta(x\_j,y\_j). If the path is nonzero on W, its full operator product on U\_e is nonzero for each e since W lies in U\_e and all original branches preserve U\_e. By composition of grade intertwiners on U\_e every nonzero path satisfies


\[
\gamma_e\in G_e-G_e\qquad\text{for every specified edge }e.
\]


Therefore the set Gamma of shifts of all nonzero actual W paths is finite, as it is contained in the finite product of the pair-difference sets. Include the zero shift of the identity path. No assertion about physical joint grade projections or simultaneous eigenspaces is made. The group can have irrationally incommensurate coordinates; finiteness is by actual operator nonvanishing, not discretization.

## The finite path-grade lift

For each gamma in Gamma define the nonzero subspace


\[
W_\gamma=\operatorname{span}\{\operatorname{ran}(L|_W): L\text{ is an actual path of shift }\gamma\}\subseteq W.
\]


In particular W\_0=W. These subspaces may intersect, coincide, or be nonorthogonal. Use different formal flag copies for every gamma; no measurement of all pair grades on the original quantum memory needed.

For actual real x,y and every branch, by append-a-path,


\[
K^\ell_{yx} W_\gamma\ \subseteq\ W_{\gamma+\delta(x,y)}.
\]


and K annihilates \(W_\gamma\) if that latter shift not in Gamma. The restricted rectangular maps from \(W_\gamma\) to the indicated next flag are faithful actual branches with sum of K\*K=I\_(\(W_\gamma\)) over y,l for each x,gamma, since original W maps TP. Thus on the direct sum of formal copies this is a real finite grade-shift TP instrument.

For any retained original row i take C\_i=Short\_W \(H_i\) faithful on W. Its original real W output underfill is


\[
\sum_{x,\ell}p_i(x)K^\ell_{yx}C_i(K^\ell_{yx})^*\le q_i(y) C_i.
\]


Let C\_(i,gamma)=Short\_(\(W_\gamma\)) C\_i, embedded in W, faithful on \(W_\gamma\). Fix a target real y and output flag omega. For each original x the unique possible input flag for this y,omega is gamma=\(\omega-\delta(x,y)\); all branches of that x,y have that same delta. Hence its actual incoming matrix on \(W_\omega\) is


\[
A_{i,y,\omega}=\sum_{\substack{x,\ell\\\gamma=\omega-\delta(x,y)\in\Gamma}}p_i(x)K^\ell_{yx} C_{i,\gamma}(K^\ell_{yx})^*.
\]


It is bounded by the original full underfill q\_i(y) C\_i, since each embedded C\_i,gamma<=C\_i and each original x,l contribution counted at most once. Also it is supported in \(W_\omega\) by append-a-path. The maximality characterization of the short gives


\[
A_{i,y,\omega}\le q_i(y)C_{i,\omega}.\tag{1}
\]


This is an actual underfill, not just a support automaton or asymptotic path mass estimate. It works simultaneously for every retained row independently. The same faithful C\_i,gamma is used in every occurrence of that formal flag.

Each real comparison includes all the source and target occurrences of its selected total grade. Retain the actual underfills; no physical or quantum completion by invented input rows is required for the following implication transfer. Trace preservation here applies on the actual source flags.

## All required support arrows have a direct transfer certificate on these same flags

For any full-loose retained row i and any other representative j in F\_i^A, impose arrow i=>j. All graph component members have equal \(F_i\) sets, so collapse retains all cross-component obligations. No arrows needed from full-tight rows, whose final real total deficits zero.

We prove the exposure cert (T) of Appendix D on path flags, with fixed faithful states on every gamma. On each original \(V_j\)=supp \(H_j\), let G\_(j,gamma):\(V_j\)->\(W_\gamma\) be its inverse-\(H_j\)-metric retraction. It fixes \(W_\gamma\), has


\[
G_{j,\gamma}H_jG_{j,\gamma}^*=B_{j,\gamma},\qquad \ker G_{j,\gamma}=\operatorname{ran}(H_j-B_{j,\gamma}).
\]


(B embedded in \(V_j\)). For a fixed target full y and output omega define canonical real PSD debt D\_j(y,omega) using the flag underfill just constructed. Apply G\_(j,omega) congruence to the original full quantum row-j equation at this y (all physical original source columns, their actual Kraus). Subtract the real path short contributions. For any full x with compatible gamma, K \(W_\gamma\) lies in \(W_\omega\) so G\_(j,omega) fixes its images; this term cancels exactly the canonical short. Thus


\[
\begin{aligned}D_j(y,\omega)={}&\sum_{\substack{x\text{ full, compatible }\gamma\\\text{branches}}}p_j(x)G_{j,\omega}K(H_j-B_{j,\gamma})K^*G_{j,\omega}^*\\&+\sum_{\substack{\text{other }j\text{-active }x\\\text{branches}}}p_j(x)G_{j,\omega}K H_j K^*G_{j,\omega}^*.\end{aligned}\tag{1}
\]


Every term PSD. The second sum includes outside-full x and full x for which no compatible path flag gamma exists. For j-active x, any actual branch to full y maps \(V_j\) into \(V_j\) by original positivity, so the G maps well defined. This formula is exact even if \(W_\gamma\) not reducing any original charge.

Whenever a projection P on \(W_\omega\) annihilates D\_j, (1) gives termwise tested identities


\[
\begin{aligned}P G_{j,\omega}K&=P k_{\gamma\to\omega}G_{j,\gamma} &&\text{on } V_j\text{ for compatible full }x,\\P G_{j,\omega}K&=0 &&\text{on }V_j\text{ for all other }j\text{-active }x.\end{aligned}
\]


Indeed first equality holds on \(W_\gamma\) since actual K maps it into \(W_\omega\), and on the complementary metric kernel both sides zero by PSD summand with range(\(H_j\)-B). This is original metric-transfer algebra, no joint physical measurement of \(W_\gamma\).

Set D=F\_i^A, itself i-tight and containing j. Let A\_i=Short\_(\(W_D\)) \(H_i\), faithful on \(W_D\) subset \(V_j\). Its original real \(X_D\) -> \(Y_D\) i equation exact by i-tight mass. Full y is in \(Y_D\). Apply P G\_(j,omega) congruence to that equation. Every x in \(X_D\) also j-active, so all outside-full x and absent-compatible-flag full x killed by tested identities. Real compatible terms transfer through their G\_(j,gamma). Define fixed faithful matrices


\[
M_{i\Rightarrow j,\gamma}=G_{j,\gamma}A_iG_{j,\gamma}^*\quad\text{on }W_\gamma.
\]


Faithful because \(W_\gamma\) subset W subset \(W_D\), G fixes \(W_\gamma\), and A\_i positive definite on \(W_D\). These choices independent of total grade/target exposure. We get exactly


\[
q_i(y)P M_{i\Rightarrow j,\omega}P=\sum_{\substack{\text{real }x,\ell\\\gamma\text{ compatible}}}p_i(x)P k_\ell M_{i\Rightarrow j,\gamma}k_\ell^*P.\tag{2}
\]


This is the desired transfer certificate for arbitrary arrow i=>j. Its tight scope may include any number of omitted rows and need not be a tight pair. Distinct arrows can use distinct original \(W_D\) states, but common canonical B\_i,gamma fixed. No enlargement or capacity on an auxiliary complement used. No claim M globally feasible away from exposed mate.

This is stronger than single orthogonal charge quotient transfer: simultaneously unrelated conditional reversible pairs and their respective tight scopes all use the same path-flag canonical shorts, with no need consistent projections of W.

## Restoration of all rows

Collapse each connected component to a representative. For every distinct surviving implication, use the donor state supplied above by its entire tight scope; in particular a path relation carries a genuine transfer state as well. The transitive relation contains no arrow into a globally required-exact row. Apply Appendix D on the complete Cartesian occurrences, using faithful real flags and strictly positive physical coefficients on each. All old grades are valid; the strong trace-preservation clause gives a stochastic underfill at the top. On each omitted tree edge \(i\to j\), assign
\[
 J_i(z)=c_i\exp(\gamma_{ij}(z))J_j(z),
\]
with \(c_i>0\) chosen to normalize the row. At a contributing branch the ratio on \(x,z\) is the required ratio on \(y,w\) by grade conservation. Thus each omitted row is underfilled and its debt is proportional to its parent's at every target. A component shares its tight scope and lies entirely in or entirely outside the full-face tight rows. All required support implications and all pair grades therefore survive the restoration. No claim about a simultaneous measurement of the original memories is involved.

# The positive selected-grade implication theorem

This is the strengthened analytic step used for arbitrary width. The set \(E\) in this appendix denotes \(E_{\mathrm{loc}}\), not the matched physical rows in the raw experiment. Equations (1)–(4) are local to this appendix. Every real direction is compared on all Cartesian occurrences at each valid total grade; that is not a requirement that every row be filled exactly. We give the complete lexicographic induction; its strictly positive equality-case machinery is in Release 007, §§3–7. The dimension-independent scalar smoothing and all-strict-deficit lemmas are supplied in Appendix G.

## The strengthened inductive statement I(n,E)

n finite retained rows, finite strictly positive real raw physical P,Q, external grades u\_x,v\_y in a finitely generated torsion-free additive group. Finite real flag spaces W\_f with grades g\_f, common finite grade support C, fixed faithful positive states H\_(i,f), normalized summed row traces1, grade-mass probability polynomials \(h_i\). Multiple flags at same grade allowed. On every originally valid total grade T in U there are actual real per-input CP TNI maps on the full cartesian occurrences u\_x+g\_f=T, v\_y+g\_d=T, preserving grade, with requested output underfill in all rows:


\[
D_i(y,d;T)=q_i(y)H_{i,d}-\sum_{\mathrm{real}}p_i(x)K H_{i,f} K^*\ \ge0.
\]


No condition on invalid grades. Define eta\_i(T)=sum\_target tr D\_i (nonnegative output deficit) and c\_i(T)=sum\_real p\_i tr[H\_(i,f)(I-sum\_target K\*K)] (actual real unused capacity mass). Thus


\[
\text{raw target total}-\text{raw real input total}=\eta_i(T)-c_i(T).\tag{1}
\]


By faithful states and real positive coefficients, for a fixed valid sector all \(c_i\)=0 (actual TP on each real occurrence), or all \(c_i\)>0 (some actual real capacity defect). Empty sectors harmless; target-only allowed if E empty, source-only may discard.

There is a set E of globally required exact rows: their D\_i=0 in every valid sector. On the remaining rows R=[n] minus E specify a directed support-implication relation closed under transitivity (self edges omitted). No required arrow from R into E; arrows out of exact rows vacuous. For each arrow i=>j in R there are fixed faithful matrices M\_(i=>j,f) on all real flags, common across all valid sectors, supplying actual exposed-transfer certificate:


\[
q_i(y) P M_{i\Rightarrow j,d}P =\sum_{\mathrm{real}}p_i(x)P K M_{i\Rightarrow j,f}K^*P.\tag{2}
\]


whenever P an orthogonal projection annihilates original canonical D\_j(y,d;T). (In particular P=I on j-exact output.) These matrices may fail to be globally underfilled away from exposed mate; only exact (2) required. Arbitrary directed arrows can be supplied by Appendix C (exposed transfers). The graph closure condition means (2) available for all transitive arrow pairs too.

**Selected-grade implication theorem I(n,E).** common finite faithful normalized classical helper, grade support exactly C+B for one finite nonempty B, row grade polynomials exactly \(h_i\) b\_i with positive probability b\_i on exactly B. At every new valid T in U minus B (erosion), actual real grade-preserving per-input stochastic-or-substochastic maps underfill all requested output columns. E exact. At every target slot each positive i debt implies positive debt on every required mate j (so on its whole upward closure).

Two crucial strong preservation clauses:
* If original row i has D\_i=0 on every old valid sector T-b, b in B, then it is exact in the new sector T.
* If original restricted real maps TP on every such sector T-b, then new real maps TP on every real input in T.

These strong clauses are substantive in the recursive equality boundaries: no uniform exactness pattern required other than E, and no need force TP in a sector with actual real discard.

We prove by lexicographic double induction first n, then number |R| of nonrequired-exact rows. Smaller n may have any graph/E; same n induction reduces |R| strictly. n=1 use trace of actual state and trace fractions of branches on each flag, B={0}, preserving output debt zero and capacity exactly. For |R|=0 actual all rows exact real TNI, invoke arbitrary-width strictly-positive Release 007. Its exact trace convolution preserves TP on sectors made entirely of old TP slices because raw input/output row totals match after convolution and real positive TNI exact conversion saturates every source. Exactness clause trivial. We may omit empty selected families entirely with one arbitrary positive trace table and B={0}.

The input tools from the positive theorem are the ordered harmonic construction and metric isometries (Release 007, §§5.1–5.5), the finite cyclic support padding (§6), strict spectral profiles and the finite rare-label/Bernstein construction (§4, in particular Lemma 4.2 and formulas (7)–(14)). Here they are applied with the following underfill, partial-exposure, variable-exactness and true-capacity modifications. Appendix G gives the scalar residual arguments.

## One finite cyclic support padding; what is preserved

For every active subset L of size>=2 define finite signed likelihood measures F\_(u,L) of physical P,Q on each external grade u, exactly as Release 007 (31), using one active reference row and joint log-ratios; also every row signed physical mass polynomial f\_i(u)=sum\_x p\_i - sum\_y q\_i on that grade. Choose finite state-independent scalar dummy support S by the cyclic absorption construction in formula (33) of Release 007 simultaneously for all supports f\_i, F\_L, and original C, padding them into exposed Newton vertices. Give every s in S positive probability. Tensor it to actual quantum flags, keep distinct flag copies even if equal grade. Valid U0=U minus S, padded common support C0=C+S. Actual maps leave dummy labels unchanged. Exposed (2) survives directly per fixed dummy label, M multiplied by same scalar weight. Original E stays exact. Capacity slack and total canonical output deficits in padded sectors are sums of nonnegative corresponding old defects with positive weights (possibly row scaling in later passive tensors). Thus aggregate zero iff every contributing old slice zero. No assertion about invalid sectors.

We will need two standard nonneutrality consequences of this padding, with the present underfill refinements.

(i) For an exact E pair in a capacity-matched padded sector (all actual real maps TP), if some participating physical grade has F\_pi nonzero, ordered joint KL gaps strictly positive. This is the same Petz-moment Newton vertex argument of Release 007 §6. Choose generic binary Petz exponent theta with physical signed moment polynomial same support as F\_pi. Its product with positive quantum flag Petz polynomial has each exposed grade vertex nonzero. A participating nonneutral grade after padding supplies such valid old vertex via cyclic absorption. All contributing old sectors TP because padded capacity slack zero. In those old sectors the E pair exact, equal row masses; recovery from KL equality would preserve all Petz moments, contradiction at the vertex. Aggregate strict KL under positive fixed passive factors (raw row mass differences zero here), other slice gaps nonnegative. If all participating physical grades π-neutral, their raw per-grade pair masses/likelihood measures match, so real E pair exact => TP, and raw joint KL equality follows by expanding log tensor blocks (physical likelihood equality plus per-flag masses cancel), as G(n). These facts persist after further positive passive padding and tensor factors: decompose each participating grade into old grades and fix remaining labels.

(ii) Exterior local diagnostics for an exact E apex, next section, have real physical-active signed height measure delta\_T with highest nonzero coefficient positive; delta\_T=0 iff its full active likelihood-vector diagnostic signed measure zero. The latter factors as physical F\_L times positive faithful diagnostic flag measure of support exactly C, as Release 007 (32). Hence every exposed vertex for its active L has nonzero delta in valid old sector, uniformly over all rays with that active L. Padding as above ensures if a nonneutral physical grade in that L participates, some old fixed dummy slice has nonzero delta; positive highest coefficients cannot cancel when summing such slices. No extra uniform continuity of operator prefixes assumed. We prove the required diagnostic claim for inexact spectator rows next.

## Actual harmonic prefix diagnostics for exact apex, with inherited exposed-transfer certificates

Fix exterior ray beta=e\_a-sum\_(j in J) u\_j e\_j with apex a in E and all active u\_j>0 summing1; physical real source and target all rows positive. For each actual valid sector temporarily supply each true PSD deficit D\_i by a known i-private scalar input trace-preparing that matrix on that target block (one per nonzero deficit). They are mathematical aids, not necessarily allowed virtual debt masks. No a-private since a exact. All real maps remain actual TNI. Full exact active/spectator target equations now hold including these extra inputs, all outside sources inactive in apex.

The positive harmonic peak extraction of Release 007 §§5.1–5.3 extends to any number of denominator rows here as follows. In its amplified parallel-sum variational bound drop outside sources' nonnegative costs and minimize only over real full inputs. At a maximizing output kernel vector v equality forces all such outside costs zero for every interior Dirichlet inverse-integral parameter and active relative-word intertwining on each real branch, exactly G(n) Eq(21). For an outside source carrying denominator j, faithfulness gives (K\* tensor I) applied to that denominator's minimizing component zero. Write b as active anchor, T\_j=B\_j^-1 B\_b for raw output matrices. Its anchor component is


\[
v_b(r)=\left(I+\sum_{k\ne b}r_k T_k\otimes R_k\right)^{-1}(v\otimes e_{\mathrm{vac}}).
\]


If outside carries b, (K\* tensor I)v\_b=0. If it carries j!=b, its component is r\_j (T\_j tensor R\_j)v\_b, so dividing scalar r\_j and invertible R\_j (commutes with K\* factor) gives (K\* T\_j tensor I)v\_b=0. Expand near r=0; projecting auxiliary free-creation word length isolates each ordered word T\_w as in G(n) Eq(22). Thus K\* T\_w v=0 for anchor case, or K\* T\_j T\_w v=0 for nonanchor (all |w|<=d). The invariant span W\_rel generated by words of length<=d-1 is stable under every T\_j, each invertible on it (injective finite-dimensional endomorphism), hence T\_j W\_rel=W\_rel. So every denominator-active outside branch kills the entire W\_rel, not just initial kernel. For one denom this is immediate PSD equality. This proves all temporary denominator-private PSD contributions vanish on each selected prefix. Real low-height source adjoints also kill whole W\_rel by G(n) Eq(22).

Use original canonical orthogonal prefix decomposition per real flag (fixed across sectors), real selected heights process descending. Earlier matched heights saturate selected real source capacities because selected anchor equation exact from real branches only and raw faithful anchor trace sums match. Hence all remaining output branches kill all previously removed real source prefix directions; cross coherences correctly dropped. For any spectator h, selected canonical PSD deficit at each output prefix is exact projection of its original D\_h, since real lower/unselected source contributions to that output projection zero and earlier removed ones annihilated. This statement uses original D, not hypothetical reduced virtual comparison. Exact E spectators remain exact. Real selected prefix comparison TNI. If no strict head until exhaustion, all active rows exact from real input alone and preserved height; otherwise first unequal anchor height signed mass strictly positive. Source-only strict height allowed; target-only maximum impossible. Thus G(n) diagnostic height measure delta\_T (23) using only real physical occurrences and original anchor prefix traces holds, with same leading positive / all matched dichotomy.

Metric refinement of active denominators is exactly the positive selected-grade proof in Release 007 §5.4: all relative operators/normalized irreducible types, physical isometries via dual W\_f^flat N\_f^-1/2, actual TNI capacities, congruence L\_f=N\_f^1/2 V\_f^{flat\*} on each selected prefix (surjective onto abstract metric flag). For any original acquired branch between prefixes and fixed output metric flag d, unique compatible source metric flag f with \(L_d\) K=K' L\_f, otherwise zero; this is the adjoint intertwining. Hence canonical spectator states on refined real flags are L\_f P\_f H\_h P\_f\* L\_f\*, where P\_f is original prefix compression. Their actual PSD debts are likewise \(L_d\) P\_d D\_h P\_d\* \(L_d\)\*. Real active denom ratios, apex height and exact anchor equation retained. Anchor traces summed over metric flags recover original trace per prefix by Release 007 (27). All real selected occurrences exactly full Cartesian at augmented total grades with selected original total and height >=first mismatch, as Release 007 (34)-(35).

**Inherited certs:** let a spectator i=>j remain unresolved. At an exposed projection P' on a refined output metric flag, P' D\_j^new=0 implies range of P\_d\* \(L_d\)\* P' lies in kernel of original D\_j (PSD). Take orthogonal projection Pi onto that span in original W\_d. Apply actual (2) to Pi, then congruence P' \(L_d\) P\_d (which equals its product with Pi). Unselected original prefix input directions annihilated to this output; unique-source \(L_d\) K=K' L\_f gives exact new transferred equation with fixed matrices


\[
M_{i\Rightarrow j,\mathrm{new}\, f}=L_fP_f M_{i\Rightarrow j,\mathrm{old}\, f}P_f^*L_f^*.
\]


Faithful by surjectivity, same on every repeated refined flag. This argument applies both pure one-denom (L identity) and arbitrary noncommuting multi-denom refinements; no oblique trace capacity assumption. It also works with original selected suffix removal, since tested output branches annihilate all prior removed real sources as above.

For active diagnostic likelihood measure use scalar rows from anchor traces and conserved denom grades+height as Release 007 (28). If delta\_T=0, every height matched, real selected active maps exact; trace anchor on metric flags, restore every active ratio. Gives exact active scalar transport preserving full joint likelihood vector, so diagnostic signed measure zero. Conversely its height projection is delta, so equivalence. Its canonical flag measure positive support C in external grades (all prefixes/metric blocks included, independent sector). Thus polynomial factorization and Newton claim (ii) in §2 valid. Spectator transfer not used for this active argument.

## Actual lower I(r) local diagnostic and common external support

For fixed beta of §3, retain anchor b plus spectators outside {a} union J, r=n-|J|<n. Drop apex and other active denominators (restored by conserved grades). On each refined flag:
* Keep actual canonical state for retained b and every spectator already globally exact E (projected equations exact).
* If allowed spectator h requires any active denominator j (arrow h=>j), take its transferred M\_(h=>j) (choose one such j once for beta) instead of canonical state, compressed/congruenced to the refined flag. Selected active denominator D\_j annihilated on full actual prefix by §3, so transfer (2) exact there; after metric refinement still exact. Across all acquired sectors, same chosen transformed states.
* Any remaining allowed spectator's state is canonical projection. Keep its unresolved graph arrows to other remaining allowed spectators. There is no arrow into a dropped/required-exact row: arrow to old E forbidden; arrow to any active denom would have transferred; arrow to any newly transferred h would imply arrow to its active mate by transitivity, hence also transferred. Thus graph restricted on remaining satisfies no-into-E and transitivity. All their certs inherited from §3. Exact local set \(E_{\rm loc}\) consists of b, retained E, and transferred spectators. Normalize each retained row's summed flag traces separately (anchor already original total1). For flags never acquired use same canonical/transfer compressions, positive and counts as support; no equation needed there.

Give physical and refined flags augmented grades (external, beta log-height, individual active denominator log-ratios to b), exactly the positive selected-grade proof in Release 007 (34). Valid augmented set V\_beta consists of all heights H>=h\_T at every original valid external sector T, every charge coordinate, where h\_T is largest nonzero anchor signed height coefficient from §3, or -infinity if identically zero. Empty occurrence grade triples valid; source-only can discard. This set includes exactly all acquired real full Cartesian comparisons; original P/Q real rows positive. On it real TNI underfill and exposed certs as §3, exact \(E_{\rm loc}\). Apply induction I(r,\(E_{\rm loc}\)), since r<n, to this actual augmented problem. Common finite shift support B\_aug and exact augmented grade convolution for the retained rows, strong preservation clauses included. No need to align their spectator debts beforehand; this is the purpose of the lower induction.

Restore omitted active rows by Release 007 (36): multiply anchor positive label weight by exponentiated conserved denom-grade coordinate, normalize; apex by exp(height) times weighted product denom rows, normalize. On every actual grade-preserving real branch these augmented ratios equal target ratios, so exact anchor output implies exact all omitted active outputs. All target deficits in this local comparison therefore lie in unresolved allowed spectator rows. By lower induction their positive support is an upset of required graph (it omits all active/exact rows and any requiring them). For each acquired target, record its actual missing row vector as a virtual local input occurrence routed deterministically to that target. This records exact allowed-support debt vectors, not required actual outside source capacity. Real maps remain TNI. All real target columns at acquired heights now paid (real+recorded virtual debts); remaining real source capacity computed from actual real maps only. Local maps leave other virtual obligations absent. Strong lower exactness also gives zero debt on any spectator whose original canonical output debt zero in all old augmented slices used (transferred spectators always exact). In particular no global E-row debt.

Anchor's refined raw grade traces sum over metric flags to original anchor traces (Release 007 (27)). Its exact grade convolution from lower I(r) gives new signed real anchor height measure at T' identically


\[
\delta'_{T'}=\sum_{s\in B_{\mathrm{aug}}}b_b(s)\,\operatorname{shift}_{\mathrm{ht}(s)}\delta_{T'-\mathrm{ext}(s)}.\tag{3}
\]


Here common external support projection B\_beta, actual local helper external support C0+B\_beta, ext(s) and ht(s) additive; originally delta built from padded flags C0. Restoration normalization shifts all heights by one constant, harmless. For valid new T' in U0 minus B\_beta, let H\* be maximum of h\_(T'-ext(s))+ht(s) over shifts with nonzero old delta (ignore -infinity). For every height >=H\*, all old augmented sectors at every shift are in V\_beta, so actual lower maps available on their erosion. At H\*, equation (3) has strictly positive coefficient if finite: attaining shifts contribute positive first strict coefficients, all others zero there; no negative term at or above respective first mismatch. This gives true unused anchor real capacity at H\* after all acquired target columns paid, because recorded virtual debts never carry anchor and actual real maps TNI. Hence strict residual apex source score above all unacquired target labels. If every contributing old delta identically zero, all heights valid, maps pay all targets and anchor raw mass matches, all real capacities consumed (full real positivity). If source-only strict terminal, positive real reserve and no target. This is exactly the positive selected-grade proof in Release 007 (37)-(38), now with allowed recorded spectator debts not active-row debt.

For each beta we thus obtain one finite positive local helper D^beta, true actual partial real maps in every valid shifted external sector (all paid target-label columns and virtual allowed-spectator debt records), either full or strict residual score gap at beta. If original active L likelihood nonneutrality participates, §2(ii) and support/leading arguments ensure a strict nonempty reserve somewhere in that sector (at least one contributing old slice nonzero). This strictness is on finite actual scalar residual source/target tables; no dependence of quantum prefix construction on beta needs continuity. Choose neighborhoods of beta where every strict residual score gap in its finitely many occupied valid sectors persists, full slices independent of direction. Compact union of exterior simplexes for apices in E; finite centers beta\_m with smaller balls covering and closed double-radius balls in good neighborhoods as the positive selected-grade proof in Release 007 §7.2. If E empty, no centers needed.

Project each B\_aug to external support B\_m. Pad actual H\_0 by state-independent positive dummy law nu\_m on each B\_m, keep distinct copies: common actual bulk \(H_*\) has grade support C\_\*=C0+sum B\_m, valid U\_\*=U0 minus sum B\_m, grade polynomial h\_i^\*=\(h_i\) times same scalar dummy products. Pad each local D^m by all other nu\_r (unchanged on its actual maps), identical external support C\_\* positive every row on each grade. Fixed dummy-label slice arguments as G(n): local full or strict property and allowed debt supports preserved, and if a physical active-nonneutral grade participates in a valid new sector some local component strict, so union real residual strict. Actual \(H_*\) maps retain real TNI, exact original E and exposure certs per dummy copy. Denote its eta/c as before (aggregate old nonnegative defects). We have not yet forced uniform canonical exactness pattern; next construct secondary factors.

## Secondary factors for any extra exact row (same n, fewer allowed rows)

For each j in R, take selected subset U\_j of U\_\* where actual canonical \(\eta_j\)=0 (all target PSD debts for j zero), include empty/source-only sector if appropriate. For this family keep actual same real maps, same flags and external grades, modify state for every i in R with i=>j to fixed M\_(i=>j) (padded by same scalar factors), normalize its summed row traces separately. By actual full exposed identity (2) with P=I at every target, these modified rows exact on every selected sector. Keep j original canonical, also old E exact. Let E'=E union {j} union all predecessors of j in R. Remaining graph restricted on R'=R minus that closure, no arrow into E' by transitivity. Every remaining canonical state unchanged, so its PSD deficits unchanged up to scaling, and each remaining arrow's transfer cert unchanged (depends on original canonical debt of its still-unmodified mate and actual real maps). Actual maps real TNI (may be TP) independent of state choices. This is literal data I(n,E') on selected U\_j, with |R'|<|R|. Apply same-n smaller-allowed induction. If no relevant occupied selected sector, arbitrary positive trace table on same grade support suffices. Call its output R^j, common external support exactly C\_\*+B\_j, row laws positive on this full support; for modified rows their mass polys may be different from h\_i^\*, which is harmless (main W factor will preserve original h\_i^\*). Actual R^j comparator at U\_j minus B\_j pays all E', underfills remaining with required support implications and preserves extra canonical-zero rows + TP across all contributing old shifted sectors. All original implications from E' vacuous; all remaining kept, none into it. We do not require its modified states globally feasible outside U\_j.

This is how varying exactness is handled without false signed mass-Newton alignment for TNI output deficits: \(\eta_i\) not a polynomial f\_i \(h_i\) when capacity slack. Transfer may change flag traces; using such a factor as a conditional replacement while original \(h_i\) remains in an independent main factor solves that issue.

## Secondary neutral factors for pairs only among globally exact E (smaller n)

For each unordered pair pi=(i,j) both in E, select those original U\_\* sectors whose participating physical grades all have F\_pi=0 (factorwise neutral relative to C\_\*). In such sector physical per-grade pair masses equal; actual exact i,j equations imply no real capacity slack, since raw total input-output gap on i zero and \(H_i\) real positive faithful. Thus actual real maps TP there, joint pair KL equality by exact block expansion as in §2(i). Other (allowed) rows may underfill; no stationary pooled other-row exactness assumed.

Use arbitrary-incidence relative modular cocycle decomposition of the relative cocycle lemmas of Appendix B on shared flags for these exact pairs. Orthogonal Wedderburn blocks commute with both pair states, raw trace ratio lambda\_f, actual homogeneous Kraus preserves pair charge log lambda plus physical log(i/j) and maps each source block into its unique compatible destination block per physical branch (normalized pair type plus trace ratio). keep whole block spaces (or equivalently all multiplicity factors); no need assume spectator states commute with pair cocycles. Compression of each spectator's canonical state to such block gives faithful state, PSD deficit is compression of original canonical D; off-diagonal spectator components not needed because each fixed output block branch has unique compatible source block. Actual real maps on blocks TP, pair exact. Each original transfer cert for arrows among allowed rows inherits via block compression/exposure, same argument as §3 with L orthogonal projection and unique source. Sum raw traces of every retained row across blocks recovers its original per-flag trace. Pair state j block trace multiplied by lambda equals original i block trace. This is all we need; no full matrix proportionality of pair inside block required (and none asserted).

Give physical and refined flags augmented grades (old external, pair log-odds/charge). Valid V\_pi includes every secondary charge coordinate at each selected neutral external sector, exactly Cartesian occurrences; original flags not appearing in selected sectors may be assigned a scalar flag of retained row trace weights and charge log(tr \(H_i\)/tr \(H_j\)), preserving all external mass polys. E minus omitted i remains exact, allowed graph unchanged (no arrows into E); actual TNI/TP data I(n-1,E minus i) with inherited certs. Apply smaller-n induction, get common positive support C\_aug+B\_aug and exact augmented row trace convolution for all retained rows. Restore omitted i by exp(pair-charge) times retained exact j, normalize. Real outputs exact i and preserve charge. Project shift set B\_pi to external, factor R^pi positive support C\_\*+B\_pi, actual maps on any sector whose every old shifted slice was selected neutral (valid erosion). Exact external row masses for all rows follow the positive selected-grade proof in Release 007 (42): retained trace polynomials project directly, omitted multiplication by exp(charge) a multiplicative character, old projected weighted j poly equals h\_i^\* exactly, new shifted j factor weighted+normalized positive on same B\_pi. (We would only need positive common support, but exact convolution is available.) Strong extra exactness/TP clauses inherit from lower I(n-1) on refined old slices, restoration i exact. If selected family empty, arbitrary exact old positive trace table with shift0.

This neutral factor construction is needed only for pairs within E, since main sectors below have strictly positive canonical output debts on all allowed rows; in matched capacity, any factorwise-neutral pair involving an allowed row would force its raw mass matched (and canonical debt0), excluded. In capacity-strict sectors, E pairs factorwise neutral impossible (exact E row with positive real capacity slack cannot have equal raw mass). We do not invoke neutral comparison on inexact pairs.

## Tensor separation, classification after all shifts, strong preservation

Tensor all secondary factors R^j and R^pi over the finite lists, call their product \(R_{\rm all}\) with grade support A\_R=sum of their individual external supports C\_\*+B\_\*. Treat P tensor \(R_{\rm all}\), Q tensor \(R_{\rm all}\) as new **real positive** physical tables, grades adding. Keep \(H_*\) as actual main quantum helper, valid final U\_fin=U\_\* minus A\_R. For each fixed tuple of passive factor labels, its old \(H_*\) sector lies in U\_\*, so actual maps leave them unchanged. This gives real TNI/underfill, E exact and capacity/debt sums of old fixed slices with positive row multipliers.

The main helper W to be constructed will have exact external grade support C\_\* and row masses h\_i^\*. At each occupied final valid total T classify using actual canonical \(H_*\) comparison of these enlarged physical tables.

**Extra-exact case:** some j in R has aggregate eta\_j(T)=0. Use actual R^j comparator and leave W plus every other factor label unchanged. Proof of validity for every such passive label choice: write g in C\_\* for its W grade, u\_other for sum of its other secondary factor grades. Total required for R^j itself is T'=T-g-u\_other. For every s in B\_j, R^j has a positive label at grade g+s, by exact common support C\_\*+B\_j. Fix that label and all other secondary labels in the actual enlarged \(H_*\) comparison at T. Its old \(H_*\) sector is T-g-s-u\_other=T'-s, valid and j-exact since aggregate j-debt zero and all slices nonnegative. Thus T' in U\_j minus B\_j; use actual factor comparator. No identification of W's label with a particular old flag needed, only grade support. Rowwise multiplication by fixed positive passive law maintains exactness/implication/capacity. If any other row i has aggregate canonical deficit0, then all those same old slices i-exact. In the modified R^j input data, it is either required exact E' or its original canonical state unchanged with zero deficit in those slices. Induction strong clause makes i exact in R^j map. If aggregate capacity slack c=0, all old slice maps TP, remain so on modified states, so strong TP clause gives real TP in R^j map. Thus this entire case has all desired strong preservation properties.

**Neutral pair case:** otherwise all R aggregate deficits positive. If an E pair pi is factorwise neutral on every participating original physical grade at T (participation with original C\_\* and all R supports), use actual R^pi comparator, leave W and others fixed. For every s in B\_pi its positive label grade g+s exists; same validity reasoning shows old \(H_*\) external sector T'-s valid. Any original physical grade participating there also participates in final T using R^pi grade g+s, so it is pi-neutral. Thus T' in V\_pi^external minus B\_pi, and actual augmented maps valid for every secondary charge coordinate; see reconstruction in §6. Strong exactness/TP inherited by same slice argument with orthogonal refined old blocks, where every original zero D\_i remains zero. This includes any exact row by induction/restore; E always exact. If R empty base already handled. No need run main W converter in either secondary case; W merely needs positive support and exact row trace law.

**Main sectors:** all R have eta\_i(T)>0, and no E pair factorwise neutral. (If E has at most one row, no pair condition.) All E eta=0. Actual real capacity slack c\_i(T) all zero or all strictly positive. A nonempty source with no target simply discard (cannot be TP unless input empty), both empty trivial. Target-only possible only when E empty; covered below. Here use main W actual scalar construction. These are finitely many sectors. For every beta with apex in E, its active subset L is NONneutral on some participating physical grade:
* if actual strict capacity, exact apex has raw input>target, so its per-grade physical masses cannot all match; F\_L nonzero somewhere (active likelihood neutrality would match every row mass).
* if capacity matched, a positively indebted active denominator in R has raw target>real input and same conclusion;
* otherwise all active rows in E, at least two, no E pair factorwise neutral, so projection of F\_L cannot vanish on all participating grades.

Thus for every chosen center diagnostic in §4 there is at least one actual strict residual slice at every occupied main-sector relevant E direction, even after all local and secondary support shifts. Decompose participating grade into H0 support + local shifts + fixed passive labels; cyclic absorption yields an old valid nonzero vertex in one fixed slice, then positive leading convolution and other fixed dummy/secondary slices preserve strictness. This is exactly the the positive selected-grade proof in Release 007 strict-or-full union argument: any remaining target in a strict component has its own higher-score source, full components have no residual targets; if all targets paid there is still a real strict reserve in a nonzero component. Neighborhoods from §4 remain valid when multiplying by passive row laws (same additive score on source+target within that slice). This gives actual local rare-slice maps for all main sectors, common external-support families D\_\*^m on C\_\*. Different sectors may leave different virtual debts and capacities, recorded below.

## Strict ideal profiles for only the main sectors and exact E exterior directions

For main sectors choose bulk log-Euclidean central profile and Dirichlet-sandwiched exterior profile of Release 007 (7)-(11) on each actual \(H_*\) flag; all finite faithful matrices. Real-only tables (P tensor \(R_{\rm all}\),Q tensor \(R_{\rm all}\)) with formal sums of those profiles at all Cartesian occurrences. Central strict comparison needed only in capacity-matched sectors. Exterior tests needed only with apex in E (other rows will get actual near-axis virtual focal fillers). We prove their strict ideal signatures directly from actual real TNI-underfill, not a fictitious completed quantum comparison.

When real capacity matched, actual real maps TP. For each active nonvertex central subset, if it includes an allowed row in R with positive eta, then actual successful output tuple bounded by fully positive requested target, strict PSD inequality on an active row. Log-Euclidean Gibbs variation + TP DPI gives real ideal source moment <= successful output moment < requested target moment. Strictness: if successful active common support proper, unique target Gibbs optimizer faithful on the whole direct-sum target space gives strict greater value than any supported on that proper subspace, alongside monotonicity; if common support full faithful, increasing an active row by nonzero PSD strictly increases trace log-exponential. Empty common support yields zero directly. This uses same sparse-profile argument (Appendix G). If all active rows in E, real comparison exact; every ordered KL pair gap strict by §2(i) nonneutral Newton vertex with final capacity matched, so common Gibbs-optimizer equality would give Petz recovery of all active pairs, contradiction. Thus strict ideal central signs for every nonvertex. Near E vertex strict inward KL derivative established below; at R vertex raw real source mass strictly smaller than target (eta>0,c=0).

For any finite exterior direction with E apex a, actual successful apex exactly requested faithful block on every target. Every active successful denominator also faithful there: all real input row matrices and physical coefficients positive on same occurrences, finite lower domination by a positive multiple of apex input tuple, push through actual map. Append one diagnostic scalar trash output of actual unused capacity masses \(c_i\) if maps not TP, to get true TP real map to success+trash. This is only a monotone proof, not a returned trash physical assertion. Dirichlet-sandwiched DPI and block additivity imply source exterior moment >= successful moment plus positive trash contribution when \(c_i\)>0 all (strict). Successful denominators <= requested denominators, apex exact. Sandwiched trace power strictly decreases with a nonzero PSD increase of positive denominator and faithful fixed apex: negative operator power strictly order-decreases nontrivially (integral representation), congruence by faithful apex square root preserves nonzero PSD difference, trace power strict. Thus all successful exterior moments >= requested, strict if any active denominator has eta>0 (Dirichlet positive interior weights). This covers capacity-strict sectors even with no loose denominator and matched with some loose denom. If matched and all active E, exact TP and strict ordered KL at each pair by §2(i); sandwiched equality/recovery at Dirichlet endpoints gives strict in an interior neighborhood of positive measure as Release 007 (8). So every required finite exterior direction strictly favorable.

At matched E vertices, raw directed KL a||j strict for each j: if j loose, actual TP DPI then strict denominator log monotonicity with faithful apex at some target debt; if both E, strict Newton/cocycle-pair nonneutrality. Same raw row normalization cancels apex mass logs (target normalized denominator used on both sides). This is the directional derivative of log-Euclidean profile along exterior/central near vertex, uniformly strict over all normalized denominator mixtures. For strict-capacity E vertices actual raw real source mass exceeds target c\_a>0, strict already at vertex. Choose continuous positive profile on all needed exponent domains using same G(n) common scalar blend: log-Euclidean at center and sufficiently near vertices, Dirichlet outside, preserves all required signs and smooth derivatives at matched E vertices. At R vertices in matched cases real-input mass jump strict; no R exterior tests beforehand. Finitely many sectors, compact active exponent directions as in Release 007. Growth bound (11) holds uniformly as before (positive faithful flags). Real bulk exterior signs strict at every finite t in E directions; their nonnegative large-order sign and corresponding quantum rate monotonicity imply the same tail error estimates as G(n). If E empty, no exterior profiles or rare slices needed, only matched central compact; target-only gets strict central trivially. This completes ideal hypotheses independent of any actual virtual filler realization.

## Actual common rare/Bernstein main table; debt budgets with genuine TNI slack

Use common rare-slice separators/strict-profile realization of G(n) Lemma 4.2 of Release 007 and its sparse positive-target refinements, now on real-only enlarged physical tables in main sectors, on the compact union of E exterior directions (if E empty skip rare). Local D\_\*^m real maps of §7 pay whole target-label columns by their real contributions plus recorded allowed-support virtual vectors, no E debt, leave real capacities and unpaid target cells. For actual rare slice m record which source scalar fractions used; the residual real source vector at a slot is the unused state-independent fraction times original positive vector (delete zero remainder). All paid targets removed whole. Their deficits paid by fictitious outside vectors, only for budget accounting; never spend real input capacity to represent these fictitious sources. The finite rowwise virtual debts \(\ell_i\) of the eventual weighted rare slices are sums of those vectors; \(\ell_i\)=0 on E, support masks respecting original arrows. Common passive factors and row rescaling preserve these facts.

Choose finite exponent separators for the already fixed finite centers and neighborhoods as in Release 007 (good rare strict source surplus dominating bad slices and bulk target rates). Multiply each local flag row across all its grade labels by its separator exp(L v\_(m,i)) and common small rare \(\epsilon\). Because local decompositions need not have actual original flag identities, reserve main bulk raw trace **per external memory grade** g:


\[
h'_{i,g}=h_i^*(g)-\epsilon\sum_m \exp(Lv_{m,i})D^m_{i,g}>0.
\]


where local D^m\_(i,g) its aggregate raw trace grade mass (all strictly positive on same C\_\*). Scale each actual main bulk flag of external grade g by h'\_(i,g)/h\_i^\*(g), same ratio for flags sharing g. Adjust its ideal profiles by corresponding homogeneous row factors. This retains exact combined row trace polynomial h\_i^\* when adding rare labels, no matching of unrelated refined flags claimed.

All bounded exponent strict signs preserved for sufficiently small \(\epsilon\), with required matched E vertex slopes: total formal real row masses before peel exactly original (trace restoration); removal of paid targets minus real used source leaves their gap unchanged on E (virtual E debt zero). At R matched vertices original target-real source jump positive \(\eta_i\), after rare loss of budget \(\ell_i\) choose \(\epsilon\) s.t. \(\ell_i\)<\(\eta_i\)/2 in every main sector, possible finite positive eta. Thus loose vertex margins persist too. Capacity-strict E vertices positive c, unchanged. Uniform derivative perturbations O(\(\epsilon\)) near relevant matched E vertices because finite local positive tables; the compact gluing step needs no per-slice equality. At high exterior order the good rare residue's exponential score gap uniformly dominates bad rare terms and bulk row-perturbation error O(\(\epsilon\)) polynomial times exponential, by Lemma 4.2 of Release 007 tail, since local score separation strict in all main sectors for requisite centers (§7), and bulk ideal exterior gap nonnegative; \(\epsilon\) cancels between errors and rare leading scale. At least one strict source reserve even if residual targets empty in some local slices. All argument only on E directions, union finite compact; no need any loose-apex bulk spectral comparisons. Choose fixed large-order cutoff then small \(\epsilon\) in this order.

Realize adjusted ideal profiles by the finite positive Bernstein quotient (POVM trop net, positive common-degree numerator/denominator, exact row vertex normalization and uniform/C^1 approximation on fixed compact). Common denominator factor is grade-zero spectator tensored unchanged into every rare slice. Its common positive moment factor cancels, no change trace grade masses or any capacities. Growth/ratio estimates from Release 007 (11)-(14) keep unbounded exterior and tropical strict signs on actual real residual at E directions, as in Release 007. With E empty only compact central and vertex margins needed. This yields one finite actual positive main flag table W on external support C\_\* with exact row mass polynomial h\_i^\*, actual rare partial real maps, finite real scalar residual source A' (all surviving columns positive) and target B' (all surviving positive). Any new common grade-zero factors allowed, kept passive in secondary cases. Strict central nonvertex in matched sectors (near allowed vertices jump, near E vertex tested derivative), all finite exterior/KL/trop strict for E apex in all requisite cases. Formal residual central signs need only on fixed compact away from loose vertices and E vertex strip derivatives; these suffice for final completion below.

For a main sector T let \(\ell_i\) be its total actual recorded virtual rare debt, already \(\ell_i\)=0 on E, 0<=\(\ell_i\)<\(\eta_i\)/2 on R. Since trace budgets restored and paid total target row mass equals real source consumed plus actual virtual \(\ell_i\), actual \*remaining\* raw target-minus-real-input mass is exactly


\[
(\text{residual target})_i-(\text{real residual input})_i=\eta_i(T)-c_i(T)-\ell_i(T).\tag{4}
\]


No assertion this equals output deficit eta itself: true TNI slack c matters. If target residual empty, all real remaining inputs may discard (actual TNI; E paid). In matched capacity c=0, (4) with target0 and nonnegative eta-l forces real input residual empty (indeed E zero, R positive if present would contradict target empty); no real residual capacity lost. Thus strong TP preserved in that case. Otherwise proceed with nonempty positive target.

## Final virtual focal upset scalar completion, then remove all fictitious debt inputs

For each i in R, remaining allowed filler budget \(d_i\)=\(\eta_i\)-\(\ell_i\)>0 (main sector classification and small rare weight), E \(d_i\)=0. For each i in R let \(F_i\) be its directed reachability closure including i in the specified graph (all within R). Make one actual new virtual scalar physical source column on each \(F_i\) with primary at i equal \(d_i\) minus \(\epsilon_{\rm small}\) times number of other focal masks containing i, all other active coords \(\epsilon_{\rm small}\)>0. Choose sufficiently small common \(\epsilon_{\rm small}\) so all primary positive. Sum over masks gives exactly \(d_i\) in each row, all support implications respected. No virtual E inputs. This is an actual finite **scalar comparison** augmentation of residual, not a presumed operator comparison.

By (4), raw augmented real+focal source minus target totals now equal exactly c\_i(T): either all equal (actual capacity matched), or strictly positive all rows (actual capacity defect), no mixed raw sign problem. For E apex all tested strict finite exterior/KL/tropical signs stay exactly the real residual ones, because filler columns inactive on E. For any R apex i, a nested denominator must be in \(F_i\) minus i (its own focal filler has exactly \(F_i\) support). As \(\epsilon_{\rm small}\)->0, primary i coefficient bounded away zero while each such mate coefficient goes to zero, so source apex-average log(i/j) goes to +infty (other finitely many terms bounded below; tiny negative terms times log harmless). Choose \(\epsilon_{\rm small}\) so every such average exceeds every corresponding target log odds by fixed positive margin. For each mixed denominator direction average log-ratio likewise above max target, Jensen gives strict exterior moments and tropical, also in raw surplus case: source row total >=target row total, positive, so


\[
\begin{aligned}Z_{\rm source}(e_i+t\beta)&\ge S_i\exp(t\,\text{average log ratio})\\&> T_i\exp(t\,\text{maximum target score})\ \ge Z_{\rm target}(e_i+t\beta).\end{aligned}
\]


If nonnested it's infinity; if no R denominator sets possible, all tested infinite. Thus all required raw exterior/tropical strict signs simultaneously for actual augmented scalar residual.

For matched-capacity case additionally need strict central. Normalize each row by common target total. Focal fillers vanish uniformly on any central compact away from vertices as \(\epsilon_{\rm small}\)->0 (at least two weights bounded below, at most one primary). At E vertex real residual row totals match and strict directed raw KL derivative against every other row already established through §9. At R vertex real residual row mass strictly <1 by (4), \(d_i\)>0. Hence choose one fixed small pair-strip t0>0 first so at every ordered pair test (1-t0)e\_i+t0 e\_j the real residual log moment is < -t0 times normalized target relative entropy D\_target(i||j). For loose vertex use strict jump; if no real residual inputs moment0. Shrink focal overlap so these protected pair inequalities remain, as each filler contribution tends0 at the fixed nonvertex pair test. Now augmented source has exact vertex mass1; log-convexity on pair lines then across convex mixtures of other row weights gives entire near-vertex strict central signs. Target log moment >= its tangent lower bound at vertex. Compact central signs preserved by small overlaps. This is the paired residual argument, no uniform vanishing as exponent tends zero claimed. In strict-capacity case central not needed.

Apply strict scalar sufficiency with sparse-source smoothing and positive FFHT in matched case; the all-positive-deficit lemma in Appendix G in strict-capacity case (positive diagnostic discard column then same strict method). This gives finite faithful classical residual catalyst F\_T and actual converter on augmented residual to its required positive targets, TP in matched case, TNI in strict case. All virtual focal inputs exact ordinary prescribed scalar weights; no hidden hidden-state choice. Tensor every finite sector-specific F\_T identically into every main and secondary helper label as grade zero passive factors, leave them unchanged in earlier rare maps/secondary cases except use designated residual converter where needed. They don't alter grade supports, exact row trace polynomials or prior validity.

Compile actual real maps: a real slot's rare paid fraction is t in [0,1], residual source vector exactly remaining fraction 1-t times same positive row vector. The conditional residual converter is TNI; total real capacity <=t+(1-t)=1; in matched case TP so equality. If target residual empty handled above (matched all already spent). Delete all fictitious local recorded virtual inputs and final focal fillers from actual execution. Each removed output contribution has a support upset of required graph, and no E coefficient. All final helper rows positive, kernels common nonnegative, so every target scalar residual positive on a charged i is accompanied by positive mate j there (some removed contribution carried i and hence all required mates). E exact. Removed virtual contributions never consume a real source capacity, as actual real branch compilation explicitly separates them. This proves actual real TNI underfill and strong TP in main matched sectors. All R in main have nonzero original aggregate debt, so strong extra exactness clause there only E (already exact); all additional zero patterns handled by §7.

## Grade polynomial, strong clauses and well-founded conclusion

The final common helper is main W times all \(R_{\rm all}\) secondary factors and grade-zero F\_T. Main row grade polynomial exactly h\_i^\*=\(h_i\) w (w common scalar dummy probability from §§2,4). Each secondary factor has a positive probability polynomial on its finite common support C\_\*+B\_j or C\_\*+B\_pi, even if some modified row traces differ. Thus product row law exactly \(h_i\) b\_i where b\_i=w times those positive secondary row polynomials, all with same support


\[
B=S+\sum_m B_m+A_R.
\]


All probabilities positive on exact supports; grade collisions add, no cancellation. Final helper support exactly C+B. Final U\_fin=U minus B by erosion composition. No original other-real flag subset hazard; every old padded/secondary slice validity follows those supports. Grade-zero local/residual factors preserve them exactly.

If at any T in U\_fin original i exact on every T-b (b in B), then actual final canonical \(H_*\) with passive \(R_{\rm all}\) has aggregate eta\_i(T)=0 by positive old fixed-slice sum. Conversely such aggregate zero forces every corresponding old slice defect zero (all supports positive). Same for actual capacity slack. If i in E automatic; otherwise routed through some extra-exact factor where §7 strong old-slice argument preserves \*all\* extra zero rows, not just selected j. If no extra zero, neutral factor or main exact E. For all-original-TP slices, aggregate c=0; secondary factors satisfy strong TP induction as explained, main matched residual actually TP. Thus both strong preservation clauses proven. All real maps valid grade-by-grade. Inductions used lower n only in local diagnostics and neutral exact pairs, and same n strictly fewer allowed rows only in extra-exact factors. Base in §1. Hence well-founded finite proof of I(n,E) for every finite n, subject to independent validation of the new induction/rare-data extension.

# Virtual telescopes and finite probes

In this appendix the local full-cell lemma is first proved in its matched form. Finite positive helper factors are available from Appendices B–D and are extended outside their row masks by strictly positive laws. The virtual equal-total comparison built from a compatible underfill is used only to generate decision-loss probes. The actual raw experiment need not have matched totals: Appendix F restricts the construction to the correct face of losses and states precisely which masks are used.

## Auxiliary lemma: the finite tensor cone {.unnumbered}

The following proof is local to an ordinary stochastic comparison of normalized classical tables \(L\to N\), with full-positive target, and applies on any finite row set. For an arbitrary finite list of positively rescaled interior or supported boundary points on each protected leaf we need a finite tensor telescope. The conclusion concerns that list, not all points on all leaves at once.

For every input \(a\) and output \(b\), set \(f_{ba}(i)=T(b\mid a)L_i(a)/N_i(b)\). These nonnegative functions sum over \(a\) to \(1\) for each \(b\). Call \(i\sim j\) if all these functions agree at \(i,j\). Define the support preorder \(i\preceq j\) by \(\operatorname{supp}L_i\subseteq\operatorname{supp}L_j\), equivalently \(f_{ba}(i)>0\Rightarrow f_{ba}(j)>0\) for every \(a,b\). These definitions are compatible: equal profiles imply equal source supports, and on each live transition of these two rows they give \(L_i(a)/L_j(a)=N_i(b)/N_j(b)\). Thus the equal-profile classes record likelihood ratios conserved by the given \(L\to N\) comparison. Here no claim is made about an underlying physical comparison. Appendix E.3 later identifies the profile classes for the particular virtual tables, using tight physical pairs; Appendix E.4 then relates the virtual Jensen gaps to actual physical loss scores.

There is a finite target tuple b\_1,...,b\_n for which


\[
C=\operatorname{pos}\left\{\prod_{\ell=1}^n f_{b_\ell a_\ell}:\ (a_1,\ldots,a_n)\text{ ranges over input tuples}\right\}.
\]


has 1 in its relative interior in the full vector space of class-constant functions and contains a positive-on-S, zero-off-S vector for every nonempty upset \(S\) of \(\preceq\). For the span, the unital algebra generated by f consists of all class-constant functions: for each class c, multiply the normalized affine differences (f-f(c'))/(f(c)-f(c')) over other classes c', choosing one distinguishing f per c'. This interpolates its indicator. Expand finitely many such polynomials; take enough slots of each output to realize all needed monomials, padding shorter ones by 1=sum\_a f\_ba. Hence the products span every class-constant vector. Their sum is 1 with strictly positive coefficients on all nonzero generators, giving relative interior. For support, for each \(i\not\preceq j\) choose an \(L\)-input with i positive and j absent, and add a slot for any output to which T sends it with positive probability. For the product for i use its designated choices in these slots, and any choice with f\_ba(i)>0 in all other slots (possible at every output). All choices active in i are active in every row above i; every other row was excluded in a designated slot. This product has precisely support up(i). Summing over i in S realizes any upset S. Adding slots preserves the span by the padding trick.

**One-copy realization.** Form the mixed-row catalyst B with rowwise equally weighted disjoint blocks h=0,...,n-1: its h-th block is L^tensor h tensor N^tensor(n-1-h). Then L tensor B -> N tensor B. For h<n-1 move an existing N out to physical output and put L into the next block by permutation. For h=n-1 apply T^tensor n and let the other n-1 outputs occupy block zero. This gives the exactly returned one-copy auxiliary \(B\) for \(L\to N\), not by itself for an underlying physical comparison. At the terminal output b\_1,...,b\_n in block zero, the incoming probability-weighted source vectors, divided coordinatewise by this target, are precisely the products defining C. Any zero loss gap for this comparator gives Jensen equality at this output (each separate Jensen gap is nonnegative). A supporting linear form at its target must agree on all its incoming vectors by summing nonnegative slacks, hence on their positive cone. Positive outer row weights can cancel the positive target N^tensor n(b\_1,...,b\_n)/n and realize any prescribed diag(w)C for w>0. Each such test is an individually nonnegative gap for the exact \(L\to N\) comparator. \(B\) may contain sparse internal labels; it need not be faithful.

**Finite patching.** Fix all ratios within each equivalence class; the corresponding cone, allowing whole classes to vanish at the boundary, will be called a leaf. Any translate diag(w)C with positive distinguished interior point w on this leaf has a relatively open full-positive interior there. Every specified point v on the leaf with upset support S belongs to one such translate: use the cone point supported exactly on S, rescale its positive coordinates to v, and choose compatible positive coordinates on absent classes. Each translate still contains positive relative interior. For finitely many such protected points choose their translates, then link their positive interiors with finitely many more whose relative-open interiors overlap. In logarithms of one positive scale per class, C contains a fixed relative neighborhood around 1, so sufficiently fine subdivisions of straight paths suffice. All choices use only the data, not g. If the selected gaps all vanish, the linear representations on overlapping interiors are equal as functionals on the leaf. Thus one common linear functional works on all protected points of that leaf, even its selected boundary. It may differ between leaves. Do not assume a single slope across genuine likelihood grades.

## Definitions and sufficient resource

Let finite normalized P,Q have an actual exact finite quantum product-return witness \(H_i\), with nonzero common support of all k rows, and at least one physical target positive on all rows. For nonempty A subset of the rows, \(X_A\),\(Y_A\) are the sets of physical columns positive on every row of A. For i in A put d\_i(A)=Q\_i(\(Y_A\))-P\_i(\(X_A\))>=0 (true \(W_A\)-short underfill, \(W_A\)=intersection of \(H_i\) supports for i in A). Call i **A-tight** if d\_i(A)=0, otherwise A-loose. Singletons are tight by normalized row sums.

Define its maximal tight scope


\[
F_i^A=\bigcup\{B\subseteq A:\ i\in B,\ d_i(B)=0\}.
\]


The tight-union lemma of Appendix B gives d\_i(F\_i^A)=0 (including same-row unions), and j in F\_i^A implies F\_j^A subset F\_i^A. Indeed use tight sets F\_i^A at i and any j-tight B containing j, intersecting at j; their union tight at i. Thus relation i -> j meaning j in F\_i^A is a preorder. F\_i^A=A iff i A-tight. An **upset** below means a set S with F\_i^A subset S for every i in S.

Also define a graph \(G_A\) of preserved odds constraints. It has edge (i,j) whenever there is B subset A containing both, both i,j B-tight, and the two physical rows restricted to \(X_B\),\(Y_B\) (separately normalized by their equal corresponding masses) are statistically reversible (ordinary binary Blackwell-equivalent). Call these conditional reversible edges; ordinary reversible weak pairs B={i,j} are one special type. Adjacent vertices mutually imply each other in F^A, so \(F_i^A=F_j^A\). Each connected component (including singles) is either entirely A-tight or entirely A-loose by tight-union.

For every nonempty A, assume an actual finite faithful positive classical helper J^A with a real per-input stochastic underfill T\_A from the complete P\_A cells \(X_A\) to complete Q\_A cells \(Y_A\), on those A rows. I.e. Every product target cell q\_y^A receives componentwise at most its requested positive vector from real full inputs, with scalar residual r\_y>=0 (helper label included in y notation). Require:

(a) at every actual target residual positive coordinate i, its support contains F\_i^A;

(b) every real contributing input-output transition preserves each augmented i/j ratio for edges of \(G_A\): the augmented odds obey \(p_i(x)J_i^A(z)/(p_j(x)J_j^A(z))=q_i(y)J_i^A(w)/(q_j(y)J_j^A(w))\).

When \(X_A\) empty, use empty real map, full positive residual. Ratio condition vacuous. A-tight rows necessarily have zero residual everywhere by stochasticity and mass match. When i,j are A-tight and their full restricted physical pair reversible, their augmented ratio is automatically preserved by any exact finite faithful classical pair converter (ordinary binary likelihood equality after common auxiliary tensor). More generally hereditary restricted odds or explicitly preserved grade may supply (b).

**Proposition.** under these local resources there is a finite classical exact original normalized product-return comparator with at least one label positive on all k rows. Apply facewise to maximal original common quantum support faces, using disjoint outer tags, to preserve the exact literal support-intersection nerve. No general inclusion-order or faithful replacement assertion.

Tensor all J^A into one finite common strictly positive J across all rows, extending factors on unused rows by any positive laws. Actual T\_A on J acts on its designated factor, all passive factors unchanged. Residual implications and grade conservation survive positive passive multipliers. Fix all real T\_A with this same J once, before any loss probes.

## Exact virtual completion with proper residual supports, even if all A-loose

For each A let L\_A be the finite full real source product vectors p\_i(x)J\_i(z), x in \(X_A\); N\_A the full target product vectors q\_i(y)J\_i(w), y in \(Y_A\), all positive in A. Let r\_y be fixed actual T\_A scalar residual. All rows in S=supp(r\_y) are A-loose, so F\_i^A proper for i in S. By (a), F\_i^A subset S. Take the distinct maximal sets U among {F\_i^A:i in S}; they cover S and each is a proper upset. Put m\_i=number of such U containing i, and split r\_y into proper-support vectors at these masks:


\[
r_y^U(i)=\begin{cases}r_y(i)/m_i&i\in U,\\0&i\notin U.\end{cases}
\]


Because i,j connected in \(G_A\) have equal F sets, every such upset contains either both or neither and m\_i=m\_j. On every real target y, actual incoming vectors' i/j ratios equal its own by (b). Subtracting preserves that proportion in residual, including zero pair. Thus each split piece r\_y^U preserves the augmented target grade for every edge of \(G_A\) when active, with exactly active pairs or absent pairs.

Now refine each nonzero residual piece into two vectors on the same support: assign one fraction theta\_C in (0,1) for each \(G_A\) component C, distinct across the finitely many components, and its complement 1-theta\_C. This refinement breaks accidental loose equivalences below, while preserving all support upsets and grade ratios. If no residual, omit.

Let virtual L'\_A be real L\_A plus all these proper residual pieces as separate inputs. Virtual actual stochastic comparator V\_A maps real inputs by T\_A and each added piece deterministically to its designated y. Row totals match N\_A since residual sums exact and T\_A real stochastic. Normalize both virtual tables by each row's common total n\_i(A)=Q\_i(\(Y_A\))>0. This preserves converter. Every virtual input support is full or a proper F^A-upset. Every transition preserves every edge of \(G_A\) when its pair active, and both pair endpoints active or both absent on all inputs. This virtual comparator need not represent actual original physical outside inputs; its proper supports are precisely why the below formal Möbius relation gives actual tag inequalities.

For normalized nonnegative coordinatewise-monotone homogeneous concave polyhedral decision loss g on full row vectors, with g=0 on axes (the normalized Blackwell loss cone), write g\_A(v)=g(v extended by zeros). Define homogeneous interactions


\[
h_A(v_A)=\sum_{B\subseteq A}(-1)^{|A|-|B|}g_B(v_B).
\]


Then \(h_A\) vanishes identically whenever any coordinate of A missing, and g\_A(v)=sum\_(B subset A) h\_B(v\_B). h\_singletons=h\_empty=0. We do not assume \(h_A\) concave or nonnegative.

For any row weighting w>0 on A, the actual A-tag is original whole P/Q restricted rows A with common helper J, its rows scaled by w. Its loss gap is exactly


\[
\operatorname{score}_A(w)=\sum_{B\subseteq A}\Delta_{\mathrm{full}\,B}\,h_B\bigl(w_B\cdot(P_B\text{ or }Q_B)\cdot J_B\bigr),
\]


where full B uses only original physical cells \(X_B\),\(Y_B\). Equality follows Möbius and zero extension. Whenever the corresponding smaller B-tag scores on the same weights vanish, induction in cardinality gives each proper B full interaction gap zero, so score\_A=Delta\_full,A \(h_A\). We will build those lower tags backwards, including arbitrary finite passive helper labels as needed.

## Virtual comparator equivalence classes are exactly \(G_A\)

For virtual V\_A and positive target table N, let f\_yx(i)=V\_A(y|x)L'\_i(x)/N\_i(y); nonnegative, sum\_x f\_yx(i)=1 for each y,i. (Row normalization cancels here.) A pair of rows equivalent if these functions identical for all y,x. Every edge \(G_A\) gives equality by exact preserved odds on contributing vectors and paired supports, so same within connected components.

Conversely:
* One A-tight and one A-loose row differ in some virtual residual-input profile (loose has some positive residual contribution by total mass, tight none).
* Both A-loose, different \(G_A\) components: if any residual input active one but not other, profiles differ. Otherwise they co-occur in some residual piece, since each has positive total debt. Our two split copies have distinct theta for those components. Equality of both input fractions would force equal total unsplit fraction and equal theta, impossible for positive fractions. Thus cannot merge.
* Two A-tight rows with equal f profiles: every virtual residual piece inactive on both, so actual real common-helper pair converter exact, preserves every augmented pair ratio. Its input/output finite likelihood-odds measures weighted by one row coincide. Deconvolve the common strictly positive finite J pair measure: in log coordinates a nonzero signed finite difference convolved with a positive finite measure still has a nonzero smallest atom. This shows original restricted positive physical pair on \(X_A\),\(Y_A\) reversible (pool equal likelihood columns), precisely the \(G_A\) edge with B=A.

Therefore virtual f-equivalence classes are exactly the graph components. A grade leaf is the cone of vectors with fixed positive ratios inside each component (allow whole components vanish at its boundary). It has one independent scale per component. All ratios required on any lower B subset A are fixed on such a leaf because \(G_B\) subset \(G_A\). We will force \(h_A\) to be linear on any finitely demanded positive points in such leaves, with coefficients only on A-tight components.

## Finite Jensen probe mechanism on one A with lower structures known

Use the finite tensor-cone lemma at the start of this appendix on this actual virtual exact comparator V\_A:L'->N. For a finite target tuple of length m, cone C of all coordinatewise products of corresponding functions f has 1 in relative interior of full vector space of class-constant functions, and contains a vector positive exactly on every nonempty upset of virtual input support preorder. (Every actual virtual input support is such an upset.) The proof interpolates class indicators by products of distinguishing functions, pads unused output slots by sum f=1, and for each row selects slots excluding every unsupported implication; see the finite tensor-cone proof at the beginning of this appendix. Outer positive scaling diag(v) gives any compatible grade-leaf cone translate. For any finite set of desired points in one leaf, with support either full or one of those upsets, choose translates containing them, and finitely many overlapping relative positive interiors linking them. All data finite and independent of g.

We must verify these Jensen probes are enforced by actual original A-tags, not by assuming virtual inputs physically available. Use the virtual one-copy telescoping helper B\_m whose disjoint block h=0,...,m-1 has rowwise weight 1/m and product of h normalized L' copies and m-1-h normalized N copies. B\_m may be sparse (residual labels). The virtual exact converter L' times B\_m -> N times B\_m permutes identical joint vectors for h<m-1, and applies V\_A^tensor m in terminal block, output N^tensor m. For actual original P,Q, use A-tag with helper J times this finite B\_m and outer positive row weights w (include common n\_i(A) scale when matching to normalized virtual comparison). Every virtual residual input piece lacks a row of A, so \(h_A\) of that piece times any passive B\_m label is identically zero. Hence


\[
\Delta_{\rm actual\ full\, A} h_A(J\cdot B_m,w)=\Delta_{\rm virtual\, L'\to N\ with\, B_m}h_A(w).\tag{1}
\]


with the same appropriate row normalization on both sides. The raw virtual L'\_A,N\_A can equivalently be used as physical factor (same row totals), B\_m built from their normalized versions. Outer w acts on raw rows; scaling factor n\_i cancels after appropriate choice. This equation also holds with no B\_m (unit weight tag).

Suppose for every proper B subset A we already have finite protected structure: at demanded positive B-vectors, \(h_B\) is one linear functional on each \(G_B\) grade leaf with coefficients only in B-tight components (take one chosen representative scale coordinate per component); all demanded points in that leaf share the same functional. Include sufficient finite points for virtual comparator terminal source/target vectors and the weighted one-copy case. Then all proper \(h_B\) gaps in the virtual comparator (including telescope) are exactly zero. To see this at each terminal output q (positive all A), write its incoming weighted vectors z. Every z has support intersection of virtual input masks, an F^A-upset. If B subset supp z, each \(G_B\) pair grade on z agrees with q (each virtual transition preserves these ratios, and products preserve them). So protected h\_B(z\_B) uses the same leaf linear functional as q\_B. If B missing some coordinate of z, h\_B(z\_B)=0. Every B-tight representative i has B subset F\_i^A, therefore positive z\_i would imply B subset supp z, contradiction. Thus same leaf functional evaluated on partly missing z\_B is zero too. Summing against exact incoming decomposition of q, homogeneity and linearity give h\_B(q\_B)=sum h\_B(z\_B). At nonterminal telescope block the joint vectors are permuted unchanged (including row weights); no conditions needed. This proves zero lower gaps. Importantly a coefficient is allowed depend on all grades in its B-leaf, not merely within its own charged class: preserved grades coincide whenever B active, and otherwise all charged coordinates vanish.

Therefore (1) equals virtual gap of g\_A, which is nonnegative by actual finite exact virtual comparator. On zero of this gap, every individual virtual Jensen gap zero; a supporting plane at the designated positive terminal output agrees on each incoming vector and their positive cone. Outer w can realize any desired cone translate (cancel raw/normalized n\_i(A) and terminal positive N^tensor m /m). Thus actual A-tags with this sparse telescope helper, after smaller proper interaction gaps canceled, enforce exactly the finite Jensen patching lemma on g\_A. The unit A-tag (no telescope) also has nonnegative gap on earlier structure/zero set by same identity.

## Eliminate every A-loose coefficient of \(h_A\) on protected leaves

For each finitely demanded full-positive point v in A, group by its \(G_A\) leaf. In addition to these desired points, for each A-loose component C choose one nonzero virtual residual-piece support S containing it (exists since that row has positive total deficit; profiles/implications keep entire component). S is proper in A, an upset for virtual input support preorder, and an F^A-upset. On the selected leaf protect two boundary vectors with this support, identical positive within-component ratios everywhere, differing only by a small positive change of the scale of C. E.g. start by restricting v to S and double/halve all coordinates of C between the two points. Any such point is on suitable virtual cone translate. Include these finitely many points in Jensen patching and protect their lower projections as needed.

After selected A-probe gaps zero, g\_A is represented by one linear functional on this leaf at all desired points and those boundary points. The sum of proper \(h_B\) is also represented by one leaf linear functional at them: on positive B projections all \(G_B\) grades fixed, use same protected linear coefficients; when B missing, any lower B-tight representative must be absent by F^A-upset, so its coefficient contributes zero. Thus their difference \(h_A\) has one leaf linear representation at desired and boundary points. At each chosen boundary vector \(h_A\)=0 identically by definition (proper support S). Subtract the two evaluations differing only in C scale to conclude that its coefficient for C is exactly zero. Do this for every loose component. If all A-loose, all coefficients zero; if all A-tight, none to eliminate. No sign assumption on remaining tight coefficients. Their dependence on every fixed leaf ratio allowed. This establishes exactly the protected structure required inductively in §4.

## Finite backwards preparation, forward cone dominance, final full tag

All tests and lists are fixed before seeing g. Begin with desired unit full k-row tag J, its virtual one-copy exact comparator and proper \(h_B\) evaluations needed by §§2,4. For each proper mask A in descending cardinality, collect finite demands:
* desired full-positive A points (and grade leaves) arising as lower projections of bigger masks' virtual terminal source/target vectors, or their boundary perturbations;
* scaled unit A-tags needed to cancel smaller full interaction gaps of all bigger actual tags.

At A choose all those unit tags and finite telescope weight translates for each desired leaf including boundary points of §5. Record required lower positive projections for their virtual comparator terminal full g\_A gap decomposition, and for the leaf baseline values at all protected positive/boundary points. No \(h_A\) structural values from its own telescope virtual sources needed: its gap derived from proper terms only. For each actual A-tag with passive B\_m sparse, to cancel its proper B interaction gap include scaled unit B-tags on base J for every passive label positive on all B, with row weights w\_B times that label's positive B\_m row probabilities. (If not all B active the interaction vanishes.) Recursively include corresponding smaller tags. Raw K-row scaling independent g. All new demands strictly decrease support size, no circular same-level requirement. Finite masks, finite virtual comparators and cones/paths, so finite construction. Singleton/empty h terms vanish without probes.

Forward append tags by increasing cardinality. On simultaneous zero set of every preceding lower tag, their established protected \(h_B\) structure and proper-tag cancellation show all scores of current A-tags nonnegative by §4. The finite evaluation polyhedral cone dominance argument (see the finite dominance lemma in Appendix A) chooses one sufficiently small **strictly positive** multiplier of the finite sum of current scores to add to preceding nonnegative gap, preserving nonnegativity for every normalized loss and ensuring its new zero set requires preceding gap zero and every inserted score zero (take strictly below all relevant positive ray ratios). Hence §5 enforces all prepared structures for current masks simultaneously. Finite values/probe data, not a multiplier chosen per loss. Finally on pre-full-tag zero set the desired unit full tag has nonnegative gap by (1)/§4, so append with positive bounded multiplier. No need force h\_full structure; exact same virtual proper-residual split works even if every full row loose.

Each actual tag is a finite raw classical helper supported on its mask; choose disjoint outer tag labels, row-normalize all their weights once. Nonnegative concave homogeneous loss gap preserved under common positive row scaling (loss cone stable under diagonal), finite Blackwell criterion yields actual exact finite stochastic product-return comparator. Full unit tag has strictly positive common label(s), all given rows present. For original singular witness, work on its maximal original common-intersection contexts, use target-mask reduction if no full physical target, and glue exact context comparators on disjoint label sets. Produces exactly original literal nerve.

# Raw specialization and maximal-face induction

Here \(E=\{i:s_i=t_i\}\) again denotes global physical exactness. This is the unequal-total version of the normalized gluing proof of Appendix E and the reduction for a missing full physical target. In particular, a wholly surplus mask is \emph{not} a resource on which the real instrument is asserted to be trace preserving. The proof carries the face \(g(d)=0\) through every step before appending one scalar discarded target; there is no returned physical failure flag.

## Statement, exact/surplus rows, and scalar criterion

Let finite arbitrary nonnegative raw classical row tables P,Q and finite PSD density matrices \(H_i\) on a common finite-dimensional space be given. Every physical input x has actual homogeneous Kraus operators with total success capacity <=I, exact output equations


\[
\sum_{x,\nu}p_i(x)K^\nu_{yx}H_i(K^\nu_{yx})^*=q_i(y)H_i.
\]


For every i,y. Thus quantum memory returned exactly as its original state and independent of y on successful output, with arbitrary discard. Let s\_i=sum\_x p\_i(x), t\_i=sum\_y q\_i(y); trace gives s\_i>=t\_i. Let raw surplus \(d_i\)=s\_i-t\_i. Define E={i:\(d_i\)=0} and M={i:\(d_i\)>0}. For positive-input row masses these mean exact-capacity and surplus-capacity rows, respectively.

**Theorem.** There exists finite normalized classical helper J\_i(z)>=0, and one substochastic kernel T(y,w|x,z), such that P tensor J -> Q tensor J exactly, independent product return on success, and for every nonempty subset A,


\[
\bigcap_{i\in A}\operatorname{ran}H_i\ne\{0\}\quad\Longleftrightarrow\quad\exists z\ \forall i\in A,\ J_i(z)>0.
\]


This is the full literal support-intersection nerve, arbitrary finite width/dimension/rank and arbitrary physical zeros on both sides, with raw TNI (not merely normalized TP). If all \(d_i\)=0 this recovers the earlier theorem after common per-row scaling of nonzero rows. Still no general faithful replacement, support-inclusion preorder preservation, helper size bound, correlated/infinite-dimensional or approximate return.

We first prove on a row face A where the quantum helper states have a nonzero total common intersection. Only one common classical label for all its rows needed (all nonempty subsets of A then have common label). At the end use disjoint maximal original nerve faces to preserve the exact global nerve. Within such a face, omit any zero-input row s\_i=0 (then t\_i=0). After comparing the remaining rows, assign any positive normalized helper law on the full local label alphabet to each omitted row; its physical equations identically zero and it shares the full common label. If all rows omitted, any one-label helper and discard. Thus assume s\_i>0 on each row. A row with t\_i=0<s\_i is allowed: it lies in M, and no target mask need contain it.

### Finite Blackwell loss cone and scalar failure

Use the standard finite piecewise-linear decision-loss cone of nonnegative concave homogeneous coordinatewise-monotone functions g on nonnegative row vectors, normalized so g vanishes on each coordinate axis. Equivalently finite minima of nonnegative linear forms with minimum coefficient 0 on each single row. Equal-row-total finite ordinary comparison is characterized by nonnegative gap


\[
\Delta(g)=\sum_{\rm target}g(v)-\sum_{\rm source}g(v).
\]


For every such g. Ordinary general decision losses are normalized by subtracting their value on each coordinate axis times that coordinate; the residual coefficients nonnegative, linear terms cancel since row totals match. Thus this cone suffices for ordinary finite Blackwell comparison, including zero supports.

For raw source/target with row totals different, exact TNI equivalent to exact ordinary comparison after appending one trash target column of row deficits (no requirement to return the helper on trash). Given any TNI kernel, its unused probability is precisely one trash outcome. Conversely delete trash. This is only a scalar completion; no assumption that a discarded quantum branch can reset arbitrary singular state.

On the fixed face A restrict temporarily to


\[
\mathcal L_d=\{g:\ g\text{ is in the normalized loss cone and }g(d)=0\}.
\]


Because d is strictly positive on M and zero on E, monotonicity/homogeneity imply


\[
g(v)=0\quad\text{whenever }\operatorname{supp} v\subseteq M.\tag{i}
\]


Indeed v<=c d for some finite c. Thus the extra condition is stable under restriction to any subset and any positive row rescaling. If d=0 it is no restriction. If E empty every g in \(\mathcal L_d\) identically zero.

All finite evaluations of this loss cone, including the restriction g(d)=0, form an actual finite polyhedral cone, by the finite dominance argument of Appendix A: include axes and d among finitely many test vectors z\_m. A feasible list y\_m=g(z\_m)>=0 iff there exist nonnegative supporting linear forms l\_m with l\_m z\_m=y\_m and l\_m z\_k>=y\_k for every m,k, and axis values fixed zero (and y\_d=0 for restricted cone). Minimum of these forms realizes all y values. Thus projection of finite linear cone gives polyhedral evaluation cone. All values nonnegative, so finite nonnegative ray generation suffices. If p(g)>=0 on that cone, q(g)>=0 on its p=0 subset, there is sufficiently small fixed \(\epsilon\)>0 (check finitely many rays) making p+\(\epsilon\) q>=0 and making its zero set require both p=0,q=0. We use this same dominance repeatedly in restricted cone. No weight chosen depending on individual decision loss.

### Key completion lemma: only need raw common-tag gap on \(\mathcal L_d\)

Suppose finite raw helper rows K\_i(z)>=0 (each positive total k\_i, one full common label) have


\[
\Delta_K(g)=\sum_{y,z}g\bigl((q_i(y)K_i(z))_i\bigr)-\sum_{x,z}g\bigl((p_i(x)K_i(z))_i\bigr)\ge0\quad(g\in\mathcal L_d).\tag{ii}
\]


No comparison claimed yet, and K need not normalized. Consider the unrestricted finite evaluation cone on all these vectors and d. \(\Delta_K\) and g(d) linear in evaluation coordinates. By (ii) on rays g(d)=0, and finite ray ratios for g(d)>0, exists finite L>0 such that


\[
\Delta_K(g)+L g(d)\ge0\qquad\text{for every normalized loss }g.
\]


Choose L>max\_(i in M) k\_i as well. For each surplus row i add its own private helper label of raw weight L-k\_i, zero in every other row. (If M empty add none.) All added physical product vectors on these tags are single-axis, hence g=0; \(\Delta_K\) unchanged. Each new helper raw row total is now Ktot\_i=L for i in M, Ktot\_i=k\_i for i in E. Total raw deficit of P tensor K' versus Q tensor K' is exactly L d, including E zeros. Append one trash column Ld. Row totals match, above inequalities prove actual ordinary finite stochastic map to Q tensor K' plus trash. Remove trash and divide each raw helper row by Ktot\_i (same row scaling both sides), yielding exact TNI normalized helper. The original full common label remains positive in all rows. Additional singleton labels cannot create a new common face globally.

This lemma is elementary and crucial: no physical quantum failure reset, no assumed nonstrict comparison, no requirement raw input/target normalized before loss probing. In the all-surplus case E empty, choose K simply one common label; (ii) automatic by (i), completion proves arbitrary raw TNI tables with strict deficits admit common classical helper, even without quantum witness. Equivalently choose small common-label probability and use dominant state-identifying private source slots with enough mass to generate all successful targets.

## Actual TP short resources on precisely the masks meeting E

Fix common-support face A with all s\_i>0 and E nonempty. For any B subset A with B intersects E, define \(W_B\)=intersection\_(i in B) range(\(H_i\)), nonzero; \(X_B\),\(Y_B\) physical source/target columns positive on every i in B. The key is that original success instrument, though merely TNI on full memory, is exactly TP when restricted to \(W_B\) on each x in \(X_B\).

Indeed choose e in B intersects E. Original raw trace gap d\_e=0 equals sum\_x p\_e(x) tr(H\_e C\_x) with C\_x=I-sum\_(y,nu)K\*K>=0. For every p\_e(x)>0 this nonnegative term must vanish; positivity means C\_x annihilates range(H\_e), hence \(W_B\). Thus restriction to \(W_B\) at x in \(X_B\) has TP capacity. Original output positivity for every i in B implies each branch sends \(W_B\) into \(W_B\) at any y with all B rows positive, and kills \(W_B\) on every y outside \(Y_B\) (exact equation q\_i(y)\(H_i\)=0 implies K kills range(\(H_i\)) for p\_i(x)>0). This is the same invariant subspace argument as in Appendix B, but only on B meeting E.

Short original \(H_i\) to \(W_B\), denoted B\_i; faithful on \(W_B\), maximal PSD <=\(H_i\) supported there. Restricted real TP maps underfill q\_i(y) B\_i on full \(Y_B\) by positivity + maximality, so summing traces gives


\[
D_i(B)=\sum_{y\in Y_B}q_i(y)-\sum_{x\in X_B}p_i(x)\ \ge0\qquad(i\in B).
\]


If D\_i(B)=0 every full short output debt zero. Full \(X_B\) nonempty implies \(Y_B\) nonempty by real TP on \(W_B\). All-surplus subsets not required to satisfy either assertion; they can have real discard on \(W_B\) and even negative D\_i(B). Do not use them as tight scopes.

### Restricted tight union and implication scopes

For B meeting E call row i in B tight on B if D\_i(B)=0. The cross-row union lemma applies to any tight scopes B,D meeting E: if i tight B and j tight D with j in B intersect D, then i tight B union D. Its proof (the tight-union and retraction lemmas of Appendix B) uses exact B-short row i, exact D-short row j, actual PSD output equations of original \(H_j\), metric retraction to \(W_D\) which kills complementary contributions on exposed exact output, and TNI on tested \(W_D\) branches; contradiction lower bound D\_i(B union D)>=0. No TP on other original input spaces required. Here B,D and union all meet E, so all those needed real maps TP on their short common spaces and nonnegative D bounds hold. Same-row union included with j=i.

For any A' subset A meeting E, define


\[
F_i^{A'}=\bigcup\{B\subseteq A':\,i\in B,\ B\cap E\ne\varnothing,\ D_i(B)=0\}.
\]


If family nonempty, and F\_i^(A')={i} otherwise. A singleton fallback for surplus row need not be tight, and supplies no nontrivial implication. A nonempty family union itself tight by repeated union rule. For any j in F\_i^(A'), F\_j^(A') subset F\_i^(A'): if j=i trivial; if \(F_j\) fallback singleton, trivial; else both actual tight scopes sharing j and union rule. This is a transitive preorder; i A'-tight iff F\_i^(A')=A' when |A'|>=2, since A' meets E. (At singleton exact row E, D\_i=0 anyway.) No loose arrow to tight row. Every nontrivial arrow i=>j has an actual tight scope \(F_i\) meeting E; no fallback used in transfer.

Define reversible grade graph G\_(A') using edges i,j if some B subset A' meeting E has both i,j B-tight and their raw restricted physical pair \(X_B\),\(Y_B\) ordinarily reversible (equal weighted finite likelihood atoms after common row pair normalization). Both mutually imply and same F scope. Conditional pair exact short on \(W_B\) true TP, joint pair relative entropy equality via physical likelihood equivalence and exact product short return, so the cocycle grade shifts of Appendix B are valid on \(W_B\). As A' varies downward (also meets E), graph edges nested (\(G_B\) subset \(G_{A'}\)). Only such conditional grades required; do not force a reversibility edge from all-surplus subsets.

### Actual compatible-top resource via the path and implication theorems

For every A' meeting E with nonempty \(Y_{A'}\), we can therefore construct exactly the same compatible full-cell resource as the constructions in Appendices B–D:
- If \(X_{A'}\) empty use empty real map, any faithful scalar helper, fully positive residual, implications automatic.
- Else real K on \(W_{A'}\) full physical \(X_{A'}\) -> \(Y_{A'}\) actually TP as §2. All conditional reversible edges extend to their actual \(W_B\) exact TP short, so joint finite reachable path shifts \(W_\gamma\) inside \(W_{A'}\) as in Appendix C. Every nonzero real path shift belongs to finite product of individual edge spectrum-difference sets; actual real restrictions on each \(W_\gamma\) TP. Canonical short \(H_i\) on \(W_\gamma\) underfills full requested output by original equation and short maximality.
- Every required nontrivial arrow i=>j has actual tight \(F_i\) scope meeting E. The direct path-grade metric exposure identity of Appendix C uses original full \(H_j\) exact success equation (still available), subtracts compatible path-short real contributions; exposed canonical mate debt kills original complementary, absent-compatible and outside-full contributions, so transfer of exact \(F_i\) short via G\_j metric gives fixed faithful exposed-transfer cert. No global original TP used here. All required transitive arrows retained, no loose into tight.
- Collapse each conditional grade graph component to one representative, apply arbitrary-width I(n,\(E_{\rm loc}\)) with full-tight reps globally required exact and remaining transitive implications. All original path grades valid, real maps TP there, strong clause gives real classical TP. Restore omitted row weights by exponentiated conserved tree charge and row normalize, preserving all actual conditional joint grades. This is exactly the joint path and induction arguments of Appendices C–D with \(E_{\rm loc}\) distinguished from original global E. The retained real physical P,Q on \(X_{A'}\),\(Y_{A'}\) are strictly positive, raw masses allowed by Lemma I; no invocation on sparse fictitious quantum comparison.

Outcome: one finite faithful scalar helper J^(A') with real stochastic underfill of full \(X_{A'}\) to full \(Y_{A'}\); every positive residual coordinate i requires all coordinates in its F\_i^(A') scope positive. A'-tight rows exact. Every real branch preserves augmented conditional ratios for all edges of \(G_{A'}\). These are exactly hypotheses of Möbius virtual-telescope lemma on masks meeting E. All-surplus masks can be ignored, not asserted compatible.

## Full physical target face: restricted virtual-telescope gluing on \(\mathcal L_d\)

Suppose face A has at least one target column positive on all its rows. Then all submasks \(Y_B\) nonempty, so every B meeting E has actual compatible resource §2.2. Tensor these finite faithful J^B into one common positive J on A, extending unused rows by arbitrary positive laws, use designated resource factor on B and leave others unchanged. Actual real underfills retain residual support implications and grade conservation. Fix these resources once, before any loss evaluation or probe.

We reuse in Appendix E virtual-telescope/Möbius proof with the following complete accounting of the changed hypotheses. Its evaluation cone is now \(\mathcal L_d\). For each A' subset A meeting E and |A'|>=2, form L\_(A') real full source vectors P\_i(\(X_{A'}\))\(J_i\) and N\_(A') full target vectors Q\_i(\(Y_{A'}\))\(J_i\); real map TP underfill. Each positive residual row has proper \(F_i\) scope (loose), split residual at each target into its distinct maximal proper scopes \(F_i\) among active residual rows, with equal row fractions 1/m\_i over containing scopes, as in the proper-upset splitting argument of Appendix E. Equal F scope in each conditional G component ensures each split piece preserves target augmented odds on component. Further split each piece by a distinct pair of positive fractions per G component, as in Release 007. Add all these proper-support pieces as virtual inputs routed deterministically to their target. Virtual L' -> N exact TP, raw row totals match by construction, normalize each by its common total Q\_i(\(Y_{A'}\))>0. All virtual inputs have F-upset supports. A'-tight rows have no residual, loose component distinct fractions prevent false equivalences.

For any g in \(\mathcal L_d\) define g\_B(v\_B)=g(zero extension) and Möbius interactions


\[
h_B(v_B)=\sum_{C\subseteq B}(-1)^{|B|-|C|}g_C(v_C).
\]


As usual \(h_B\) vanishes if any coordinate of B absent; h\_singletons=0. **New important point:** \(h_B\) identically zero for every B subset M, by (i). Thus no structural probes, compatible top resources, tight scopes, or physical input/target gap inequalities needed on all-surplus masks. They contribute zero for every g under consideration, regardless of their real discarded capacity. For all other B (meeting E), apply the construction of Appendix E.

For row weights w>0 on A' and any positive common or sparse virtual passive factor, actual raw physical A'-tag gap sum g\_A'(Q\_i \(J_i\) ... w\_i)-sum g\_A'(P\_i \(J_i\) ... w\_i) equals sum over submasks B of their full interaction gaps Delta\_full,B \(h_B\) on those weights. This is pure Möbius expansion and pointwise zero support; no equality of raw whole physical row totals invoked. B subset M terms zero. Singleton terms zero. As signed, if all smaller ordinary tag scores on same weights vanish, inductively every proper B full interaction gap zero. Thus current whole-tag score equals full A' \(h_{A'}\) gap. For a sparse passive label missing some B, that term zero; for labels positive on B, insert required rescaled unit B tag in backward demands. No tag on all-surplus B needed.

For clarity all six structural steps of Appendix E apply in restricted cone:

1. **Exactly the conditional grade classes.** Virtual f\_yx(i)=incoming raw contribution row i divided by target row i. Equality within G components by grade-conserving real map + residual pieces paired. Tight and loose differ somewhere. Distinct loose components forced different by distinct split fractions (or different supports). Equal profiles of two A'-tight rows force exact real augmented pair ratio conservation; finite positive helper measure deconvolution yields ordinary raw restricted physical reversal, hence G edge with B=A', which meets E. This is why no omitted all-surplus edge needed. Grade leaves fixed ratios within G components.

2. **Finite Jensen probes from actual raw tags.** On a virtual exact normalized L'->N comparator use finite tensor-Jensen cone construction: products of f-profile functions span exactly component-constant vector space, 1 in relative interior, every virtual input support upset attained by some cone vector. Use virtual one-copy telescoping helper disjoint blocks of h L' copies and m-1-h N copies (normalized 1/m), actual raw A'-tag with main J and this passive factor, row-scaled by any prescribed outer w. Because every added virtual residual input missing a row of A', \(h_{A'}\) identically zero on it times every passive label. Thus actual full \(h_{A'}\) gap equals virtual \(h_{A'}\) gap with that telescope. Smaller interaction gaps canceled below, so actual tag score on preceding zero set equals virtual g\_A' gap >=0. A zero score enforces Jensen equality on all designated terminal cones, so g\_A' linear there. Finite cone translates connect any finitely demanded points on a grade leaf, as in Release 007. This argument is about exact virtual row totals, not whole raw physical totals.

3. **Cancellation of smaller interactions.** For B proper meeting E use inductively protected \(h_B\) leaf-linear coefficient on B-tight components only. Every such B-tight i satisfies B subset F\_i^(A'), because B meets E and is in restricted tight family. Therefore on any incoming virtual product vector z missing some B coordinate, all charged i absent (F-upset), so h\_B(z\_B)=0 and same leaf functional evaluates zero. If B all present, conditional grade preservation (\(G_B\) subset \(G_{A'}\)) ensures use same B leaf and common linear form, pay by actual virtual input sum q. For B subset M both actual \(h_B\) and coefficients identically zero automatically. Thus proper interactions' virtual Jensen/telescope gaps zero, including arbitrary jointly dependent leaf grades. This yields the promised equality of actual A'-tag score with virtual g\_A' gap. No use of all-surplus tight union.

4. **Kill loose coefficients by proper boundary support.** For each desired grade leaf and each A'-loose component choose one actual residual-piece support F (contains it, proper F-upset). Protect two boundary points on that support, scales differ only on that component, common within-component positive ratios. May be wholly surplus; then g/its interactions where appropriate already zero, harmless. Finite Jensen cones enforce same g\_A' leaf functional at all these boundary + desired points. Proper \(h_B\) leaf forms shared as in step3; all-surplus terms zero. Therefore \(h_{A'}\) leaf-linear there. It is identically zero on proper boundary supports; subtract two evaluations to kill each loose coefficient. Only A'-tight reps left, exactly the induction invariant.

5. **Finite backwards preparation.** Descend by submask size only through masks meeting E (all-surplus interactions zero, no demands). For each future weighted tag and virtual terminal vectors, record finite desired positive projections and scaled unit smaller tags required for score cancellation, including every active passive label. For each current desired leaf prepare finite Jensen cones/paths/boundary points; record their smaller projections/demands. All new requests strictly lower size. Finite data fixed before g. Singleton interactions zero independent of any fallback tightness.

6. **Forward polyhedral dominance, restricted to \(\mathcal L_d\).** Insert prepared tags by increasing size. On simultaneous zero set of all preceding tags, new scores nonnegative via steps2-3. Apply finite ray small-positive multiplier dominance (§1.1, with g(d)=0 included among evaluation constraints) so new combined raw gap remains nonnegative on \(\mathcal L_d\) and its zero set still enforces all inserted scores zero. Then steps2,4 give new protected h structures. Finish with one positive-weight desired unit full-A tag J; on preceding zero set its score nonnegative by same virtual comparison. Append with small positive weight. If A has only one row, simply one full J; all g axis0. The combined raw helper K uses disjoint outer tags (zero off their mask) and a positive-weight full J tag. Its raw row totals positive, at least one common label, and inequality (ii) holds for every g in \(\mathcal L_d\). No nonnegative gap claimed on unrestricted losses at this stage.

Every needed equality/capacity seam of the normalized gluing lemma of Appendix E thus persists with restricted exact-containing masks: no call to compatible resource for B subset M, no claim d\_i(B)>=0 on those discarded real sectors. Apply elementary completion §1.2 to this raw tagged K, increasing private surplus row weights and one scalar trash. Gives the desired actual exact normalized finite TNI common-letter comparator on face A. Raw physical row totals match only after this final scalar trash, not in the intermediate probe comparisons. The virtual telescope itself always compares exact equal-mass virtual tables.

## Face with no full physical target: raw restricted mask gluing

Induct on number of rows in a common-support face A (including arbitrary zero-target rows). If no nonempty target, discard all. If E empty already trivial §1.2. If full target use §3. Otherwise distinct maximal nonempty physical target masks F\_1,...,F\_t are strict proper subsets of A. Each has nonzero common quantum helper support, so by induction its raw TNI comparison on all physical symbols of the restricted rows has finite common-letter classical catalyst J^l, with exact raw success product return. Tensor them after extending each unused row positively to give one common J on A: on each F\_l run its designated factor, all others unchanged, TNI. If B a nonempty intersection of some F\_l, restrict any one such actual comparator to B. For any g in \(\mathcal L_d\) (on A), g\_B(d\_B)=0 since supported only surplus. Its exact raw B comparison, appended scalar trash d\_B after normalized J, gives ordinary loss gap


\[
\Delta_B^J(g_B)\ge-g_B(d_B)=0.
\]


This applies including B all-surplus (both sides 0 for g\_B).

A physical source mask S={i:p\_i(x)>0} meeting E must fit some target mask. Choose nonzero v in \(W_A\), and some e in S intersect E. Real original instrument at x TP on \(V_e\), hence some nonzero actual K v. For any i in S, v in V\_i and original q\_i(y)=0 would imply K\_(y,x,nu) kills V\_i. Therefore destination of nonzero K v has every i in S positive. A source mask not fitting any target can only be wholly surplus. This is where normalized global support cover fails in raw TNI, but g in \(\mathcal L_d\) ignores precisely such masks.

For intersections B define signed inclusion-exclusion multiplicities


\[
m_B=\sum_{\substack{\varnothing\ne L\subseteq\{1,\ldots,t\}\\\bigcap_{\ell\in L}F_\ell=B}}(-1)^{|L|+1}.
\]


For every observed product vector v from P tensor J or Q tensor J, if its support lies in some F\_l, signed atomic identity [v]=sum\_B m\_B[v|B] by the no-full-target argument of the main text. If its support not covered, it must be a source vector whose physical source mask not covered (otherwise its subset support would be covered); hence wholly surplus. For g in \(\mathcal L_d\), both g(v) and every g(v|B) zero. Thus for every vector, actual evaluation identity


\[
g(v)=\sum_Bm_B g(v|_B).
\]


holds on \(\mathcal L_d\), though atomic multiset identity need not hold for uncovered surplus vectors. Sum source/target to get Delta\_A^J(g)=sum\_B m\_B Delta\_B^J(g\_B).

Construct raw helper K with one full tag J and (-m\_B)\_+ copies of J restricted to B (zero off B), identical raw weights within each active tag. For g in \(\mathcal L_d\), its actual raw gap


\[
\Delta_K(g)=\sum_B(m_B)_+\,\Delta_B^J(g_B)\ge0.
\]


All raw rows positive via full common label. Apply completion §1.2: large private surplus labels plus one actual scalar trash, finite polyhedral dominance, ordinary finite exact converter then discard trash. No unsupported exact column relabeling claimed when raw source masks uncovered. This gives common-letter raw local comparator on A, completing width induction. If some row has t\_i=0<s\_i, it may lie outside all maximal target masks; still initial full J tag extends it positively, uncovered source masks all-surplus as proved, completion works unchanged.

## Assemble exact original support nerve

For every maximal nonempty face D of the original finite quantum support-intersection nerve, apply §§1-4 to restriction of P,Q,H to those rows. Restricted original CP TNI maps still exact; common \(W_D\) nonzero. Get finite normalized classical J^D on those rows with genuine common label and actual raw exact product-return TNI. Any omitted zero-input rows aspositive normalized laws locally as §1. Disjoint outer tags D: for each i choose positive conditional weight for every maximal face D containing i, weights sum1. Inner J^D rows supported only on D. Run actual local comparator conditional on outer tag D, leave tag unchanged. Every local success component exact equations, sum with positive conditional row weights to original whole Q tensor J. Per-input TNI holds tagwise. Every helper label's active support lies inside its original maximal D; at least one common label has full D, hence exactly the original literal nerve. All singleton rays present. This handles arbitrary singular quantum witness, no global faithfulness required.

**Result.** This establishes raw TNI literal-nerve replacement for all finite classical experiments and finite PSD quantum helpers, with arbitrary rowwise raw deficits and even rows absent from target entirely, by the preceding lemmas. The steps specific to unequal totals are restriction to \(\mathcal L_d\), private surplus/trash finite dominance, and observing true TP on exact-containing common short masks. It is not an inference from a nonexistent quantum reset. No arbitrary faithful or preorder result.

# Sparse scalar smoothing and positive analytic inputs

The scalar comparison used after the rare table is an exact result for finite tables under strict inequalities. Neither continuity of all orders near a sparse support boundary nor a weak-inequality exact theorem is assumed. These arguments are independent of the number of rows. We also record which analytic comparisons in Release 007 the construction uses.

## Scalar notation and sparse-to-positive smoothing

For positive scalar rows the multivariate moment is \(Z_X(\alpha)=\sum_x\prod_i X_i(x)^{\alpha_i}\), \(\sum_i\alpha_i=1\). A central order has \(\alpha_i\ge0\); at exterior apex \(a\) write \(\alpha_a=1+t,\ \alpha_j=-t\beta_j\), with \(t>0\), \(\beta_j\ge0\), \(\sum_{j\ne a}\beta_j=1\). Its tropical score is the maximum on the positive apex support of \(\sum_{j\ne a}\beta_j\log(X_a/X_j)\). On sparse data evaluate a fixed central face on the intersection of its active supports (then take its continuous extension within that face). An exterior direction with a missing active denominator on a positive apex atom has value \(+\infty\). In a nested direction all active denominator rows are positive on the apex support, so the moments and tropical scores there are ordinary finite expressions.

Let finite \(X\ge0,Y>0\) have matched positive totals in every row. Suppose the strict extended central, exterior and tropical comparisons and strict finite ordered KL endpoint comparisons established at the end of Appendix D hold. Normalize corresponding rows by their common totals. We show that a single smoothing of \(X\) retains every strict positive-table test of Farooq–Fritz–Haapasalo–Tomamichel, Theorem 19. Set \(X_i^\epsilon=(1-\epsilon)X_i+\epsilon U\) for a fixed strictly positive physical distribution \(U\). This is a \emph{single common} stochastic operation on the physical alphabet. For pairs with nested supports, the ordered relative entropy tends to its old value; for nonnested pairs it tends to infinity. A common positive directed KL margin over the target survives, since there are finitely many pairs.

On central compact subsets away from the vertices, the upper limit of the smoothed source moment along any convergent sequence of weights is at most the moment on the limiting active support: factors with positive limiting weight vanish at missing atoms, and factors of vanishing weight are at most one after normalization. The target is positive and continuous. At a vertex \(e_i\), fix small pair orders \((1-s_0)e_i+s_0e_j\). For \(j\) nested against \(i\), the derivative of the source log-moment there at \(s=0\) is \(-D(X_i\Vert X_j)\); for a missing denominator the right-hand limiting overlap is strictly less than one. Choose \(s_0>0\) (decreasing it over the finitely many pairs as needed) so that the pair strip at \(s_0\) lies strictly below \(-s_0D(Y_i\Vert Y_j)\). These finite signs survive smoothing. Log-convexity between \(s=0\) and \(s=s_0\), followed by joint convexity in the weight vector (Hölder), bounds the source on every direction from \(e_i\). The tangent-plane bound for the target log-moment is \(-s\sum_jv_jD(Y_i\Vert Y_j)\). Thus the strict central comparison holds all the way up to, but not including, the vertex. No uniform strict gap at the vertex has been assumed.

For small exterior \(t\), Jensen's inequality gives
\[
 \log Z_{X^\epsilon}(e_a+t(e_a-\beta))\ \ge\
 t\sum_{j\ne a}\beta_j D(X_a^\epsilon\Vert X_j^\epsilon).
\]
The positive target has the corresponding first-order expansion with uniform \(O(t^2)\); the KL margin covers that neighborhood. On a compact remaining order interval, restrict the source sum to the original apex support. Along any convergent sequence of \((t,\beta)\) and \(\epsilon\downarrow0\), a missing positive-weight denominator gives divergence; otherwise the liminf is at least the original extended value. Vanishing denominator weights cannot lower it, since all normalized probabilities are at most one. This yields uniform strictness on every bounded interval away from zero. For the unbounded tail apply the same liminf argument to the finite maximum of the scores over the \emph{original} positive apex support. Compactness of the probability simplex of \(\beta\)'s and the strict extended tropical tests supply a uniform positive score margin for small \(\epsilon\). Every candidate maximizing apex atom has mass bounded below independently of \(\epsilon\). The source moment is therefore at least this mass times the exponential of its maximum score times \(t\), and beats the target for all sufficiently large \(t\), with one cutoff. Choose this cutoff before finalizing the bounded-order smoothing. Finitely many apexes and faces now give one \(\epsilon>0\).

Apply the stated positive classical theorem on the resulting strictly positive normalized tables. Eventual exact tensor-power comparison gives an exact one-copy faithful finite classical catalyst by the finite telescoping construction (Remark 21 of the same paper). Precompose the common physical smoothing. Undo row normalization using the equal factors on the input and output sides. This proves exact, not just approximate, conversion of the original sparse rows.

## All-positive raw deficits

Here the row totals \(S_i,T_i\) of raw \(X\ge0,Y>0\) obey \(r_i=S_i-T_i>0\) on every row. Suppose the nested exterior moment and tropical scores of \(X\) strictly exceed those of \(Y\) as required by Appendix D. There is a classical successful TNI comparison with a finite faithful catalyst. We give the diagnostic construction before invoking the preceding matched lemma.

Let \(D_i\) be strictly positive distinct probability laws on a common finite diagnostic alphabet, for instance a fixed uniform law mixed with different point masses. Tensor both tables with \(D^{\otimes m}\), then append \emph{one} column \(r\) to the target, with no diagnostic label attached. The ensuing row totals match. At an order \(\alpha\), the sign required before the final smoothing is that of
\[
   (Z_X(\alpha)-Z_Y(\alpha))\,Z_D(\alpha)^m-
          \prod_i r_i^{\alpha_i}.
\]
It must be negative on nonvertex central orders and positive on nested exterior orders. Divide by \(\prod_i r_i^{\alpha_i}>0\), and write \(G=(Z_X-Z_Y)/\prod_i r_i^{\alpha_i}\). The true vertex value is 1. Near each central vertex at distance parameter \(s\), \(G\le1+C s\), uniformly in the direction: an apex-positive atom contributes at most its mass times \(e^{Cs}\) for all common positive denominator coordinates, and a missing positive-weight row just removes its term. Away from vertices \(G\) is bounded above. Since the diagnostic rows are pairwise distinct, strict weighted Hölder and the nonzero inward KL slopes give \(\log Z_D\le-c\,\mathrm{dist}(\alpha,\{e_i\})\) throughout the central simplex. Increasing one finite \(m\) gives the strict central inequality everywhere, including all face limits for which an active support is lost; if \(G<0\) it is automatic.

Fix an apex and one face of nested denominators. There are finitely many such faces; on their closed simplices the ratios on the original positive apex atoms are finite. Near \(t=0\) the positive difference gives \(G(0)=1\) and \(\log G\ge-Ct\) by bounded first derivatives. On intermediate compact order intervals the assumed strict moment gaps give a positive minimum. On the outer tail the strict tropical margin gives \(Z_X-Z_Y\ge Z_X/2\) for all sufficiently large \(t\), uniformly by the finite apex atoms and positive target. Consequently \(\log G\ge-C't\) over the nested directions. The diagnostic Jensen bound \(\log Z_D\ge t\sum_j\beta_jD(D_a\Vert D_j)\) has a uniformly positive slope. A larger \(m\) makes the required exterior inequality strict for \(t>0\). The endpoint derivative likewise becomes strict because \(r_a>0\); the diagnostic's tropical score is uniformly positive at each apex by the same Jensen inequality. Nonnested directions already have an infinite source term; the diagnostic has full support and cannot remove that witness. Thus the matched comparison with the one extra positive column has the full set of strict signs, endpoint tests and tropical gaps. Normalize the newly matched totals and use the preceding sparse smoothing lemma. Discard the single extra scalar output; the additional helper's return is imposed only on the retained successful outputs. This proves the all-positive-deficit assertion in arbitrary finite width. The \(n=1\) case is immediate by scalar mass balance.

## Sparse rare and Bernstein profiles

The following details spell out the finite cutoff and grade-restoration aspects of the strictly positive result when some scalar residual columns have missing denominators. They explain how the estimates are used in Appendix D rather than postulating a universal sparse \emph{quantum} converter.

Use the positive construction of Release 007, Lemma 4.2 and formulas (12)–(14). At a fixed real analytic main sector denote the ideal positive flag profiles by \(M_c\), the desired real trace budgets by \(h_{i,c}\), the exterior profile rate by \(h_{H_c}(\beta)\), and the finite actual local factors by \(D^m\). In an ordinary fixed-flag comparison the restoration budgets below are per flag; for the induction of Appendix D the same estimates are applied after pooling traces per \emph{external grade}, as proved there. The following sparse details concern these analytic estimates.

1. K = compact nested exterior directions (each apex allowed denominator subset fixed from physical occurrence supports, include zero weights). Use local strict slices from Appendix D, local §§3–4 and finite-cover dot-product separator on unit β, row multipliers \(e^{L v_{m,i}}\). For these nested β every apex-active residual column still has positive allowed denominators (source partial maps consume scalar fractions of original physical coefficients times faithful table). Score functions thus finite continuous in each allowed simplex. Target positive. Choose L so covering good scaled residual source beats all bad scaled source/target rates and the quantum bulk rate
\[
 H_{\rm bulk}(\beta)=\max\{\log E(x)+h_{H_c}(\beta),\ \log E'(y)+h_{H_d}(\beta)\}
\]
restricted to apex support on input. Finitely many positive flags, bounded scores. Own good residual gaps uniform. If any local full map, already solved; if K empty, no slices needed.
2. Give each finite local slice a small common weight and its fixed positive row multiplier \(e^{L v_{m,i}}\). Reserve the bulk trace \(h'_{i,c}=h_{i,c}-\epsilon\sum_m e^{L v_{m,i}}\sum_l D^m_{i,c}(l)>0\). Rescale the ideal bulk by \(\prod_i(h'_{i,c}/h_{i,c})^{\alpha_i}\); after actual local payments its moment difference is the sum of the bulk and actual rare residual differences. Real partial payments subtract the same mass from both sides for each row. In Appendix D use equation (4) after pooling and reserve every already booked virtual receipt.
3. Unbounded nested exterior: original ideal quantum bulk gap nonnegative/strict as in Appendix D, local §8; row rescale error bounded \(C\epsilon(1+t)^D\exp[t(H_{\rm bulk}+C\epsilon)]\) by uniform flag bound (11), finite physical atom coefficients. Same as positive lemma; physical coefficients with zeros omitted outside nested apex support. Good scaled rare source term dominates it and bad rare terms for all sufficiently large t, one cutoff independent of small ε (ε cancels), as in the proof of (12) in Release 007. Non-nested rays retain bulk missing denominator support, infinite, not part of compact analysis.
4. For tested central faces use **continuous extensions with fixed active-support intersection**. At nonvertex boundary active subset shrinks, ideal source extension ≤ actual smaller support moment (some letters dropped), so strict compact gaps from Appendix D, local §8. At a vertex with zero required deficit gap (at a matched required-exact apex), if apex lacks some other active denominator then continuous face mass strictly below target; otherwise shared face includes all its apex mass, exact zero gap and uniform strictly negative inward derivatives by raw joint finite KL on that nested support. Target positive, physical coefficients finite; M^0 smooth near vertices. Rare local residuals preserve nested row supports on that face because only scalar source fractions removed; at nested vertex their relevant row mass difference is the required actual per-slice deficit, not automatically zero when trace rows arbitrary; but the \*total formal\* gap is exactly zero there by trace-budget restoration. All derivative perturbations are O(ε) since fixed finite local weights and finite nested coefficients; common vertex zero + strict ideal derivative suffices (no individual slice zero assertion needed). For mixed central e1,e2 restricted mass underfill strict even at vertex. For exterior vertices d\_a>0 raw mass gap positive margin; zero d\_a nested derivative strict and exact total mass gap0. Thus choose ε small after fixed large-order cutoff; all tested central/compact exterior signs and required derivative slopes survive. This is the needed sparse replacement for smooth compact interior assumptions in positive Lemma 4.2 of Release 007.
5. Realize M'\_c with exact trace table as in the proof of (13)–(14) in Release 007: finite POVM nets C\_c positive with tropical h within fixed δ of quantum h, scale by h'/h. On compact exponent region up to exterior cutoff B, log(M'\_c/Z\_{C'\_c}) bounded by K0+δB+D log(1+B) via flag growth bound (11), smooth near vertices. Logistic coordinates, positive smooth extension and common-degree multivariate Bernstein quotient yield numerator positive moment tables T\_c and one common denominator S, globally ratio bounded by sample extrema and arbitrary uniform/C^1 compact approximation. Correct numerator row weights to exact vertex ratios 1 (corrections→0); actual bulk flag weights C'\_c×normalized corrected numerator preserve h' traces. Tensor common normalized denominator **unchanged into every rare slice**, factor its common moment out of comparisons. As in positive lemma, after ε and separator fixed choose B large enough that good rare surplus beats upper bound on bulk target moments (source only helps):
\[
 \exp[t(H_{\rm bulk}+O(\epsilon)+O(\max|b|))+K0+\delta B+D\log(1+B)]
\]
For every t≥B, independent of Bernstein degree, choose δ and subsequent corrections ≪ fixed separation g. Then approximate arbitrarily accurately on fixed compact B to preserve all signs/vertex slopes, including sparse face extensions (finite occurrence sums and uniform derivatives on nested faces). Strict tropical actual residual similarly preserved by separator and common numerator/denominator exponent supports. If K empty only compact central approximation needed; outside all extended exterior infinite by actual positive bulk support.
6. The disjoint bulk and rare labels are positive and have the prescribed total trace on each specified external grade. Keep the Bernstein denominator passive in each rare map. After the real partial payments the main scalar source may be sparse; the remaining target is strictly positive, and the true raw deficits are those computed in Appendix D. Only the matched strict or all-positive-deficit scalar lemmas stated above are used. No quantum witness is assumed for the scalar residue.

## The positive predecessor and finite rigidity

The public v1.1 of Release 007 (the same mathematical manuscript as v1.0) provides the following accessible earlier ingredients. Theorem 3 is the strictly positive selected-grade equality comparison, used when the allowed-debt set of Appendix D is empty. Section 3 gives simultaneous binary interpolation on finite incidences. Section 4.1, formulas (7)–(11), gives the positive log-Euclidean and Dirichlet–sandwiched profiles, their endpoint derivatives and tail bound; §4.3, Lemma 4.2 and formulas (12)–(14), gives the finite rare-label/Bernstein realization. Sections 5.1–5.5 give the auxiliary harmonic mean, ordered relative words, prefix decomposition, metric isometric flags and the diagnostic measure. Sections 6.1–6.3 give finite cyclic support padding and the validity of the required eroded sectors. Sections 7.1–7.4 establish their selected-grade exact assembly. We do not apply the positive theorem directly to missing real physical entries; those entries have been treated by masks before Appendix D. These precise public citations replace any need to consult a private proof or research record.

For completeness the following finite likelihood rigidity argument explains one way exact moment ties can be recognized on a positive faithful pair or tuple. It does not convert a weak inequality into a sparse exact conversion.

Let P,Q have finite strictly positive physical rows on a set of hypotheses J, and let a finite faithful quantum catalyst U\_i admit exact product conversion P→Q. For an exponent α with all entries on J nonzero, sum 1, either (i) all α\_i>0, or (ii) one positive α\_a>1 and all others negative, let
\[
Z_P(\alpha)=\sum_x\prod_i p_i(x)^{\alpha_i}.
\]
If Z\_P(α)=Z\_Q(α), then P and Q restricted to J are **ordinary Blackwell equivalent**. The same holds for a pair i,j with an ordered KL equality. No assumption on the number of states or catalyst dimension.

Proof: repeat the exact channel n times with a single reused catalyst, producing Q\_i^n tensor U\_i exactly from P\_i^n tensor U\_i. Let G(v)=prod\_i v\_i^α\_i. In the central case define m as the minimum over finite POVMs of sum\_b G((tr U\_i M\_b)\_i); in the exterior case its maximum. Faithfulness makes every nonzero effect have positive expectations \(v_i\). The function \(G(v)=\prod_i v_i^{\alpha_i}\) is homogeneous of degree one, concave (all positive exponents of sum one) in the central case, and convex (one positive exponent, the others negative) in the exterior case. Spectrally refine each POVM effect into positive rank-one effects. Superadditivity for concave homogeneous \(G\) makes this refinement weakly decrease the sum for the minimum; subadditivity for convex homogeneous \(G\) makes it weakly increase the sum for the maximum. Thus it is enough to optimize rank-one POVMs.

Write \(D\) for the helper Hilbert-space dimension and \(\mathcal P\) for its compact set of trace-one rank-one projectors. For \(\Pi\in\mathcal P\) define \(c(\Pi)=G((\operatorname{tr}U_i\Pi)_i)\). Faithfulness bounds each \(\operatorname{tr}U_i\Pi\) between fixed positive and finite constants, so \(c\) is continuous and bounded above and away from zero. A rank-one POVM consists of effects \(E_b=t_b\Pi_b\), with \(t_b>0\) and \(\sum_b t_b\Pi_b=I\). Taking traces gives \(\sum_b t_b=D\). The numbers \(w_b=\operatorname{tr}E_b/D=t_b/D\) therefore are probability weights with barycenter \(\sum_b w_b\Pi_b=I/D\), and homogeneity gives the total cost \(D\sum_b w_bc(\Pi_b)\).

The convex hull of \(\{(\Pi,c(\Pi)):\Pi\in\mathcal P\}\) is compact: it is a convex hull of a compact set in a finite-dimensional real space, and Carathéodory's theorem permits a bounded number of points (at most \(D^2+1\) in the trace-one affine space with the cost coordinate). Its nonempty fiber with matrix coordinate \(I/D\) is compact. Both extrema of its cost coordinate are attained and are positive and finite. Expressing an optimizing point as a finite convex combination gives the finite POVM \(E_b=Dw_b\Pi_b\) after omitting zero weights. This proves the attaining-POVM assertion in each case. The same compactness argument applies to any continuous homogeneous convex cost on the faithful effect vectors when maximizing measured divergence: rank-one refinement is nondecreasing and no strict positivity of that divergence is needed.

Take a maximizing/minimizing output POVM M\_b and pull it back through the n-fold channel, resolving the input physical word x. For each x,y,b write E\_{x,y,b} for the corresponding positive effect on U, and w\_i(x,y,b)=P\_i^n(x) tr(U\_i E\_{x,y,b}). Its sum over x is Q\_i^n(y) t\_i(b) where t\_i(b)=tr(U\_i M\_b); for each x the E effects over y,b sum to I. Every nonzero effect has strictly positive entries under all i because U\_i faithful.

Hölder (central G superadditive) or generalized reverse Hölder (exterior G subadditive) in the x-sum, followed by the optimum measurement bound at each x, puts the refined total cost between Z\_P(α)^n m and Z\_Q(α)^n m. Since they are equal, both inequalities are tight termwise. At each nonzero coarse record (y,b), equality in the relevant Hölder formula says all nonzero vectors w(x,y,b) are proportional to their sum. To verify this directly normalize each coordinate's x-profile to sum 1: for the central monomial strict weighted Hölder has equality iff all profiles agree; for the one-positive exterior monomial generalized Hölder likewise forces equal positive and denominator profiles when all its stated exponent weights are nonzero. Thus if r is any anchor state, for every nonzero subrecord
\[
\log\frac{P_i^n(x)}{P_r^n(x)}+\log\frac{\tr U_i E_{x,y,b}}{\tr U_r E_{x,y,b}}
=\log\frac{Q_i^n(y)}{Q_r^n(y)}+\log\frac{t_i(b)}{t_r(b)}.
\]
The catalyst log likelihood ratios are bounded uniformly over all nonzero effects (finite faithful states are comparable in PSD order). Hence the two physical log-likelihood vectors differ by at most a constant independent of n and the subrecord.

Define a joint law of x,y,b proportional to G(w(x,y,b)), with denominator Z\_P(α)^n m. Its x marginal is exactly prod\_i P\_i^n(x)^α\_i / Z\_P(α)^n: equality in the optimum-measurement bound at each x is forced by the total equality and positive physical probabilities. Its y marginal is the corresponding α-tilted Q-product law by equality in Hölder at the coarse records. We therefore have an actual coupling of two independent-copy tilted likelihood distributions whose aggregate likelihood vectors differ by a bounded amount. For every real vector θ on J minus anchor r, their exponential moments of θ·log likelihood differ by at most a fixed exp(C||θ||\_1) factor, independent of n. Those moments equal
\[
\left[\frac{Z_P(\alpha+\sum_{i\ne r}\theta_i(e_i-e_r))}{Z_P(\alpha)}\right]^n
\]
and the analogous Q expression. Taking nth roots forces equality of Z at every real exponent vector of sum 1, not merely the original equality exponent. In particular the finite likelihood-vector measures with weights p\_r(x) and q\_r(y) have identical exponential moments and hence coincide (restrict to a generic linear functional separating the finitely many atom positions and use uniqueness of a finite exponential polynomial). Splitting/merging equal likelihood rays gives ordinary Blackwell equivalence.

For an ordered KL equality use the maximum measured classical KL of U\_i vs U\_j, attained on a finite POVM by the same faithfulness/convexity argument for v\_i log(v\_i/v\_j). Equality in log-sum at coarse records forces proportional likelihood ratios exactly as above. Couple with weights w\_i(x,y,b) (without an additional geometric mean); its x and y marginals are P\_i^n and Q\_i^n. The same bounded-difference exponential moment argument proves pairwise ordinary equivalence. QED.

The source of each external positive-comparison assertion and the scope of the independent internal tests are distinct: the above proofs invoke the precise public mathematical statements, not the outcome of a finite script.
