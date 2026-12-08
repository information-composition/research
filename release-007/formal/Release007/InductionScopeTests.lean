import Release007.InductionHeadline
/-! Two scope checks for readers. Unrestricted classical helpers can trivially encode the
hidden hypothesis in mutually disjoint supports, but faithful helpers emphatically cannot.
The tests use an actual exact stochastic construction and a finite likelihood-ratio
obstruction, not floating-point examples and not the large-sample theorem. -/
noncomputable section
open scoped BigOperators
namespace Release007.ScopeTests
variable {I X Y A:Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype A] [DecidableEq I]

def revealRow (i a:I):ℝ:=if a=i then 1 else 0
def revealKernel (Q:Table I Y) (z:X×I) (w:Y×I):ℝ:=if z.2=w.2 then Q z.2 w.1 else 0

/-- If we impose no restriction on the helper's supports it can simply reveal the hidden state. -/
theorem hidden_label (P:Table I X) (Q:Table I Y) (np:Normalized P) (nq:Normalized Q) (hq:Nonnegative Q):
    ClassicalWitness P Q revealRow (revealKernel Q) ∧ Stochastic (revealKernel (X:=X) Q):=by
  classical
  have st:Stochastic (revealKernel (X:=X) Q):=by
    constructor
    · intro z w;unfold revealKernel;split
      · exact hq _ _
      · exact le_rfl
    · rintro ⟨x,a⟩;rw [Fintype.sum_prod_type];simpa [revealKernel] using nq a
  refine ⟨⟨?_,?_,sto_substo st,?_⟩,st⟩
  · intro i a;unfold revealRow;split <;> norm_num
  · intro i;simp [revealRow]
  · intro i w;rcases w with ⟨y,b⟩;rw [Fintype.sum_prod_type]
    have inner(x:X):(∑a,product P revealRow i (x,a)*revealKernel Q (x,a) (y,b))=
        P i x*(if i=b then Q i y else 0):=by
      rw [Finset.sum_eq_single i]
      · simp [product,revealRow,revealKernel]
      · intro j _ ne;simp [product,revealRow,ne]
      · simp
    simp_rw [inner]
    rw [←Finset.sum_mul,np,one_mul]
    by_cases e:i=b
    · subst b;simp [product,revealRow]
    · simp [product,revealRow,e,Ne.symm e]

/-- Equal physical source rows can never be separated by an exact faithful classical helper.
The maximum finite likelihood ratio is taken at an *actual* letter. -/
theorem equal_rows_faithful {P:Table I X} {Q:Table I Y} {R:Table I A} {K:(X×A)→(Y×A)→ℝ}
    [Nonempty A] (nn:Nonnegative P) (hr:Positive R) (w:ClassicalWitness P Q R K) (i j:I)
    (same:P i=P j):Q i=Q j:=by
  classical
  have order(u v:I)(eq:P u=P v)(y:Y):Q u y≤Q v y:=by
    let f(a:A):ℝ:=R u a/R v a
    obtain ⟨a,_,ma⟩:=Finset.exists_max_image (Finset.univ:Finset A) f Finset.univ_nonempty
    have ri(k:A):R u k≤f a*R v k:=(div_le_iff₀ (hr v k)).mp (ma k (Finset.mem_univ _))
    have mult(z:X×A):product P R u z≤f a*product P R v z:=by
      change P u z.1*R u z.2≤f a*(P v z.1*R v z.2)
      rw [eq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ri _) (nn _ _)
    have e:f a*R v a=R u a:=div_mul_cancel₀ _ (hr v a).ne'
    apply (mul_le_mul_iff_left₀ (hr u a)).mp
    calc
      Q u y*R u a=∑z,product P R u z*K z (y,a):=(w.exactReturn u (y,a)).symm
      _ ≤ ∑z,f a*(product P R v z*K z (y,a)):=by
        apply Finset.sum_le_sum;intro z _;rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (mult _) (w.capacity.1 _ _)
      _ = f a*(Q v y*R v a):=by rw [←Finset.mul_sum,w.exactReturn];rfl
      _ = Q v y*R u a:=by rw [mul_left_comm,e]
  funext y;exact le_antisymm (order i j same y) (order j i same.symm y)

/-- A nonzero shared support is thus a genuine constraint, not merely cosmetic:
a normalized TP quantum witness with it cannot separate identical physical input rows. -/
theorem common_support_test {k m n d r:ℕ} (hk:0<k) (hm:0<m) (hn:0<n) (hd:0<d)
    {P:Table (Fin k) (Fin m)} {Q:Table (Fin k) (Fin n)} (τ:Fin k→Operator (Fin d))
    (K:Kraus (Fin m) (Fin n) (Fin r) (Fin d))
    (hp:Positive P) (hq:Positive Q) (np:Normalized P) (nq:Normalized Q) (den:∀i,Density (τ i))
    (tp:TP K) (ret:ProductReturn P Q τ K) (common:∃u:Fin d→ℂ,u≠0∧∀i,u∈operatorSupport (τ i))
    (i j:Fin k) (same:P i=P j):Q i=Q j:=by
  obtain ⟨a,ap,R,C,w,pr,_⟩:=(singular_quantum_catalysis k m n d r hk hm hn hd P Q τ K hp hq np nq den tp ret).2 common
  letI:NeZero a:=⟨by omega⟩
  exact equal_rows_faithful (fun i x=>(hp i x).le) pr w i j same

/-- A one-observation input vs a coin with opposite biases. Both tables are strictly
positive and normalized. The state-revealing helper succeeds; no faithful helper can. -/
def blindInput : Table (Fin 2) (Fin 1):=fun _ _=>1
def oppositeCoins : Table (Fin 2) (Fin 2):=fun i y=>if y=i then 3/4 else 1/4

theorem state_revelation_fixture :
    Positive blindInput ∧ Positive oppositeCoins ∧ Normalized blindInput ∧ Normalized oppositeCoins ∧
    (ClassicalWitness blindInput oppositeCoins revealRow (revealKernel oppositeCoins) ∧
       Stochastic (revealKernel (X:=Fin 1) oppositeCoins)) ∧ ¬FaithfulReplacement blindInput oppositeCoins:=by
  have bp:Positive blindInput:=by intro _ _;norm_num [blindInput]
  have qp:Positive oppositeCoins:=by intro i y;unfold oppositeCoins;split <;> norm_num
  have bn:Normalized blindInput:=by intro i;simp [blindInput]
  have qn:Normalized oppositeCoins:=by intro i;fin_cases i <;> norm_num [oppositeCoins,Fin.sum_univ_two]
  refine ⟨bp,qp,bn,qn,hidden_label _ _ bn qn (fun i y=>(qp i y).le),?_⟩
  rintro ⟨a,ap,R,K,w,pr,_⟩
  letI:NeZero a:=⟨by omega⟩
  have eq:=equal_rows_faithful (fun i x=>(bp i x).le) pr w 0 1 rfl
  have h:=congrFun eq 0
  norm_num [oppositeCoins] at h

end Release007.ScopeTests
#print axioms Release007.ScopeTests.hidden_label
#print axioms Release007.ScopeTests.equal_rows_faithful
#print axioms Release007.ScopeTests.common_support_test
#print axioms Release007.ScopeTests.state_revelation_fixture
