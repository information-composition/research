import Release007.InductionFFHTCube
import Release007.InductionFFHTTemplates
/-! Strict typicality makes the fixed matrix of total class probabilities
strictly diagonally dominant. Exact output totals force each class row mass
to be exactly one, not just near one. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
theorem classSum_le (p:Table I X) (s:X→Option I) (hp:Positive p) (np:Normalized p) (i:I):
    (∑k,classMass p s i k)≤1:=by
  unfold classMass;rw [Finset.sum_comm,←np i]
  apply Finset.sum_le_sum;intro x _
  cases h:s x with
  | none=>simpa using (hp i x).le
  | some k=>simp

theorem diag_injective [Nonempty I] (v:I→ℝ) (m:I→I→ℝ) (nn:∀i k,0≤m i k) (le₁:∀i,(∑k,m i k)≤1)
    (above:∀i,1/2<m i i) (zero:∀i,(∑k,m i k*v k)=0):∀i,v i=0:=by
  classical
  obtain ⟨j,_,mx⟩:=Finset.exists_max_image Finset.univ (fun i=>|v i|) Finset.univ_nonempty
  let E:Finset I:=Finset.univ.erase j
  have z:(∑k∈E,m j k*v k)+m j j*v j=0:=(Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans (zero j)
  have sum:(∑k∈E,m j k)+m j j≤1:=(Finset.sum_erase_add _ _ (Finset.mem_univ _)).le.trans (le₁ j)
  have le:|∑k∈E,m j k*v k|≤(∑k∈E,m j k)*|v j|:=by
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro k _
    rw [abs_mul,abs_of_nonneg (nn _ _)]
    exact mul_le_mul_of_nonneg_left (mx k (Finset.mem_univ _)) (nn _ _)
  have neg:(∑k∈E,m j k*v k)= -(m j j*v j):=by linarith only [z]
  rw [neg,abs_neg,abs_mul,abs_of_nonneg (nn _ _)] at le
  have jzero:|v j|=0:=by
    by_contra nz;have pos:0< |v j|:=lt_of_le_of_ne (abs_nonneg _) (Ne.symm nz)
    have strict:=mul_lt_mul_of_pos_right (show (∑k∈E,m j k)<m j j by linarith only [sum,above j]) pos
    linarith only [le,strict]
  intro i
  exact abs_eq_zero.1 (le_antisymm ((mx i (Finset.mem_univ _)).trans jzero.le) (abs_nonneg _))

theorem stochastic_of_admitted [Nonempty I] (p:Table I X) (q:Table I Y) (s:X→Option I)
    (hp:Positive p) (np:Normalized p) (nq:Normalized q) (typ:∀i,1/2<classMass p s i i)
    (K:X→Y→ℝ) (adm:K∈admitted s) (convert:Converts p q K):Stochastic K:=by
  classical
  have exists_row (i:I):∃x,s x=some i:=by
    by_contra! h
    have hz:classMass p s i i=0:=by simp [classMass,h]
    linarith only [typ i,hz]
  choose rep hrep using exists_row
  let v(i:I):=rowTotal K (rep i)-1
  have form(x:X):rowTotal K x-1=∑k,if s x=some k then v k else 0:=by
    cases e:s x with
    | none=>simp [adm.2.1 x e]
    | some k=>simp;dsimp [v];rw [adm.2.2 x (rep k) (e.trans (hrep k).symm)]
  have budget(i:I):(∑x,p i x*(rowTotal K x-1))=0:=by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,np i,sub_eq_zero]
    unfold rowTotal;simp only [Finset.mul_sum];rw [Finset.sum_comm];simp only [convert i,nq i]
  have total(i:I):(∑k,classMass p s i k*v k)=0:=by
    have e:=budget i
    simp_rw [form,Finset.mul_sum] at e
    rw [Finset.sum_comm] at e
    simpa only [classMass,Finset.sum_mul,mul_ite,mul_zero,ite_mul,zero_mul] using e
  have all:=diag_injective v (classMass p s) (class_nonneg hp s) (classSum_le p s hp np) typ total
  refine ⟨adm.1.1,?_⟩
  intro x
  have f:=form x
  simp only [all,ite_self,Finset.sum_const_zero] at f
  change rowTotal K x=1;linarith only [f]

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.stochastic_of_admitted