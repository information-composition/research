import Release007.Foundations
import Mathlib.Tactic.Ring
/-! # From an arbitrary joint quantum channel to the instrument in the paper
The input/output letter is a genuine orthogonal classical register. Kraus
operators are unconstrained rectangular matrices on the complete joint space.
Taking principal diagonal blocks of their action gives exactly the instrument
hypotheses of Theorems 1–2, without imposing a block-diagonal Kraus assumption. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace Release007.RegisterModel
variable {I X Y V D:Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype D]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq D]
abbrev JointKraus (X Y V D:Type*):=V→Matrix (Y×D) (X×D) ℂ
def blocks (A:JointKraus X Y V D):Kraus X Y V D:=fun x y v=>(A v).submatrix (Prod.mk y) (Prod.mk x)
def totalEffect (A:JointKraus X Y V D):Operator (X×D):=∑v,(A v).conjTranspose*A v
def state (p:X→ℝ) (τ:Operator D):Operator (X×D):=fun u v=>if u.1=v.1 then (p u.1:ℂ)*τ u.2 v.2 else 0
def applyJoint (A:JointKraus X Y V D) (S:Operator (X×D)):Operator (Y×D):=∑v,(A v)*S*(A v).conjTranspose
def JointReturn (P:Table I X) (Q:Table I Y) (τ:I→Operator D) (A:JointKraus X Y V D):Prop:=
  ∀i,applyJoint A (state (P i) (τ i))=state (Q i) (τ i)

theorem block_effect (A:JointKraus X Y V D) (x:X):effect (blocks A) x=(totalEffect A).submatrix (Prod.mk x) (Prod.mk x):=by
  ext i j
  simp only [effect,totalEffect,blocks,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem blocks_tp (A:JointKraus X Y V D) (h:totalEffect A=1):TP (blocks A):=by
  intro x;rw [block_effect,h]
  exact Matrix.submatrix_one _ (fun i j h=>congrArg Prod.snd h)

theorem blocks_tni (A:JointKraus X Y V D) (h:((1:Operator (X×D))-totalEffect A).PosSemidef):TNI (blocks A):=by
  intro x
  have g:=h.submatrix (Prod.mk x)
  change (((1:Operator (X×D)).submatrix (Prod.mk x) (Prod.mk x))-(totalEffect A).submatrix (Prod.mk x) (Prod.mk x)).PosSemidef at g
  rw [Matrix.submatrix_one _ (fun i j h=>congrArg Prod.snd h),←block_effect] at g
  exact g

theorem diagonal_state (p:X→ℝ) (τ:Operator D) (x:X):(state p τ).submatrix (Prod.mk x) (Prod.mk x)=(p x:ℂ) • τ:=by
  ext i j;simp [state,Matrix.smul_apply]

theorem sandwich (A:Matrix (Y×D) (X×D) ℂ) (p:X→ℝ) (τ:Operator D) (y:Y):
    (A*state p τ*A.conjTranspose).submatrix (Prod.mk y) (Prod.mk y)=
      ∑x,(p x:ℂ) • (A.submatrix (Prod.mk y) (Prod.mk x)*τ*(A.submatrix (Prod.mk y) (Prod.mk x)).conjTranspose):=by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,state]
  apply Finset.sum_congr rfl;intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro u _
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro v _
  ring

theorem blocks_return (A:JointKraus X Y V D) (P:Table I X) (Q:Table I Y) (τ:I→Operator D) (h:JointReturn P Q τ A):
    ProductReturn P Q τ (blocks A):=by
  intro i y
  have e:=congrArg (fun M:Operator (Y×D)=>M.submatrix (Prod.mk y) (Prod.mk y)) (h i)
  change (∑v,A v*state (P i) (τ i)*(A v).conjTranspose).submatrix _ _=(state (Q i) (τ i)).submatrix _ _ at e
  rw [diagonal_state] at e
  have sumBlock:(∑v,A v*state (P i) (τ i)*(A v).conjTranspose).submatrix (Prod.mk y) (Prod.mk y)=
      ∑v,(A v*state (P i) (τ i)*(A v).conjTranspose).submatrix (Prod.mk y) (Prod.mk y):=by
    ext;simp [Matrix.sum_apply]
  rw [sumBlock] at e;simp_rw [sandwich] at e
  rw [Finset.sum_comm];exact e

theorem faithful_joint (headline:Theorem1Statement) {k m n d r:ℕ} (hk:0<k) (hm:0<m) (hn:0<n) (hd:0<d)
    (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n)) (τ:Fin k→Operator (Fin d))
    (A:JointKraus (Fin m) (Fin n) (Fin r) (Fin d)) (hp:Positive P) (hq:Positive Q)
    (hτ:∀i,Density (τ i)) (pos:∀i,(τ i).PosDef) (cap:((1:Operator (Fin m×Fin d))-totalEffect A).PosSemidef)
    (ret:JointReturn P Q τ A):FaithfulReplacement P Q:=
  headline k m n d r hk hm hn hd P Q τ (blocks A) hp hq hτ pos (blocks_tni A cap) (blocks_return A P Q τ ret)

theorem singular_joint (headline:Theorem2Statement) {k m n d r:ℕ} (hk:0<k) (hm:0<m) (hn:0<n) (hd:0<d)
    (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n)) (τ:Fin k→Operator (Fin d))
    (A:JointKraus (Fin m) (Fin n) (Fin r) (Fin d)) (hp:Positive P) (hq:Positive Q)
    (np:Normalized P) (nq:Normalized Q) (hτ:∀i,Density (τ i)) (cap:totalEffect A=1) (ret:JointReturn P Q τ A):
    (∃s:ℕ,0<s ∧ ∃(R:Table (Fin k) (Fin s)) (C:Fin m×Fin s→Fin n×Fin s→ℝ),
      ClassicalWitness P Q R C ∧ Stochastic C ∧ classicalNerve R=quantumNerve τ ∧ samePreorder τ R) ∧
      ((∃v:Fin d→ℂ,v≠0 ∧ ∀i,v∈operatorSupport (τ i))→FaithfulReplacement P Q):=
  headline k m n d r hk hm hn hd P Q τ (blocks A) hp hq np nq hτ (blocks_tp A cap) (blocks_return A P Q τ ret)

end Release007.RegisterModel
#print axioms Release007.RegisterModel.blocks_tni
#print axioms Release007.RegisterModel.blocks_return
