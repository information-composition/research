import Release007.InductionObliqueFixed

/-! On an irreducible, TP pooled block the a-priori oblique ratio projectors
are in fact orthogonal, even though the original ratio did not have to be
normal. Proved via the adjoint fixed effect of the pinching operation. -/
noncomputable section
namespace Release007.Induction.Oblique
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {D N : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype N] {A:Operator D}

def effect (S:Resolution D A) : Operator D := ∑x∈S.supp,(S.proj x)ᴴ*S.proj x

theorem effect_trace (S:Resolution D A) (W:Operator D) :
    (effect S*W).trace=(pinch S W).trace := by
  simp only [effect,pinch,Matrix.sum_mul,Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun x _=>(Matrix.trace_mul_cycle _ _ _).symm)

theorem pooled_trace (K:N→Operator D) (htp:pooledTP K) (W:Operator D) :
    (pooledPush K W).trace=W.trace := by
  have h : pooledPull K 1=1 := by simpa only [pooledPull,Matrix.mul_one,pooledTP] using htp
  simpa only [h,Matrix.one_mul] using (pooled_pull_trace K 1 W).symm

theorem effect_fixed (S:Resolution D A) (K:N→Operator D) (c:N→ℝ)
    (hc:∀ n,A*K n=(Real.exp (c n):ℂ) • (K n*A)) (htp:pooledTP K) :
    pooledPull K (effect S)=effect S := by
  apply tracePair_injective
  ext W
  change (pooledPull K (effect S)*W).trace=(effect S*W).trace
  rw [pooled_pull_trace,effect_trace,effect_trace,←pooled_pinch S K c hc,pooled_trace K htp]

theorem effect_identity (S:Resolution D A) (K:N→Operator D) (c:N→ℝ)
    (hc:∀n,A*K n=(Real.exp (c n):ℂ) • (K n*A)) (htp:pooledTP K)
    (W:Operator D) (hw:W.PosDef) (hs:pooledPush K W=W) (ht:W.trace=1)
    (hirr : ∀ B:Operator D,(∀n,B*K n=K n*B ∧ B*(K n)ᴴ=(K n)ᴴ*B) → ∃r:ℂ,r • (1:Operator D)=B) :
    effect S=1 := by
  have hf := effect_fixed S K c hc htp
  obtain ⟨r,hr⟩:=hirr (effect S) ((pooled_fixed_iff_commutant K htp W hw hs _).mp hf)
  have tr := effect_trace S W
  rw [stationary_splits S K c hc htp W hw hs ht hirr,←hr,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,ht] at tr
  have he : r=1 := by simpa using tr
  simpa only [he,one_smul] using hr.symm

theorem orthogonal_of_effect (S:Resolution D A) (h:effect S=1) {x y:ℝ} (hne:x≠y) :
    (S.proj x)ᴴ*S.proj y=0 := by
  have he : (S.proj x)ᴴ*(effect S)*S.proj y =
      ∑ z∈S.supp,(S.proj z*S.proj x)ᴴ*(S.proj z*S.proj y) := by
    simp only [effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [h,Matrix.mul_one] at he
  rw [he]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz:z=x
  · subst z; simp only [S.mul,if_pos rfl,if_neg hne,Matrix.mul_zero]
  · simp only [S.mul,if_neg hz,conjTranspose_zero,Matrix.zero_mul]

theorem selfadjoint_of_effect (S:Resolution D A) (h:effect S=1) (x:ℝ) : (S.proj x).IsHermitian := by
  classical
  have h1 : (∑y∈S.supp,(S.proj y)ᴴ) = 1 := by
    simpa only [Matrix.conjTranspose_sum,conjTranspose_one] using congrArg Matrix.conjTranspose S.total
  have e : S.proj x=(S.proj x)ᴴ*S.proj x := by
    calc _=(∑y∈S.supp,(S.proj y)ᴴ)*S.proj x := by rw [h1,Matrix.one_mul]
         _=∑y∈S.supp,(S.proj y)ᴴ*S.proj x := Matrix.sum_mul ..
         _=_ := by
           apply Finset.sum_eq_single x
           · intro y _ hy; exact orthogonal_of_effect S h hy
           · intro hx; simp [S.off x hx]
  calc (S.proj x)ᴴ=((S.proj x)ᴴ*S.proj x)ᴴ := congrArg Matrix.conjTranspose e
       _=(S.proj x)ᴴ*S.proj x := by simp only [conjTranspose_mul,conjTranspose_conjTranspose]
       _=_ := e.symm

end Release007.Induction.Oblique
#print axioms Release007.Induction.Oblique.effect_identity
#print axioms Release007.Induction.Oblique.selfadjoint_of_effect