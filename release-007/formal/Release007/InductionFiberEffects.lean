import Release007.InductionObliqueSpectra
import Release007.InductionNeutralOrthogonal
import Release007.InductionNeutralSector

/-! §7.3 strengthening: the oblique Gram effect is locally harmonic at *every
physical input*, not merely fixed by a pooled channel. This permits direct
reduction of a whole family of finite sectors without an implicit Petz or
Wedderburn hypothesis. -/
noncomputable section
namespace Release007.Induction.Oblique
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {D F N : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype N]
    {A:Operator D} {B:Operator F}

def adjPinch (S:Resolution D A) (L:Operator D) : Operator D :=
  ∑ x∈S.supp,(S.proj x)ᴴ*L*S.proj x

theorem adjPinch_sum (S:Resolution D A) (L:N→Operator D) : adjPinch S (∑n,L n)=∑n,adjPinch S (L n) := by
  simp only [adjPinch,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_comm

theorem adjPinch_one (S:Resolution D A) : adjPinch S 1=effect S := by simp only [adjPinch,effect,Matrix.mul_one]

theorem adjPinch_rect (S:Resolution D A) (T:Resolution F B) (K:Matrix F D ℂ) (c:ℝ)
    (hk:B*K=(Real.exp c:ℂ) • (K*A)) (M:Operator F) :
    Kᴴ*adjPinch T M*K=adjPinch S (Kᴴ*M*K) := by
  classical
  let L:=fun x=>(K*S.proj x)ᴴ*M*(K*S.proj x)
  let R:=fun y=>(T.proj y*K)ᴴ*M*(T.proj y*K)
  have he (x:ℝ) : L x=R (x+c) := by unfold L R; rw [transports S T K c hk]
  calc
    _=∑y∈T.supp,R y := by simp only [adjPinch,R,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _=∑x∈S.supp,L x := by
      symm
      apply Finset.sum_bij_ne_zero (fun x _ _=>x+c)
      · intro x _ h; by_contra hy; exact h (by rw [he]; simp [R,T.off _ hy])
      · intro x _ _ y _ _ hh; exact add_right_cancel hh
      · intro y _ hy
        have h0:L (y-c)≠0 := by simpa [he] using hy
        have hx:y-c∈S.supp := by by_contra hn; exact h0 (by simp [L,S.off _ hn])
        exact ⟨y-c,hx,h0,sub_add_cancel ..⟩
      · intro x _ _; exact he x
    _=_ := by simp only [adjPinch,L,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem effect_hermitian (S:Resolution D A) : (effect S).IsHermitian := by
  change (∑x∈S.supp,(S.proj x)ᴴ*S.proj x)ᴴ=_
  simp only [effect,Matrix.conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]

end Release007.Induction.Oblique

namespace Release007.Induction.Quadratic
open Matrix Oblique
open scoped BigOperators MatrixOrder ComplexOrder
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {D:Z→Type*} {E:W→Type*}
  [∀z,Fintype (D z)] [∀w,Fintype (E w)] [∀z,DecidableEq (D z)] [∀w,DecidableEq (E w)]

def pulled (K:KFamily D E V) (L:(w:W)→Operator (E w)) (z:Z) := ∑w,∑j,(K z w j)ᴴ*L w*K z w j

theorem harmonic_effect (K:KFamily D E V) (ht:tpFamily K)
    (A:(z:Z)→Operator (D z)) (B:(w:W)→Operator (E w))
    (S:(z:Z)→Resolution (D z) (A z)) (T:(w:W)→Resolution (E w) (B w))
    (c:Z→W→V→ℝ) (hc:∀z w k,B w*K z w k=(Real.exp (c z w k):ℂ) • (K z w k*A z))
    (z:Z) : pulled K (fun w=>Oblique.effect (T w)) z=Oblique.effect (S z) := by
  unfold pulled
  calc _=∑w,∑k,adjPinch (S z) ((K z w k)ᴴ*K z w k) := by
          apply Finset.sum_congr rfl; intro w _
          apply Finset.sum_congr rfl; intro k _
          simpa only [adjPinch_one,Matrix.mul_one] using adjPinch_rect (S z) (T w) (K z w k) _ (hc z w k) 1
       _=adjPinch (S z) (∑w,∑k,(K z w k)ᴴ*K z w k) := by simp only [adjPinch_sum]
       _=_ := by rw [ht,adjPinch_one]

theorem trace_re_dual (K:KFamily D E V) (L:(w:W)→Operator (E w)) (X:(z:Z)→Operator (D z)) :
    (∑z,(pulled K L z*X z).trace.re)=∑w,(L w*mapped K X w).trace.re := by
  simp only [pulled,mapped,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro k _
  have h := Matrix.trace_mul_comm ((K z w k)ᴴ) (L w*K z w k*X z)
  simpa only [Matrix.mul_assoc] using congrArg Complex.re h

theorem local_variance (K:KFamily D E V) (ht:tpFamily K) (A:(z:Z)→Operator (D z)) (B:(w:W)→Operator (E w))
    (ha:∀z,(A z).IsHermitian) (hb:∀w,(B w).IsHermitian) (hf:∀z,pulled K B z=A z) (z:Z) :
    (∑w,∑k,(B w*K z w k-K z w k*A z)ᴴ*(B w*K z w k-K z w k*A z))=
      pulled K (fun w=>B w*B w) z-A z*A z := by
  have expand (w:W) (k:V) :
      (B w*K z w k-K z w k*A z)ᴴ*(B w*K z w k-K z w k*A z)=
      (K z w k)ᴴ*(B w*B w)*K z w k-(K z w k)ᴴ*B w*K z w k*A z -
        A z*((K z w k)ᴴ*B w*K z w k)+A z*((K z w k)ᴴ*K z w k)*A z := by
    simp only [conjTranspose_sub,conjTranspose_mul,(ha z).eq,(hb w).eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  simp_rw [expand]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [←Matrix.sum_mul,←Matrix.mul_sum]
  change pulled K (fun w=>B w*B w) z - pulled K B z*A z - A z*pulled K B z +
    A z*(∑w,∑k,(K z w k)ᴴ*K z w k)*A z=_
  rw [hf,ht,Matrix.mul_one]
  abel

/-- A harmonic Hermitian observable with equality of a single raw second
moment is conserved on every actual Kraus edge. -/
theorem local_harmonic_conserved (K:KFamily D E V) (ht:tpFamily K)
    (A X:(z:Z)→Operator (D z)) (B Y:(w:W)→Operator (E w))
    (ha:∀z,(A z).IsHermitian) (hb:∀w,(B w).IsHermitian) (hx:∀z,(X z).PosDef)
    (hf:∀z,pulled K B z=A z) (hm:∀w,mapped K X w=Y w)
    (he:(∑z,(A z*A z*X z).trace.re)=(∑w,(B w*B w*Y w).trace.re)) :
    ∀ z w k,B w*K z w k=K z w k*A z := by
  let F:=fun (z:Z) (w:W) (k:V)=>B w*K z w k-K z w k*A z
  let v:=fun z w k=>((F z w k)ᴴ*F z w k*X z).trace.re
  have hv (z w k) : 0≤v z w k := (Complex.nonneg_iff.mp (traceProduct_nonneg (hx z).posSemidef
      (posSemidef_conjTranspose_mul_self _))).1
  have sumz (z:Z) : (∑w,∑k,v z w k)=(pulled K (fun w=>B w*B w) z*X z).trace.re -
      (A z*A z*X z).trace.re := by
    have h := congrArg (fun M:Operator (D z)=>(M*X z).trace.re) (local_variance K ht A B ha hb hf z)
    simpa only [F,v,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] using h
  have hz:(∑z,∑w,∑k,v z w k)=0 := by
    simp_rw [sumz]
    rw [Finset.sum_sub_distrib,trace_re_dual]
    simp only [hm,he,sub_self]
  have n2 (z w:_) : 0≤∑k,v z w k := Finset.sum_nonneg fun k _=>hv z w k
  have n1 (z:Z) : 0≤∑w,∑k,v z w k := Finset.sum_nonneg fun w _=>n2 z w
  intro z w k
  have v1 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _=>n1 z)).mp hz z (Finset.mem_univ _)
  have v2 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _=>n2 z w)).mp v1 w (Finset.mem_univ _)
  have v3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>hv z w k)).mp v2 k (Finset.mem_univ _)
  exact sub_eq_zero.mp <| Matrix.conjTranspose_mul_self_eq_zero.mp <|
    (re_traceProduct_zero_iff (hx z) (posSemidef_conjTranspose_mul_self _)).mp v3
end Release007.Induction.Quadratic
#print axioms Release007.Induction.Quadratic.harmonic_effect
#print axioms Release007.Induction.Quadratic.local_harmonic_conserved