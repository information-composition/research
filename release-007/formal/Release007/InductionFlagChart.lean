import Release007.InductionIrreducible
import Mathlib.Data.Matrix.Block

/-! A dependent finite block diagram has no hidden common-dimension
assumption: arbitrary, even zero-size flag coordinates embed isometrically
into one usual finite matrix space. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
variable {C V:Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]

structure FlagChart (C : Type*) [Fintype C] (D:C→Type*) [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
    (V:Type*) [Fintype V] [DecidableEq V] where
  inc:(c:C)→Matrix V (D c) ℂ
  gram:∀c,(inc c)ᴴ*inc c=1
  orth:∀a b,a≠b→(inc a)ᴴ*inc b=0
  resolve:(∑c,inc c*(inc c)ᴴ)=1

def sigmaInc (D:C→Type*) [∀c,DecidableEq (D c)] (c:C) : Matrix (Σi,D i) (D c) ℂ :=
  Matrix.of fun u x=>if u=⟨c,x⟩ then 1 else 0

theorem sigmaInc_gram (c:C) : (sigmaInc D c)ᴴ*sigmaInc D c=1 := by
  classical
  ext i j
  simp [sigmaInc,Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply]
  split_ifs <;> simp_all

theorem sigmaInc_orth (a b:C) (h:a≠b) : (sigmaInc D a)ᴴ*sigmaInc D b=0 := by
  classical
  ext i j
  have hne : (⟨a,i⟩:Σx,D x)≠⟨b,j⟩ := fun hh=>h (congrArg Sigma.fst hh)
  simp [sigmaInc,Matrix.mul_apply,Matrix.conjTranspose_apply,h.symm]

theorem sigmaInc_resolve : (∑c,sigmaInc D c*(sigmaInc D c)ᴴ)=1 := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases ha:a=b
  · subst b
    have ht (c:C) (hc:c≠a) : (sigmaInc D c*(sigmaInc D c)ᴴ) ⟨a,i⟩ ⟨a,j⟩=0 := by
      have hx (k:D c) : (⟨a,i⟩:Σx,D x)≠⟨c,k⟩ := fun hh=>hc (congrArg Sigma.fst hh).symm
      simp [sigmaInc,Matrix.mul_apply,hx]
    rw [Matrix.sum_apply,Finset.sum_eq_single a (fun c _ hc=>ht c hc) (fun hn=>False.elim (hn (Finset.mem_univ _)))]
    simp [sigmaInc,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
  · have hn : (⟨a,i⟩:Σx,D x)≠⟨b,j⟩ :=fun hh=>ha (congrArg Sigma.fst hh)
    rw [Matrix.sum_apply,Matrix.one_apply,if_neg hn]
    apply Finset.sum_eq_zero
    intro c _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h:(⟨a,i⟩:Σx,D x)=⟨c,k⟩
    · have h' : (⟨b,j⟩:Σx,D x)≠⟨c,k⟩ := fun he=>hn (h.trans he.symm)
      simp [sigmaInc,Matrix.conjTranspose_apply,h']
    · simp [sigmaInc,h]

def sigmaChart (C:Type*) [Fintype C] [DecidableEq C] (D:C→Type*) [∀c,Fintype (D c)]
    [∀c,DecidableEq (D c)] : FlagChart C D (Σc,D c) where
  inc:=sigmaInc D
  gram:=sigmaInc_gram
  orth:=sigmaInc_orth
  resolve:=sigmaInc_resolve

def FlagChart.reindex {V':Type*} [Fintype V'] [DecidableEq V'] (J:FlagChart C D V) (e:V'≃V) :
    FlagChart C D V' where
  inc c:=(J.inc c).submatrix e id
  gram c:=by simpa only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,J.gram,Matrix.submatrix_id_id]
  orth a b h:=by simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,J.orth a b h,Matrix.submatrix_id_id]
  resolve:=by
    have ht (c:C) :
        (J.inc c).submatrix e id*((J.inc c).submatrix e id)ᴴ=(J.inc c*(J.inc c)ᴴ).submatrix e e := by
      simp only [Matrix.conjTranspose_submatrix]
      exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
    calc _=(∑c,J.inc c*(J.inc c)ᴴ).submatrix e e := by
           simp only [ht]; ext i j; simp only [Matrix.sum_apply,Matrix.submatrix_apply]
         _=_ := by rw [J.resolve,Matrix.submatrix_one_equiv]

namespace FlagChart
variable (J:FlagChart C D V)
def projection (c:C) := J.inc c*(J.inc c)ᴴ
def pack (B:(c:C)→Operator (D c)) : Operator V := ∑c,J.inc c*B c*(J.inc c)ᴴ
def embed {a b:C} (M:Matrix (D b) (D a) ℂ) : Operator V := J.inc b*M*(J.inc a)ᴴ

theorem pack_inc (B:(c:C)→Operator (D c)) (a:C) : J.pack B*J.inc a=J.inc a*B a := by
  classical
  unfold pack
  rw [Matrix.sum_mul]
  calc _=J.inc a*B a*(J.inc a)ᴴ*J.inc a := by
          apply Finset.sum_eq_single a
          · intro c _ hc; simp only [Matrix.mul_assoc,J.orth c a hc,Matrix.mul_zero]
          · simp
       _=_ := by rw [Matrix.mul_assoc,J.gram,Matrix.mul_one]

theorem inc_pack (B:(c:C)→Operator (D c)) (a:C) : (J.inc a)ᴴ*J.pack B=B a*(J.inc a)ᴴ := by
  classical
  unfold pack
  rw [Matrix.mul_sum]
  calc _=(J.inc a)ᴴ*(J.inc a*B a*(J.inc a)ᴴ) := by
          apply Finset.sum_eq_single a
          · intro c _ hc; simp only [←Matrix.mul_assoc,J.orth a c hc.symm,Matrix.zero_mul]
          · simp
       _=_ := by simp only [←Matrix.mul_assoc,J.gram,Matrix.one_mul]

theorem pack_embed {a b:C} (B:(c:C)→Operator (D c)) (M:Matrix (D b) (D a) ℂ)
    (h:B b*M=M*B a) : J.pack B*J.embed M=J.embed M*J.pack B := by
  calc _=(J.pack B*J.inc b)*M*(J.inc a)ᴴ := by simp only [embed,Matrix.mul_assoc]
       _=J.inc b*(M*B a)*(J.inc a)ᴴ := by rw [pack_inc,Matrix.mul_assoc (J.inc b),h]
       _=_ := by simp only [embed,Matrix.mul_assoc,inc_pack]

theorem pack_projection (B:(c:C)→Operator (D c)) (c:C) : J.pack B*J.projection c=J.projection c*J.pack B := by
  calc _=J.pack B*J.inc c*(J.inc c)ᴴ := by simp only [projection,Matrix.mul_assoc]
       _=_ := by rw [pack_inc]; simp only [projection,Matrix.mul_assoc,inc_pack]

end FlagChart
end Release007.Induction
#print axioms Release007.Induction.sigmaChart
#print axioms Release007.Induction.FlagChart.pack_embed