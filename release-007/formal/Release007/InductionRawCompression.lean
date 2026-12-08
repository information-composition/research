import Release007.InductionNeutralRawPair
import Release007.InductionHeteroCover

/-! A jointly reducing isometric frame compresses actual CP maps and their TP
budgets exactly, irrespective of off-block coherences of the input states.
Local Hilbert dimensions can be zero. -/
noncomputable section
namespace Release007.Induction.Quadratic
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V]
    {D:Z→Type*} {E:W→Type*} {D':Z→Type*} {E':W→Type*}
    [∀z,Fintype (D z)] [∀w,Fintype (E w)] [∀z,Fintype (D' z)] [∀w,Fintype (E' w)]
    [∀z,DecidableEq (D z)] [∀w,DecidableEq (E w)] [∀z,DecidableEq (D' z)] [∀w,DecidableEq (E' w)]
def compK (K:KFamily D E V) (U:(z:Z)→Matrix (D z) (D' z) ℂ) (T:(w:W)→Matrix (E w) (E' w) ℂ) :
    KFamily D' E' V := fun z w k=>(T w)ᴴ*K z w k*U z

theorem comp_tp (K:KFamily D E V) (U:(z:Z)→Matrix (D z) (D' z) ℂ) (T:(w:W)→Matrix (E w) (E' w) ℂ)
    (hu:∀z,(U z)ᴴ*U z=1) (hv:∀w,(T w)ᴴ*T w=1) (ht:tpFamily K)
    (hr:∀z w k,K z w k*U z=T w*compK K U T z w k) : tpFamily (compK K U T) := by
  intro z
  have emb (w:W) (k:V) : (compK K U T z w k)ᴴ*compK K U T z w k=
      (U z)ᴴ*((K z w k)ᴴ*K z w k)*U z := by
    calc _=(T w*compK K U T z w k)ᴴ*(T w*compK K U T z w k) := by
           simp only [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (T w)ᴴ (T w) _,hv,Matrix.one_mul]
         _=_ := by rw [←hr]; simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [emb,←Matrix.sum_mul,←Matrix.mul_sum]
  rw [ht,Matrix.mul_one,hu]

theorem comp_map (K:KFamily D E V) (U:(z:Z)→Matrix (D z) (D' z) ℂ) (T:(w:W)→Matrix (E w) (E' w) ℂ)
    (hr:∀z w k,(K z w k)ᴴ*T w=U z*((U z)ᴴ*(K z w k)ᴴ*T w))
    (X:(z:Z)→Operator (D z)) (Y:(w:W)→Operator (E w)) (hm:∀w,mapped K X w=Y w) (w:W) :
    mapped (compK K U T) (fun z=>(U z)ᴴ*X z*U z) w=(T w)ᴴ*Y w*T w := by
  have h1 (z:Z) (k:V) : (K z w k)ᴴ*T w=U z*(compK K U T z w k)ᴴ := by
    simpa only [compK,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using hr z w k
  have h2 (z:Z) (k:V) : (T w)ᴴ*K z w k=compK K U T z w k*(U z)ᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose (h1 z k)
  rw [←hm]
  unfold mapped
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro k _
  calc _=(compK K U T z w k*(U z)ᴴ)*X z*(U z*(compK K U T z w k)ᴴ) := by simp only [Matrix.mul_assoc]
       _=_ := by rw [←h1,←h2]; simp only [Matrix.mul_assoc]
end Release007.Induction.Quadratic
#print axioms Release007.Induction.Quadratic.comp_tp
#print axioms Release007.Induction.Quadratic.comp_map