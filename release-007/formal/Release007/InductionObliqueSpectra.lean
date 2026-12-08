import Release007.InductionOblique
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Concrete log-eigenvalue projectors of an arbitrary ratio A B⁻¹ of two
positive definite complex matrices. This similarity is usually nonunitary:
no commutativity, simultaneous unitary diagonalization, or Hermiticity of
the ratio is assumed. -/
noncomputable section
namespace Release007.Induction.Oblique
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 600000
variable {D : Type*} [Fintype D] [DecidableEq D]

def diagPart (e:D→ℝ) (x:ℝ) : Operator D := diagonal (fun i=>if e i=x then 1 else 0)

def diagonalResolution (e:D→ℝ) : Resolution D (diagonal (fun i=>(Real.exp (e i):ℂ))) where
  supp:=Finset.univ.image e
  proj:=diagPart e
  off x hx:= by
    classical
    have h (i:D) : e i≠x := fun he=>hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    simp [diagPart,h]
  total:= by
    classical
    ext i j
    by_cases he:i=j
    · subst j
      simp [diagPart,Matrix.sum_apply]
    · simp [diagPart,Matrix.sum_apply,Matrix.diagonal_apply,he,Matrix.one_apply]
  mul x y:= by
    classical
    simp only [diagPart,diagonal_mul_diagonal]
    by_cases h:x=y
    · subst y
      simp [←diagonal_mul_diagonal,diagPart,diagonal_mul_diagonal]
    · rw [if_neg h,←diagonal_zero]
      congr 1
      funext i
      by_cases he:e i=x <;> by_cases he':e i=y <;> simp_all
  leftEig x:= by
    simp only [diagPart,diagonal_mul_diagonal,←diagonal_smul]
    congr 1
    funext i
    by_cases h:e i=x <;> simp [h]
  rightEig x:= by
    simp only [diagPart,diagonal_mul_diagonal,←diagonal_smul]
    congr 1
    funext i
    by_cases h:e i=x <;> simp [h]

def similarity (A B U V:Operator D) (hu:U*V=1) (hv:V*U=1) (hb:B=U*A*V)
    (S : Resolution D A) : Resolution D B where
  supp:=S.supp
  proj x:=U*S.proj x*V
  off x hx:=by simp [S.off x hx]
  total:=by
    rw [←Matrix.sum_mul,←Matrix.mul_sum,S.total,Matrix.mul_one,hu]
  mul x y:=by
    have e : U*S.proj x*V*(U*S.proj y*V) = U*(S.proj x*S.proj y)*V := by
      simp only [Matrix.mul_assoc, ←Matrix.mul_assoc V U _,hv,Matrix.one_mul]
    rw [e,S.mul]
    by_cases h:x=y <;> simp [h]
  leftEig x:=by
    rw [hb]
    have e : U*A*V*(U*S.proj x*V)=U*(A*S.proj x)*V := by
      simp only [Matrix.mul_assoc,←Matrix.mul_assoc V U _,hv,Matrix.one_mul]
    rw [e,S.leftEig,Matrix.mul_smul,Matrix.smul_mul]
  rightEig x:=by
    rw [hb]
    have e : U*S.proj x*V*(U*A*V)=U*(S.proj x*A)*V := by
      simp only [Matrix.mul_assoc,←Matrix.mul_assoc V U _,hv,Matrix.one_mul]
    rw [e,S.rightEig,Matrix.mul_smul,Matrix.smul_mul]

def faithfulResolution (A B:Operator D) (ha:A.PosDef) (hb:B.PosDef) :
    Resolution D (A*B⁻¹) := by
  classical
  let S := Classical.choose (Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hb.posSemidef)
  have hS : B=Sᴴ*S := Classical.choose_spec (Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hb.posSemidef)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit
  rw [hS,det_mul] at hdet
  have hs : IsUnit S.det := by
    by_cases h:S.det=0
    · simp [h] at hdet
    · exact isUnit_iff_ne_zero.mpr h
  have h1 := Matrix.nonsing_inv_mul S hs
  have h2 := Matrix.mul_nonsing_inv S hs
  let J:=S⁻¹
  have hj1 : Sᴴ*Jᴴ=1 := by simpa only [J,conjTranspose_mul,conjTranspose_one] using congrArg Matrix.conjTranspose h1
  have hj2 : Jᴴ*Sᴴ=1 := by simpa only [J,conjTranspose_mul,conjTranspose_one] using congrArg Matrix.conjTranspose h2
  let C:=Jᴴ*A*J
  have hc : C.PosDef := ha.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (isUnit_iff_isUnit_det _|>.mpr
    (by exact isUnit_iff_ne_zero.mpr (by simpa [J,det_nonsing_inv] using hs.ne_zero))))
  let U : Operator D := hc.isHermitian.eigenvectorUnitary
  have hu1 : U*Uᴴ=1 := Unitary.coe_mul_star_self _
  have hu2 : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  let e := fun i:D=>Real.log (hc.isHermitian.eigenvalues i)
  let L := diagonal (fun i=>(Real.exp (e i):ℂ))
  have hC : C=U*L*Uᴴ := by
    have he (i:D) : Real.exp (e i)=hc.isHermitian.eigenvalues i := Real.exp_log (hc.eigenvalues_pos i)
    simpa only [U,L,he,Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_eq_conjTranspose,Function.comp_def]
      using hc.isHermitian.spectral_theorem
  have hinv : B⁻¹=J*Jᴴ := Matrix.inv_eq_right_inv (by
    rw [hS]; change Sᴴ*S*(S⁻¹*Jᴴ)=1
    calc _=Sᴴ*(S*S⁻¹)*Jᴴ := by simp only [Matrix.mul_assoc]
         _=_ := by rw [h2,Matrix.mul_one,hj1])
  let Q := similarity L C U Uᴴ hu1 hu2 hC (diagonalResolution e)
  exact similarity C (A*B⁻¹) Sᴴ Jᴴ hj1 hj2 (by
    rw [hinv]; change A*(J*Jᴴ)=Sᴴ*(Jᴴ*A*J)*Jᴴ
    calc _=(Sᴴ*Jᴴ)*A*(J*Jᴴ) := by rw [hj1,Matrix.one_mul]
         _=_ := by simp only [Matrix.mul_assoc]) Q

end Release007.Induction.Oblique
#print axioms Release007.Induction.Oblique.faithfulResolution