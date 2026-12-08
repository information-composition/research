import Release007.AnalyticSandwichBound
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
/-! # Genuine unit rays and Rayleigh-quotient power inequalities for (10)--(11)
These are complex unit vectors and arbitrary positive definite matrices, not
commuting families. The positive-ray lower bound can be proved directly,
independently of a sandwiched data-processing theorem. -/
noncomputable section
open Matrix Unitary Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

def rayValue (A : Mat I) (v : I→ℂ) := (star v ⬝ᵥ (A*ᵥv)).re
def rayMass (v : I→ℂ) := ∑i,Complex.normSq (v i)
abbrev UnitRay (I : Type*) [Fintype I] := {v : I→ℂ // rayMass v=1}

theorem ray_diag (a : I→ℝ) (v : I→ℂ) : rayValue (diagonalPencil a) v=∑i,Complex.normSq (v i)*a i := by
  simp only [rayValue,diagonalPencil,Matrix.mulVec_diagonal,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl;intro i _
  simp [Pi.star_apply,Complex.mul_re,Complex.mul_im,Complex.normSq_apply];ring

theorem ray_one (v : I→ℂ) : rayValue (1:Mat I) v=rayMass v := by
  have hh : diagonalPencil (fun _ : I=>1)=1 := by ext i j;by_cases h:i=j <;> simp [diagonalPencil,h,Matrix.one_apply]
  rw [←hh,ray_diag];simp [rayMass]

omit [DecidableEq I] in
theorem ray_conjugate (K A : Mat I) (v : I→ℂ) :
    rayValue (Kᴴ*A*K) v=rayValue A (K*ᵥv) := by
  simp only [rayValue,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem ray_unitary (U : unitary (Mat I)) (v : I→ℂ) : rayMass ((U:Mat I)*ᵥv)=rayMass v := by
  rw [←ray_one,←ray_conjugate,Matrix.mul_one]
  change rayValue (star (U:Mat I)*(U:Mat I)) v=rayMass v
  simp [ray_one]

theorem ray_rotate (U : unitary (Mat I)) (a : I→ℝ) (v : I→ℂ) :
    rayValue (conjStarAlgAut ℂ (Mat I) U (diagonalPencil a)) v =
      ∑i,Complex.normSq (((star U:unitary (Mat I)):Mat I)*ᵥv $ i)*a i := by
  let K : Mat I := (U:Mat I)ᴴ
  have e : conjStarAlgAut ℂ (Mat I) U (diagonalPencil a)=Kᴴ*diagonalPencil a*K := by
    simp [K,conjStarAlgAut_apply,star_eq_conjTranspose]
  rw [e,ray_conjugate,ray_diag];rfl

theorem ray_cfc {A : Mat I} (hA : A.IsHermitian) (f : ℝ→ℝ) (v : I→ℂ) :
    rayValue (cfc f A) v=∑i,Complex.normSq ((((star hA.eigenvectorUnitary:unitary (Mat I)):Mat I)*ᵥv) i)*
      f (hA.eigenvalues i) := by
  rw [hA.cfc_eq,IsHermitian.cfc]
  exact ray_rotate _ _ _

theorem ray_spectrum {A : Mat I} (hA : A.IsHermitian) (v : I→ℂ) :
    rayValue A v=∑i,Complex.normSq ((((star hA.eigenvectorUnitary:unitary (Mat I)):Mat I)*ᵥv) i)*hA.eigenvalues i :=
  (congrArg (fun T=>rayValue T v) hA.spectral_theorem).trans (ray_rotate _ _ _)

omit [DecidableEq I] in
theorem ray_add (A B : Mat I) (v : I→ℂ) : rayValue (A+B) v=rayValue A v+rayValue B v := by
  simp [rayValue,Matrix.add_mulVec,dotProduct_add]
omit [DecidableEq I] in
theorem ray_sub (A B : Mat I) (v : I→ℂ) : rayValue (A-B) v=rayValue A v-rayValue B v := by
  simp [rayValue,Matrix.sub_mulVec,dotProduct_sub]
omit [DecidableEq I] in
theorem ray_smul (c : ℝ) (A : Mat I) (v : I→ℂ) : rayValue (c • A) v=c*rayValue A v := by
  simp [rayValue,Matrix.smul_mulVec,dotProduct_smul]

omit [DecidableEq I] in
theorem ray_nonneg {A : Mat I} (hA : A.PosSemidef) (v : I→ℂ) : 0≤rayValue A v :=
  (RCLike.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg v)).1

omit [DecidableEq I] in
theorem unitray_nonzero (v : UnitRay I) : (v:I→ℂ)≠0 := by
  intro h
  have hh := v.2
  simp [rayMass,h] at hh

omit [DecidableEq I] in
theorem ray_pos {A : Mat I} (hA : A.PosDef) (v : UnitRay I) : 0<rayValue A v :=
  (RCLike.pos_iff.1 (hA.dotProduct_mulVec_pos (unitray_nonzero v))).1

theorem ray_power_upper {A : Mat I} (hA : A.PosSemidef) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (v : UnitRay I) :
    rayValue (A^r) v≤(rayValue A v)^r := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg,ray_cfc hA.1,ray_spectrum hA.1]
  have hw : rayMass (((star hA.1.eigenvectorUnitary:unitary (Mat I)):Mat I)*ᵥ(v:I→ℂ))=1 :=
    (ray_unitary _ _).trans v.2
  simpa only [smul_eq_mul] using (Real.concaveOn_rpow hr.1 hr.2).le_map_sum
    (fun i _=>Complex.normSq_nonneg _) hw (fun i _=>(hA.eigenvalues_nonneg i : hA.1.eigenvalues i∈Ici 0))

theorem ray_le_trace_root {A : Mat I} (hA : A.PosSemidef) {s : ℝ} (hs : 0<s) (v : I→ℂ) :
    rayValue A v ≤ ((A^s).trace.re)^(1/s) * rayMass v := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg,trace_cfc_real hA.1,ray_spectrum hA.1]
  have he (i : I) : hA.1.eigenvalues i ≤ (∑j,(hA.1.eigenvalues j)^s)^(1/s) := by
    have hh : (hA.1.eigenvalues i)^s≤∑j,(hA.1.eigenvalues j)^s :=
      Finset.single_le_sum (fun j _=>Real.rpow_nonneg (hA.eigenvalues_nonneg j) s) (Finset.mem_univ i)
    have H := Real.rpow_le_rpow (Real.rpow_nonneg (hA.eigenvalues_nonneg i) _) hh (by positivity : 0≤1/s)
    rwa [←Real.rpow_mul (hA.eigenvalues_nonneg i),show s*(1/s)=1 from by field_simp,Real.rpow_one] at H
  let u := (((star hA.1.eigenvectorUnitary:unitary (Mat I)):Mat I)*ᵥv)
  have hm : rayMass u=rayMass v := ray_unitary _ _
  rw [mul_comm _ (rayMass v),←hm,rayMass,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (he i) (Complex.normSq_nonneg _))

#print axioms ray_power_upper
#print axioms ray_le_trace_root
end Release007.Analytic.QuantumHinge