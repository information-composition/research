import Release007.AnalyticRayNet
/-! # Quantitative continuity of true matrix ray scores and order detection
Uniform continuity constants depend only on the finitely many fixed matrices,
not on the order t nor on the Dirichlet weights. -/
noncomputable section
open Matrix Set Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

def entryBudget (A : Mat I) := ∑i,∑j,‖A i j‖
omit [DecidableEq I] in
theorem entryBudget_nonneg (A : Mat I) : 0≤entryBudget A :=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _

omit [DecidableEq I] in
theorem ray_expand (A : Mat I) (v : I→ℂ) :
    rayValue A v=∑i,∑j,(star (v i)*A i j*v j).re := by
  simp only [rayValue,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,Complex.re_sum,mul_assoc]


omit [DecidableEq I] in
theorem ray_error {v w : UnitRay I} {δ : ℝ} (hδ : 0≤δ)
    (hv : ∀i,‖(v:I→ℂ) i-(w:I→ℂ) i‖≤δ) (A : Mat I) :
    |rayValue A v-rayValue A w|≤(2*entryBudget A)*δ := by
  have hterm (i j : I) : |(star ((v:I→ℂ) i)*A i j*((v:I→ℂ) j)).re-
      (star ((w:I→ℂ) i)*A i j*((w:I→ℂ) j)).re|≤(2*δ)*‖A i j‖ := by
    let a := A i j
    let x := (v:I→ℂ) i;let y := (w:I→ℂ) i
    let z := (v:I→ℂ) j;let u := (w:I→ℂ) j
    have he : star x*a*z-star y*a*u=star (x-y)*a*z+star y*a*(z-u) := by rw [star_sub];ring
    rw [←Complex.sub_re,he]
    have h₁ := norm_add_le (star (x-y)*a*z) (star y*a*(z-u))
    apply (Complex.abs_re_le_norm _).trans (h₁.trans ?_)
    simp only [norm_mul,norm_star]
    have l : ‖x-y‖*‖a‖*‖z‖≤δ*‖a‖*1 := by gcongr;exact hv i;exact ray_coordinate_norm v j
    have r : ‖y‖*‖a‖*‖z-u‖≤1*‖a‖*δ := by gcongr;exact ray_coordinate_norm w i;exact hv j
    linarith
  rw [ray_expand,ray_expand,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑i,∑j,(2*δ)*‖A i j‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>hterm i j)
    _ = _ := by simp only [←Finset.mul_sum,entryBudget];ring

omit [DecidableEq I] in
theorem ray_upper_budget (A : Mat I) (v : UnitRay I) : |rayValue A v|≤entryBudget A := by
  rw [ray_expand]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (Complex.abs_re_le_norm _).trans
  simp only [norm_mul,norm_star]
  simpa using mul_le_mul (mul_le_mul_of_nonneg_right (ray_coordinate_norm v i) (norm_nonneg (A i j)))
    (ray_coordinate_norm v j) (norm_nonneg _) (by positivity)

theorem ray_uniform_floor [Nonempty I] {A : Mat I} (hA : A.PosDef) :
    ∃m : ℝ,0<m ∧ ∀v : UnitRay I,m≤rayValue A v := by
  let R := Finset.univ.image hA.1.eigenvalues
  have hR : R.Nonempty := Finset.univ_nonempty.image _
  let m := R.min' hR
  have hm : 0<m := by
    have hin := R.min'_mem hR
    obtain ⟨i,_,hh⟩:=Finset.mem_image.1 hin
    rw [show m=hA.1.eigenvalues i from hh.symm];exact hA.eigenvalues_pos _
  refine ⟨m,hm,?_⟩
  intro v
  let w := (((star hA.1.eigenvectorUnitary:unitary (Mat I)):Mat I)*ᵥ(v:I→ℂ))
  have hw : rayMass w=1 := (ray_unitary _ _).trans v.2
  have he (i) : m≤hA.1.eigenvalues i := R.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [ray_spectrum hA.1]
  calc
    _ = (∑i,Complex.normSq (w i))*m := by change m=rayMass w*m;rw [hw,one_mul]
    _ = ∑i,Complex.normSq (w i)*m := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (he i) (Complex.normSq_nonneg _)

theorem ray_order_nonneg {A : Mat I} (hA : A.IsHermitian) (hv : ∀v : UnitRay I,0≤rayValue A v) :
    A.PosSemidef := by
  apply hA.posSemidef_iff_eigenvalues_nonneg.2
  intro i
  let e : I→ℂ := Pi.single i (1:ℂ)
  let U := hA.eigenvectorUnitary
  have hm : rayMass ((U:Mat I)*ᵥe)=1 := (ray_unitary U e).trans (ray_single_mass i)
  have H := hv ⟨(U:Mat I)*ᵥe,hm⟩
  change 0≤rayValue A ((U:Mat I)*ᵥe) at H
  rw [←ray_conjugate] at H
  have hD : (U:Mat I)ᴴ*A*U=diagonalPencil hA.eigenvalues := by
    simpa only [U,conjStarAlgAut_star_apply,star_eq_conjTranspose,diagonalPencil] using hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [hD,ray_diag] at H
  simpa [e,Pi.single_apply,apply_ite Complex.normSq] using H

theorem ray_order {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) {R : ℝ}
    (h : ∀v : UnitRay I,rayValue A v≤R*rayValue B v) : A≤R • B := by
  apply ray_order_nonneg ((IsSelfAdjoint.smul (IsSelfAdjoint.all R) hB).sub hA)
  intro v
  rw [ray_sub,ray_smul];exact sub_nonneg.2 (h v)

#print axioms ray_error
#print axioms ray_order
end Release007.Analytic.QuantumHinge