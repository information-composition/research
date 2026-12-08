import Release007.InductionShort
import Release007.Foundations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Build an isometric frame of a concrete subspace without choosing an orthogonal
complement. Gram factorization is enough and handles different face dimensions. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- An isometric matrix has injective action on vectors. -/
theorem isoFrame_injective {U : Matrix D F ℂ} (hU : Uᴴ*U=1) : Function.Injective U.mulVec := by
  intro x y h
  have hh := congrArg (fun v => Uᴴ *ᵥ v) h
  simpa only [mulVec_mulVec,hU,one_mulVec] using hh

/-- For full-column-rank V, orthonormalize by a change of coordinates on the right.
No square roots or eigenvalue cases are required: any Gram factor is invertible. -/
theorem orthonormalize_matrix (V : Matrix D F ℂ) (hv : Function.Injective V.mulVec) :
    ∃ U : Matrix D F ℂ, Uᴴ*U=1 ∧ LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin := by
  have hg := PosDef.conjTranspose_mul_self V hv
  obtain ⟨S,hS⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hg.posSemidef
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit
  rw [hS,det_mul] at hdet
  have hs : IsUnit S.det := by
    by_cases hz : S.det = 0
    · simp [hz] at hdet
    · exact isUnit_iff_ne_zero.mpr hz
  let U := V*S⁻¹
  have hUV : U*S=V := by simp [U,Matrix.mul_assoc,Matrix.nonsing_inv_mul S hs]
  have hR : LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨S⁻¹ *ᵥ w,mulVec_mulVec _ _ _⟩
    · rintro ⟨w,rfl⟩
      exact ⟨S *ᵥ w,by simp only [mulVecLin_apply,mulVec_mulVec,hUV]⟩
  refine ⟨U,?_,hR⟩
  calc
    Uᴴ*U = (S⁻¹)ᴴ*(Vᴴ*V)*S⁻¹ := by simp only [U,conjTranspose_mul,Matrix.mul_assoc]
    _ = (S*S⁻¹)ᴴ*(S*S⁻¹) := by rw [hS]; simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by simp [Matrix.mul_nonsing_inv S hs]

/-- Every nonzero subspace of a finite complex coordinate space is *exactly*
the range of a positive-dimensional isometric matrix. -/
theorem exists_isoFrame (M : Submodule ℂ (D → ℂ)) (hne : M ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ U : Matrix D (Fin n) ℂ, Uᴴ*U=1 ∧ LinearMap.range U.mulVecLin = M := by
  let b := Module.finBasis ℂ M
  let e := b.equivFun.symm
  let L := M.subtype.comp e.toLinearMap
  let V := LinearMap.toMatrix' L
  have hV (x) : V *ᵥ x = L x := LinearMap.toMatrix'_mulVec L x
  have hinj : Function.Injective V.mulVec := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    exact (hV x).symm.trans ((h).trans (hV y))
  have hR : LinearMap.range V.mulVecLin = M := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      change V *ᵥ w ∈ M
      rw [hV]
      exact (e w).property
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩,by simp [mulVecLin_apply,hV,L]⟩
  obtain ⟨U,hu,hru⟩ := orthonormalize_matrix V hinj
  obtain ⟨w,hw,hnw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hdim : 0 < Module.finrank ℂ M := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w,hw⟩,fun hh => hnw (congrArg Subtype.val hh)⟩
  exact ⟨_,hdim,U,hu,hru.trans hR⟩

/-- Orthogonal projection U U* fixes precisely the vectors in its range. -/
theorem isoFrame_project {U : Matrix D F ℂ} (hU : Uᴴ*U=1)
    {x : D → ℂ} (hx : x ∈ LinearMap.range U.mulVecLin) : (U*Uᴴ) *ᵥ x = x := by
  obtain ⟨w,rfl⟩ := hx
  change (U*Uᴴ) *ᵥ (U *ᵥ w) = U *ᵥ w
  rw [mulVec_mulVec,Matrix.mul_assoc,hU,Matrix.mul_one]

end Release007.Induction
#print axioms Release007.Induction.exists_isoFrame