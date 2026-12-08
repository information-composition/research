import Release007.InductionFrames
import Release007.HarmonicContact
import Release007.HarmonicSuffix
/-! # Exhaustive orthogonal suffix coordinates for canonical boundary flags -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
open Release007.Induction (exists_isoFrame isoFrame_injective isoFrame_project)
variable {D F E : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E]

omit [DecidableEq D] in
/-- If an isometric frame does not exhaust the ambient space, its adjoint
kernel is nonzero. An explicit test vector is x−UU*x. -/
theorem adjoint_ker_ne_bot (U : Matrix D F ℂ) (hu : Uᴴ*U=1)
    (hr : LinearMap.range U.mulVecLin ≠ ⊤) : LinearMap.ker Uᴴ.mulVecLin ≠ ⊥ := by
  intro he
  apply hr
  apply top_unique
  intro x _
  let y := x - U *ᵥ (Uᴴ *ᵥ x)
  have hy : y ∈ LinearMap.ker Uᴴ.mulVecLin := by
    change Uᴴ *ᵥ y = 0
    simp only [y,Matrix.mulVec_sub,Matrix.mulVec_mulVec _ Uᴴ U,hu,Matrix.one_mulVec,sub_self]
  have hy0 : y = 0 := by simpa [he] using hy
  exact ⟨Uᴴ *ᵥ x,(sub_eq_zero.mp hy0).symm⟩

/-- Sibling frames are orthogonal and their range projections sum to the
identity. Not a chosen decomposition assumption. -/
theorem complementary_frames (U : Matrix D F ℂ) (V : Matrix D E ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (hr : LinearMap.range V.mulVecLin = LinearMap.ker Uᴴ.mulVecLin) :
    Uᴴ*V=0 ∧ U*Uᴴ + V*Vᴴ=1 := by
  have ho : Uᴴ*V=0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hh : V *ᵥ x ∈ LinearMap.ker Uᴴ.mulVecLin := hr ▸ ⟨x,rfl⟩
    simpa only [←Matrix.mulVec_mulVec,Matrix.zero_mulVec] using (show Uᴴ *ᵥ (V *ᵥ x) = 0 from hh)
  have ho' : Vᴴ*U=0 := by simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose ho
  refine ⟨ho,Matrix.ext_iff_mulVec.mpr (fun x => ?_)⟩
  have hy : x - U *ᵥ (Uᴴ *ᵥ x) ∈ LinearMap.range V.mulVecLin := by
    rw [hr]
    change Uᴴ *ᵥ (x - U *ᵥ (Uᴴ *ᵥ x)) = 0
    simp only [Matrix.mulVec_sub,Matrix.mulVec_mulVec _ Uᴴ U,hu,Matrix.one_mulVec,sub_self]
  have h := isoFrame_project hv hy
  have hz : (V*Vᴴ) *ᵥ (U *ᵥ (Uᴴ *ᵥ x)) = 0 := by
    rw [Matrix.mulVec_mulVec _ _ U,Matrix.mul_assoc,ho',Matrix.mul_zero,Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub,hz,sub_zero] at h
  rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  abel

/-- The coordinate kernel of an upper gap is completely removed by passing
to an orthogonal suffix containing none of the selected prefix. -/
theorem frame_removes_kernel (S : Operator D) (U : Matrix D F ℂ) (V : Matrix D E ℂ)
    (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (ho : Uᴴ*V=0)
    (hsel : LinearMap.ker S.mulVecLin ≤ LinearMap.range U.mulVecLin) :
    ∀ x, S *ᵥ (V *ᵥ x)=0 → x=0 := by
  intro x hx
  have he := isoFrame_project hu (hsel (show V *ᵥ x ∈ LinearMap.ker S.mulVecLin from hx))
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,ho,Matrix.mul_zero,Matrix.zero_mulVec] at he
  exact isoFrame_injective hv (he.symm.trans (Matrix.mulVec_zero _).symm)

/-- Any nonzero prefix in finite dimension has concrete isometric coordinates.
It either exhausts the flag, or has an actual strictly lower-dimensional
nonzero complementary frame with no missing dimensions or directions. -/
theorem orthogonal_suffix (W : Submodule ℂ (D → ℂ)) (hw : W ≠ ⊥) :
    ∃ n, 0 < n ∧ ∃ U : Matrix D (Fin n) ℂ, Uᴴ*U=1 ∧ LinearMap.range U.mulVecLin = W ∧
      (W = ⊤ ∨ ∃ m, 0 < m ∧ m < Fintype.card D ∧ ∃ V : Matrix D (Fin m) ℂ,
        Vᴴ*V=1 ∧ LinearMap.range V.mulVecLin = LinearMap.ker Uᴴ.mulVecLin ∧
        Uᴴ*V=0 ∧ U*Uᴴ + V*Vᴴ=1) := by
  obtain ⟨n,hn,U,hu,hr⟩ := exists_isoFrame W hw
  refine ⟨n,hn,U,hu,hr,?_⟩
  by_cases ht : W=⊤
  · exact Or.inl ht
  · right
    have hk := adjoint_ker_ne_bot U hu (hr ▸ ht)
    obtain ⟨m,hm,V,hv,hrv⟩ := exists_isoFrame _ hk
    obtain ⟨ho,hsum⟩ := complementary_frames U V hu hv hrv
    have hproper : LinearMap.ker Uᴴ.mulVecLin ≠ ⊤ := by
      intro h
      let i : Fin n := ⟨0,hn⟩
      have hx : U *ᵥ (Pi.single i (1:ℂ)) ∈ LinearMap.ker Uᴴ.mulVecLin := h ▸ Submodule.mem_top
      change Uᴴ *ᵥ (U *ᵥ Pi.single i (1:ℂ)) = 0 at hx
      rw [Matrix.mulVec_mulVec,hu,Matrix.one_mulVec] at hx
      simpa using congrFun hx i
    have hdim := Submodule.finrank_lt hproper
    rw [← hrv,LinearMap.finrank_range_of_inj (isoFrame_injective hv)] at hdim
    exact ⟨m,hm,by simpa using hdim,V,hv,hrv,ho,hsum⟩

end Release007.Harmonic
