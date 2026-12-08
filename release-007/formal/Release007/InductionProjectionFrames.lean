import Release007.InductionFrames

/-! Every orthogonal idempotent has an actual finite isometric frame,
including the rank-zero projector and empty ambient/coordinate spaces. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem projector_frame (P:Operator D) (hp:P.IsHermitian) (hp2:P*P=P) :
    ∃n:ℕ,∃U:Matrix D (Fin n) ℂ,Uᴴ*U=1 ∧ U*Uᴴ=P := by
  by_cases hh:LinearMap.range P.mulVecLin=⊥
  · have hP:P=0 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      change P *ᵥ x=(0:Operator D) *ᵥ x
      have hx : P *ᵥ x∈LinearMap.range P.mulVecLin:=⟨x,rfl⟩
      rw [hh,Submodule.mem_bot] at hx
      simpa only [Matrix.zero_mulVec] using hx
    refine ⟨0,0,Subsingleton.elim _ _,?_⟩
    simp [hP]
  obtain ⟨n,_,U,hu,hr⟩:=exists_isoFrame (LinearMap.range P.mulVecLin) hh
  have hPU:P*U=U := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (P*U) *ᵥ x =U *ᵥ x
    have hh' : U *ᵥ x∈LinearMap.range P.mulVecLin := hr ▸ (show U *ᵥ x∈LinearMap.range U.mulVecLin from ⟨x,rfl⟩)
    obtain ⟨v,hv⟩:=hh'
    change P *ᵥ v=U *ᵥ x at hv
    rw [←mulVec_mulVec,←hv,mulVec_mulVec,hp2]
  have hQP: (U*Uᴴ)*P=P := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change ((U*Uᴴ)*P) *ᵥ x=P *ᵥ x
    rw [←mulVec_mulVec]
    apply isoFrame_project hu
    rw [hr]
    exact ⟨x,rfl⟩
  have hPQ:=congrArg Matrix.conjTranspose hQP
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hp.eq] at hPQ
  exact ⟨n,U,hu,by calc U*Uᴴ=P*U*Uᴴ := by rw [hPU]
                         _=P := by simpa only [Matrix.mul_assoc] using hPQ⟩

end Release007.Induction
#print axioms Release007.Induction.projector_frame