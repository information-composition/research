import Release007.HarmonicMaxBranch
import Release007.HarmonicCut
import Release007.HarmonicMetric
/-! # Tied prefixes inherit actual generators computed from their compressed states -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {D E F G : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

/-- If the generally non-Hermitian relative A⁻¹B preserves the selected
space, its restriction is the genuine relative of the positive compressed
matrices, even if A and B themselves do not reduce that space. -/
theorem relative_on_invariant_cut (A B:Operator D) (ha:A.PosDef) (U:Matrix D F ℂ) (hu:Uᴴ*U=1)
    (hi:∀x,(A⁻¹*B)*ᵥ(U*ᵥx)∈LinearMap.range U.mulVecLin) :
    (A⁻¹*B)*U=U*((Uᴴ*A*U)⁻¹*(Uᴴ*B*U)) := by
  have hf := ha.conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective hu)
  let R := A⁻¹*B
  let T := Uᴴ*R*U
  have h : U*T=R*U := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hh := Release007.Induction.isoFrame_project hu (hi x)
    simpa only [T,R,Matrix.mulVec_mulVec,Matrix.mul_assoc] using hh
  have hAR : A*R=B := by
    change A*(A⁻¹*B)=B
    rw [←Matrix.mul_assoc,right_inv_of_pd _ ha,Matrix.one_mul]
  have h' : (Uᴴ*A*U)*T=Uᴴ*B*U := calc
    _ = Uᴴ*(A*(U*T)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h,←Matrix.mul_assoc A R,hAR,← Matrix.mul_assoc]
  have i : T=(Uᴴ*A*U)⁻¹*(Uᴴ*B*U) := by
    rw [←h',←Matrix.mul_assoc,left_inv_of_pd _ hf,Matrix.one_mul]
  exact h.symm.trans (congrArg (fun S : Operator F => U*S) i)

theorem prefix_cut_invariant {J:Type*} [Fintype J] [DecidableEq J] (d:ℕ) (u:J→ℝ)
    (A:Option J→Operator D) (H:Operator D) (M:ℝ) (hm:TopHeight (normalizedMean d u A) H M)
    (hd:Module.finrank ℂ (D→ℂ)≤d) (U:Matrix D F ℂ)
    (hp:LinearMap.range U.mulVecLin=prefixSpace d u A H M) (j:J) (x:F→ℂ) :
    relative A j*ᵥ(U*ᵥx)∈LinearMap.range U.mulVecLin := by
  have hv : contact M (normalizedMean d u A) H ≠ ⊥ := by
    rintro he
    obtain ⟨v,hv,hk⟩ := hm.attained
    have hm':v∈contact M (normalizedMean d u A) H := hk
    exact hv (by simpa only [he,Submodule.mem_bot] using hm')
  rw [hp]
  apply wordStage_invariant _ _ hv hd j
  change U*ᵥx∈prefixSpace d u A H M
  rw [←hp]
  exact ⟨x,rfl⟩

/-- Transfer an actual branch intertwiner on a canonical prefix to its
rectangular cut Kraus matrix and the genuine cut denominator/anchor states. -/
theorem cut_inherits_physical_ratio (A B:Operator D) (C T:Operator E) (ha:A.PosDef) (hc:C.PosDef)
    (U:Matrix D F ℂ) (V:Matrix E G ℂ) (hu:Uᴴ*U=1) (hv:Vᴴ*V=1)
    (hi:∀x,(A⁻¹*B)*ᵥ(U*ᵥx)∈LinearMap.range U.mulVecLin)
    (ho:∀y,(C⁻¹*T)*ᵥ(V*ᵥy)∈LinearMap.range V.mulVecLin)
    (K:Matrix E D ℂ) (s:ℂ)
    (hp:∀y,Kᴴ*ᵥ(V*ᵥy)∈LinearMap.range U.mulVecLin)
    (hs:∀y,Kᴴ*ᵥ((C⁻¹*T)*ᵥ(V*ᵥy))=s • ((A⁻¹*B)*ᵥ(Kᴴ*ᵥ(V*ᵥy)))) :
    (cutK U V K)ᴴ*((Vᴴ*C*V)⁻¹*(Vᴴ*T*V))=s • (((Uᴴ*A*U)⁻¹*(Uᴴ*B*U))*(cutK U V K)ᴴ) := by
  let R := (Uᴴ*A*U)⁻¹*(Uᴴ*B*U)
  let S := (Vᴴ*C*V)⁻¹*(Vᴴ*T*V)
  let L := (cutK U V K)ᴴ
  have hp' : U*L=Kᴴ*V := (cut_adjoint U V K hu hp).1
  have hR : (A⁻¹*B)*U=U*R := relative_on_invariant_cut A B ha U hu hi
  have hS : (C⁻¹*T)*V=V*S := relative_on_invariant_cut C T hc V hv ho
  have hphys : Kᴴ*((C⁻¹*T)*V)=s • ((A⁻¹*B)*(Kᴴ*V)) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    simpa only [←Matrix.mulVec_mulVec,Matrix.smul_mulVec] using hs y
  have he : U*(L*S)=s • (U*(R*L)) := calc
    _ = Kᴴ*(V*S) := by rw [←Matrix.mul_assoc,hp',Matrix.mul_assoc]
    _ = _ := by rw [←hS,hphys,←hp',←Matrix.mul_assoc (A⁻¹*B),hR,Matrix.mul_assoc]
  have h2 := congrArg (fun Z: Matrix D G ℂ => Uᴴ*Z) he
  change L*S=s • (R*L)
  simpa only [Matrix.mul_smul,←Matrix.mul_assoc,hu,Matrix.one_mul] using h2

end Release007.Harmonic
