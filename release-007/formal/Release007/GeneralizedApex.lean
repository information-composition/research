import Release007.HarmonicNormalize
import Mathlib.Analysis.Matrix.PosDef
/-! # Existence of the nonzero generalized top contact in (19) -/
noncomputable section
open scoped Matrix MatrixOrder BigOperators ComplexOrder
namespace Release007.Harmonic
variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]

/-- A positive top eigenvalue, a true Loewner upper bound and a nonzero
contact vector, all from strict positivity, not an eigenvalue oracle. -/
theorem eigen_apex {A : Operator D} (ha : A.PosDef) :
    ∃ M : ℝ, 0 < M ∧ (((M:ℂ) • (1 : Operator D))-A).PosSemidef ∧
      ∃ v : D → ℂ, v ≠ 0 ∧ (((M:ℂ) • (1 : Operator D))-A) *ᵥ v = 0 := by
  classical
  let t := ha.isHermitian.eigenvalues
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  let M := t i
  have hle (j : D) : t j ≤ M := hi j (Finset.mem_univ j)
  let U := ha.isHermitian.eigenvectorUnitary
  let A' := Matrix.diagonal (RCLike.ofReal ∘ t : D → ℂ)
  have hspec : A = Unitary.conjStarAlgAut ℂ _ U A' := ha.isHermitian.spectral_theorem
  have hdiag : ((M:ℂ) • (1:Operator D) - A').PosSemidef := by
    have eq : (M:ℂ) • (1:Operator D) - A' = Matrix.diagonal (fun j => ((M-t j : ℝ):ℂ)) := by
      ext a b
      by_cases h : a=b
      · subst b; simp [A']
      · simp [A',h]
    rw [eq]
    exact Matrix.PosSemidef.diagonal (fun j => Complex.zero_le_real.mpr (sub_nonneg.mpr (hle j)))
  refine ⟨M,ha.eigenvalues_pos i,?_,⇑(ha.isHermitian.eigenvectorBasis i),(WithLp.ofLp_eq_zero 2).ne.2 (ha.isHermitian.eigenvectorBasis.orthonormal.ne_zero i),?_⟩
  · let F := Unitary.conjStarAlgAut ℂ _ U
    have heq : (M:ℂ) • (1:Operator D) - A = F ((M:ℂ) • (1:Operator D)-A') := by
      rw [map_sub,map_smul,map_one,hspec]
    rw [heq]
    change ((U:Operator D) * _ * star (U:Operator D)).PosSemidef
    exact hdiag.mul_mul_conjTranspose_same _
  · rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,ha.isHermitian.mulVec_eigenvectorBasis]
    apply sub_eq_zero.mpr
    ext a
    change ((ha.isHermitian.eigenvalues i : ℝ) : ℂ) * _ = _
    rfl

/-- The spectral contact (19) in an arbitrary faithful metric. No choices of
diagonal basis or commutativity between G and H are needed. -/
theorem generalized_apex {G H : Operator D} (hg : G.PosDef) (hh : H.PosDef) :
    ∃ M : ℝ, 0 < M ∧ (((M:ℂ) • G)-H).PosSemidef ∧
      ∃ v : D → ℂ, v ≠ 0 ∧ (((M:ℂ) • G)-H) *ᵥ v = 0 := by
  classical
  obtain ⟨W,hW,heq⟩ := (CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self (a:=G)).mp hg.isStrictlyPositive
  change G = Wᴴ*W at heq
  obtain ⟨U,rfl⟩ := hW
  let V : Operator D := ↑(U⁻¹)
  have hvu : V * (U:Operator D) = 1 := U.inv_mul
  have huv : (U:Operator D) * V = 1 := U.mul_inv
  have hVU : (U:Operator D)ᴴ * Vᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hvu
  have hinj : Function.Injective V.mulVec := Matrix.mulVec_injective_of_isUnit (Units.isUnit U⁻¹)
  have hpd : (Vᴴ*H*V).PosDef := hh.conjTranspose_mul_mul_same hinj
  obtain ⟨M,hM,hsub,x,hx,hx0⟩ := eigen_apex hpd
  have iden : ((M:ℂ) • G-H) = (U:Operator D)ᴴ * ((M:ℂ) • (1:Operator D) - (Vᴴ*H*V)) * (U:Operator D) := by
    rw [heq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    simp only [Matrix.mul_assoc,hvu,Matrix.mul_one]
    rw [← Matrix.mul_assoc,hVU,Matrix.one_mul]
  refine ⟨M,hM,iden ▸ hsub.conjTranspose_mul_mul_same (U:Operator D),V *ᵥ x,?_,?_⟩
  · exact fun hz => hx (hinj (hz.trans (Matrix.mulVec_zero _).symm))
  · rw [iden,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,show (↑U : Operator D) *ᵥ (V *ᵥ x) = x by rw [Matrix.mulVec_mulVec,huv,Matrix.one_mulVec],hx0,Matrix.mulVec_zero]

end Release007.Harmonic
