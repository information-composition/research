import Release007.InductionShort
import Release007.Foundations
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A basis-independent finite-dimensional short. No adapted decompositions of
individual supports are assumed: the input matrix may be singular in ambient space.
The finite spectral inverse below is constructed from the matrix itself, with
zero spectral values sent to zero. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {D F : Type*} [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F]

/-- PSD reflexive inverses on the support exist for every PSD matrix, including zero. -/
theorem exists_psd_supportInverse (A : Operator D) (hA : A.PosSemidef) :
    ∃ T : Operator D, T.PosSemidef ∧ A*T*A = A ∧ T*A*T=T := by
  let U := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  let v : D → ℂ := fun i => (hA.isHermitian.eigenvalues i : ℂ)
  let w : D → ℂ := fun i => (v i)⁻¹
  have he : A = e (diagonal v) := hA.isHermitian.spectral_theorem
  have hw : (diagonal w).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    exact inv_nonneg.mpr (Complex.zero_le_real.mpr (hA.eigenvalues_nonneg i))
  have hd₁ : diagonal v * diagonal w * diagonal v = diagonal v := by
    simp_rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hz : v i = 0 <;> simp [w,hz]
  have hd₂ : diagonal w * diagonal v * diagonal w = diagonal w := by
    simp_rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hz : v i = 0 <;> simp [w,hz]
  refine ⟨e (diagonal w),?_,?_,?_⟩
  · simpa only [e,Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_eq_conjTranspose] using
      hw.mul_mul_conjTranspose_same (U : Operator D)
  · calc
      A * e (diagonal w) * A = e (diagonal v * diagonal w * diagonal v) := by rw [he]; simp only [map_mul]
      _ = A := (congrArg e hd₁).trans he.symm
  · calc
      e (diagonal w) * A * e (diagonal w) = e (diagonal w * diagonal v * diagonal w) := by rw [he]; simp only [map_mul]
      _ = e (diagonal w) := congrArg e hd₂

/-- A genuine positive definite compressed inverse on any full-column-rank frame
whose columns belong to the support. -/
theorem invGram_posDef (A T : Operator D) (U : Matrix D F ℂ) (hT : T.PosSemidef)
    (hframe : Function.Injective U.mulVec) (hfix : A*T*U = U) :
    (Uᴴ*T*U).PosDef := by
  have hg := hT.conjTranspose_mul_mul_same U
  refine PosDef.of_dotProduct_mulVec_pos hg.1 fun x hx => ?_
  have hux : U *ᵥ x ≠ 0 := fun hh => hx <| hframe ((mulVec_zero U).symm ▸ hh)
  have htf : T *ᵥ (U *ᵥ x) ≠ 0 := by
    intro hz
    apply hux
    calc
      U *ᵥ x = (A*T*U) *ᵥ x := by rw [hfix]
      _ = 0 := by simp only [← mulVec_mulVec,hz,mulVec_zero]
  have hh := lt_of_le_of_ne (hT.dotProduct_mulVec_nonneg (U *ᵥ x))
      (fun hz => htf ((hT.dotProduct_mulVec_zero_iff _).mp hz.symm))
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using hh

/-- Coordinate short and a domination certificate for a genuinely singular source.
The last inequality is homogeneous even for an arbitrary complex scalar c: only its
stated PSD premise is used. This linear compression is what makes the exact Kraus
comparison work without treating naive orthogonal compression as an exact return. -/
theorem singular_short (A : Operator D) (hA : A.PosSemidef) (U : Matrix D F ℂ)
    (hframe : Function.Injective U.mulVec) (hcols : ∀ j, U.col j ∈ operatorSupport A) :
    ∃ H : Operator F, H.PosDef ∧ (A-U*H*Uᴴ).PosSemidef ∧
      ∀ (c : ℂ) (Z : Operator F), (c • A-U*Z*Uᴴ).PosSemidef → (c • H-Z).PosSemidef := by
  obtain ⟨T,hT,hATA,hTAT⟩ := exists_psd_supportInverse A hA
  have hU : A*T*U = U := by
    ext i j
    obtain ⟨x,hx⟩ := hcols j
    change A *ᵥ x = U.col j at hx
    have hh : (A*T) *ᵥ (U.col j) = U.col j := by
      rw [← hx,mulVec_mulVec,hATA]
    exact congrFun hh i
  let G := Uᴴ*T*U
  have hG : G.PosDef := invGram_posDef A T U hT hframe hU
  let H := G⁻¹
  have hHG : H * G = 1 := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
  let L := H*Uᴴ*T
  have hLU : L*U=1 := by simpa only [L,G,Matrix.mul_assoc] using hHG
  have hLH : Lᴴ = T*U*H := by simp [L,conjTranspose_mul,hT.isHermitian.eq,hG.inv.isHermitian.eq,H,Matrix.mul_assoc]
  have hLAL : L*A*Lᴴ = H := by
    calc
      L*A*Lᴴ = H * (Uᴴ*(T*A*T)*U) * H := by rw [hLH]; simp only [L,Matrix.mul_assoc]
      _ = H := by rw [hTAT,show Uᴴ*T*U = G from rfl,hHG,one_mul]
  have htk : A*(Uᴴ*T)ᴴ = U := by
    simpa only [conjTranspose_mul,hT.isHermitian.eq,conjTranspose_conjTranspose,← Matrix.mul_assoc] using hU
  have hkt : (Uᴴ*T)*A=Uᴴ := by
    simpa only [conjTranspose_mul,hA.isHermitian.eq,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose htk
  have hblock : (fromBlocks A U Uᴴ G).PosSemidef := by
    have hb := hA.mul_mul_conjTranspose_same (fromRows (1:Operator D) (Uᴴ*T))
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul,fromRows_mul_fromCols] at hb
    simpa only [conjTranspose_one,one_mul,Matrix.mul_one,mul_one,htk,hkt,conjTranspose_mul,hT.isHermitian.eq,
      conjTranspose_conjTranspose,G,← Matrix.mul_assoc,hU] using hb
  refine ⟨H,hG.inv,?_,fun c Z hZ => ?_⟩
  · letI := hG.isUnit.invertible
    exact (PosDef.fromBlocks₂₂ A U hG).mp hblock
  · have hb := hZ.mul_mul_conjTranspose_same L
    have hh : L*(U*Z*Uᴴ)*Lᴴ=Z := by
      calc
        _ = (L*U)*Z*(L*U)ᴴ := by simp [conjTranspose_mul,Matrix.mul_assoc]
        _ = Z := by simp [hLU]
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hLAL,hh] using hb

end Release007.Induction

#print axioms Release007.Induction.singular_short