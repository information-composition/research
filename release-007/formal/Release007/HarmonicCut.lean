import Release007.HarmonicFrames
/-! # Actual Kraus maps on selected and residual prefix spaces (§5.3) -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Harmonic
open Release007.Induction (isoFrame_injective isoFrame_project)
variable {D E F G : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

def cutK (U : Matrix D F ℂ) (V : Matrix E G ℂ) (K : Matrix E D ℂ) : Matrix G F ℂ := Vᴴ*K*U

def perpProject (V : Matrix E G ℂ) : Operator E := 1 - V*Vᴴ

omit [Fintype E] [DecidableEq G] in
lemma perp_hermitian (V : Matrix E G ℂ) : (perpProject V).IsHermitian := by
  simp [perpProject,Matrix.IsHermitian,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul]

lemma perp_idempotent (V : Matrix E G ℂ) (hv : Vᴴ*V=1) :
    perpProject V * perpProject V = perpProject V := by
  have hsq : (V*Vᴴ)*(V*Vᴴ)=V*Vᴴ := by rw [← Matrix.mul_assoc _ V Vᴴ,Matrix.mul_assoc V Vᴴ V,hv,Matrix.mul_one]
  simp only [perpProject,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hsq]
  abel

lemma perp_psd (V : Matrix E G ℂ) (hv : Vᴴ*V=1) : (perpProject V).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (perpProject V)
  rwa [(perp_hermitian V).eq,perp_idempotent V hv] at h

omit [DecidableEq E] [DecidableEq G] in
/-- The pulled-back target prefix lives in the input prefix. This is the
matrix equality needed to delete unselected columns in every state equation,
without claiming that the state matrices reduce the selected space. -/
lemma cut_adjoint (U : Matrix D F ℂ) (V : Matrix E G ℂ) (K : Matrix E D ℂ) (hu : Uᴴ*U=1)
    (hpull : ∀ x, Kᴴ *ᵥ (V *ᵥ x) ∈ LinearMap.range U.mulVecLin) :
    U*(cutK U V K)ᴴ=Kᴴ*V ∧ cutK U V K * Uᴴ=Vᴴ*K := by
  have he : U*(cutK U V K)ᴴ=Kᴴ*V := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have h := isoFrame_project hu (hpull x)
    simpa only [cutK,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,←Matrix.mulVec_mulVec] using h
  refine ⟨he,?_⟩
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose he

lemma cut_state (U : Matrix D F ℂ) (V : Matrix E G ℂ) (K : Matrix E D ℂ) (hu : Uᴴ*U=1)
    (hpull : ∀ x, Kᴴ *ᵥ (V *ᵥ x) ∈ LinearMap.range U.mulVecLin) (H : Operator D) :
    cutK U V K * (Uᴴ*H*U) * (cutK U V K)ᴴ = Vᴴ*(K*H*Kᴴ)*V := by
  obtain ⟨h₁,h₂⟩ := cut_adjoint U V K hu hpull
  calc
    _ = (cutK U V K*Uᴴ)*H*(U*(cutK U V K)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₁,h₂];simp only [Matrix.mul_assoc]

omit [DecidableEq D] [Fintype F] [DecidableEq F] in
/-- The capacity of one pulled-back branch splits exactly into the kept
Kraus effect plus a PSD squared leakage map. -/
lemma cut_effect (U : Matrix D F ℂ) (V : Matrix E G ℂ) (K : Matrix E D ℂ) (hv : Vᴴ*V=1) :
    Uᴴ*(Kᴴ*K)*U = (cutK U V K)ᴴ*cutK U V K +
      (perpProject V*K*U)ᴴ*(perpProject V*K*U) := by
  let P := perpProject V
  have hh : Pᴴ=P := (perp_hermitian V).eq
  have he : P*P=P := perp_idempotent V hv
  have eq : (P*K*U)ᴴ*(P*K*U)=Uᴴ*Kᴴ*P*K*U := by
    simp only [Matrix.conjTranspose_mul,hh,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P,he]
  rw [eq]
  simp only [cutK,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,P,perpProject,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
  abel

/-- Exact equations across all sources give exact equations for the selected
actual Kraus matrices. Source Hilbert and prefix dimensions may vary per branch. -/
theorem actual_cut_equation {I : Type*} [Fintype I] {D F : I → Type*}
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]
    (U : (i:I) → Matrix (D i) (F i) ℂ) (V : Matrix E G ℂ) (K : (i:I) → Matrix E (D i) ℂ)
    (hu : ∀ i,(U i)ᴴ*U i=1) (hp : ∀ i x, (K i)ᴴ*ᵥ (V*ᵥx) ∈ LinearMap.range (U i).mulVecLin)
    (H : (i:I) → Operator (D i)) (B : Operator E) (hB : ∑ i, K i*H i*(K i)ᴴ=B) :
    ∑ i,cutK (U i) V (K i) * ((U i)ᴴ*H i*U i) * (cutK (U i) V (K i))ᴴ = Vᴴ*B*V := by
  simp_rw [cut_state _ V _ (hu _) (hp _)]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,hB]

section Effect
variable {I : Type*} [Fintype I] {E G : I → Type*}
  [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] [∀ i,Fintype (G i)] [∀ i,DecidableEq (G i)]

theorem cut_defect (U : Matrix D F ℂ) (V : (i:I) → Matrix (E i) (G i) ℂ)
    (K : (i:I) → Matrix (E i) D ℂ) (hu : Uᴴ*U=1) (hv : ∀ i,(V i)ᴴ*V i=1) :
    (1:Operator F) - ∑ i,(cutK U (V i) (K i))ᴴ * cutK U (V i) (K i) =
      Uᴴ * (1-∑ i,(K i)ᴴ*K i) * U +
      ∑ i,(perpProject (V i)*K i*U)ᴴ*(perpProject (V i)*K i*U) := by
  have he : Uᴴ*(∑ i,(K i)ᴴ*K i)*U = (∑ i,(cutK U (V i) (K i))ᴴ*cutK U (V i) (K i)) +
      ∑ i,(perpProject (V i)*K i*U)ᴴ*(perpProject (V i)*K i*U) := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    simp_rw [cut_effect U _ _ (hv _)]
    rw [Finset.sum_add_distrib]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hu,he]
  abel

theorem cut_tni (U : Matrix D F ℂ) (V : (i:I) → Matrix (E i) (G i) ℂ)
    (K : (i:I) → Matrix (E i) D ℂ) (hu : Uᴴ*U=1) (hv : ∀ i,(V i)ᴴ*V i=1)
    (hT : (1-∑ i,(K i)ᴴ*K i).PosSemidef) :
    ((1:Operator F) - ∑ i,(cutK U (V i) (K i))ᴴ*cutK U (V i) (K i)).PosSemidef := by
  rw [cut_defect U V K hu hv]
  exact (hT.conjTranspose_mul_mul_same U).add
    (Matrix.posSemidef_sum Finset.univ (fun i _ => Matrix.posSemidef_conjTranspose_mul_self _))

/-- If the cut instrument saturates capacity, no original branch takes any
selected input direction into its unselected output complement. -/
theorem cut_saturated (U : Matrix D F ℂ) (V : (i:I) → Matrix (E i) (G i) ℂ)
    (K : (i:I) → Matrix (E i) D ℂ) (hu : Uᴴ*U=1) (hv : ∀ i,(V i)ᴴ*V i=1)
    (hT : (1-∑ i,(K i)ᴴ*K i).PosSemidef)
    (htp : ∑ i,(cutK U (V i) (K i))ᴴ*cutK U (V i) (K i)=1) (i : I) :
    K i*U = V i*cutK U (V i) (K i) := by
  let L := fun i : I => perpProject (V i)*K i*U
  let S := Uᴴ * (1-∑ i,(K i)ᴴ*K i) * U
  have eq := cut_defect U V K hu hv
  rw [htp,sub_self] at eq
  change 0 = S + ∑ i,(L i)ᴴ*L i at eq
  have hpos : 0≤S := (hT.conjTranspose_mul_mul_same U).nonneg
  have hi (k : I) : 0 ≤ (L k)ᴴ*L k := (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hle : (L i)ᴴ*L i ≤ ∑ k,(L k)ᴴ*L k :=
    Finset.single_le_sum (fun k _ => hi k) (Finset.mem_univ i)
  have hzero : (L i)ᴴ*L i=0 := le_antisymm
    (hle.trans ((le_add_of_nonneg_left hpos).trans_eq eq.symm)) (hi i)
  have hl := Matrix.conjTranspose_mul_self_eq_zero.mp hzero
  change (1 - V i*(V i)ᴴ)*K i*U=0 at hl
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul] at hl
  simpa only [cutK,Matrix.mul_assoc] using sub_eq_zero.mp hl
end Effect

/-- Given saturation on the selected input, the complementary output has a
valid adjoint pullback into the complementary input. Therefore the previous
actual-cut equation applies recursively to every state on the residual. -/
theorem residual_pullback {F' G' : Type*} [Fintype F'] [Fintype G'] (U : Matrix D F ℂ)
    (U' : Matrix D F' ℂ) (V : Matrix E G ℂ) (V' : Matrix E G' ℂ) (K : Matrix E D ℂ)
    (L : Matrix G F ℂ) (hforward : K*U=V*L) (hr : LinearMap.range U'.mulVecLin = LinearMap.ker Uᴴ.mulVecLin)
    (horth : Vᴴ*V'=0) (x : G' → ℂ) : Kᴴ *ᵥ (V' *ᵥ x) ∈ LinearMap.range U'.mulVecLin := by
  have he := congrArg Matrix.conjTranspose hforward
  simp only [Matrix.conjTranspose_mul] at he
  rw [hr]
  change Uᴴ *ᵥ (Kᴴ *ᵥ (V' *ᵥ x))=0
  rw [Matrix.mulVec_mulVec _ Uᴴ Kᴴ,he,Matrix.mulVec_mulVec,Matrix.mul_assoc,horth,Matrix.mul_zero,Matrix.zero_mulVec]

end Release007.Harmonic
