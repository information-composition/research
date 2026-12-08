import Release007.InductionSingularShort
import Release007.InductionFrames
import Release007.InductionShortChannel
import Release007.InvariantSupport

/-! §8.2: honest simultaneous faithful restriction on a common invariant
subspace of singular, noncommuting returned states. The frame is drawn from the
actual range intersection; individual states are *shorted*, not merely compressed. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {I X Y J D F : Type*} [Fintype X] [Fintype Y] [Fintype J]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def frameK (U : Matrix D F ℂ) (K : Kraus X Y J D) : Kraus X Y J F :=
  fun x y j => Uᴴ*K x y j*U

theorem frame_intertwines (U : Matrix D F ℂ) (Z : Operator D) (hu : Uᴴ*U=1)
    (hi : ∀ v ∈ LinearMap.range U.mulVecLin, Z *ᵥ v ∈ LinearMap.range U.mulVecLin) :
    U*(Uᴴ*Z*U)=Z*U := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (U*(Uᴴ*Z*U)) *ᵥ x = (Z*U) *ᵥ x
  have hh := isoFrame_project hu (hi (U *ᵥ x) ⟨x,rfl⟩)
  simpa only [← mulVec_mulVec] using hh

/-- TP survives restricting to an invariant isometric frame, without assuming the
ambient orthogonal complement is invariant. -/
theorem tp_frameK (U : Matrix D F ℂ) (K : Kraus X Y J D) (hu : Uᴴ*U=1)
    (htp : TP K) (hint : ∀ x y j, U * frameK U K x y j = K x y j * U) : TP (frameK U K) := by
  intro x
  have he (y : Y) (j : J) :
      (frameK U K x y j)ᴴ*frameK U K x y j = Uᴴ*((K x y j)ᴴ*K x y j)*U := by
    let T := frameK U K x y j
    calc
      _ = (U*T)ᴴ*(U*T) := by
        rw [conjTranspose_mul]
        calc
          _ = Tᴴ*(Uᴴ*U)*T := by rw [hu,Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = (K x y j*U)ᴴ*(K x y j*U) := by rw [show U*T=K x y j*U from hint x y j]
      _ = _ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp only [effect,he,← Matrix.sum_mul,← Matrix.mul_sum]
  change Uᴴ * effect K x * U = 1
  rw [htp x,Matrix.mul_one,hu]

private def frameEmbed (U : Matrix D F ℂ) : Operator F →ₗ[ℂ] Operator D where
  toFun Z := U*Z*Uᴴ
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by simp [Matrix.smul_mul,Matrix.mul_smul]

private theorem frame_branch (U : Matrix D F ℂ) (K : Operator D) (T H : Operator F)
    (hint : U*T=K*U) : K*(U*H*Uᴴ)*Kᴴ = U*(T*H*Tᴴ)*Uᴴ := by
  calc
    _ = (K*U)*H*(K*U)ᴴ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = (U*T)*H*(U*T)ᴴ := by rw [hint]
    _ = _ := by simp only [conjTranspose_mul,Matrix.mul_assoc]

private theorem raw_short_return (U : Matrix D F ℂ) (K : Kraus X Y J D) (T : Kraus X Y J F)
    (A : Operator D) (H : Operator F) (p : X → ℝ) (q : Y → ℝ)
    (hT : TP T) (htr : ∀ x y j, U*T x y j = K x y j*U)
    (hp : ∀ x, 0 ≤ p x) (hm : (∑ x, p x) = ∑ y, q y)
    (hreturn : ∀ y, (∑ x, ∑ j,(p x:ℂ) • (K x y j*A*(K x y j)ᴴ)) = (q y:ℂ) • A)
    (hlo : (A-U*H*Uᴴ).PosSemidef)
    (hsup : ∀ (c : ℂ) (Z : Operator F), (c • A-U*Z*Uᴴ).PosSemidef → (c • H-Z).PosSemidef) :
    ∀ y, (∑ x, ∑ j,(p x:ℂ) • (T x y j*H*(T x y j)ᴴ)) = (q y:ℂ) • H := by
  apply exact_of_psd_trace_balance
  · intro y
    apply hsup
    change ((q y:ℂ) • A - frameEmbed U (∑ x, ∑ j,(p x:ℂ) • (T x y j*H*(T x y j)ᴴ))).PosSemidef
    rw [← hreturn y]
    simp_rw [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
    apply Matrix.posSemidef_sum
    intro x _
    apply Matrix.posSemidef_sum
    intro j _
    apply PosSemidef.smul _ (Complex.zero_le_real.mpr (hp x))
    change (K x y j*A*(K x y j)ᴴ - U*(T x y j*H*(T x y j)ᴴ)*Uᴴ).PosSemidef
    rw [← frame_branch U (K x y j) (T x y j) H (htr x y j),← Matrix.sub_mul,← Matrix.mul_sub]
    exact hlo.mul_mul_conjTranspose_same _
  · rw [tp_trace_return T hT]
    simp_rw [trace_smul,smul_eq_mul,← Finset.sum_mul]
    congr 1
    exact_mod_cast hm

/-- Actual quantum face model. Starting only with the paper's original normalized
data and a nonempty face, it constructs a *single* positive-dimensional frame,
a TP kernel on that frame, and faithful normalized conditional states with exact
product return on every face hypothesis. No facewise quantum data is assumed. -/
theorem faithful_quantum_face (P : Table I X) (Q : Table I Y) (τ : I → Operator D)
    (K : Kraus X Y J D) (hp : Positive P) (hnp : Normalized P) (hnq : Normalized Q)
    (hτ : ∀ i, Density (τ i)) (htp : TP K) (hret : ProductReturn P Q τ K)
    (L : Finset I) (hl : L ∈ quantumNerve τ) :
    ∃ n : ℕ, 0 < n ∧ ∃ (σ : {i // i ∈ L} → Operator (Fin n)) (T : Kraus X Y J (Fin n)),
      (∀ i, Density (σ i)) ∧ (∀ i, (σ i).PosDef) ∧ TP T ∧
        ProductReturn (fun i : {i // i ∈ L} => P i) (fun i : {i // i ∈ L} => Q i) σ T := by
  classical
  let M : Submodule ℂ (D → ℂ) := ⨅ i : {i // i ∈ L}, operatorSupport (τ i)
  have hM (v : D → ℂ) : v ∈ M ↔ ∀ i ∈ L, v ∈ operatorSupport (τ i) := by
    constructor
    · intro h i hi
      exact ((Submodule.mem_iInf _).mp h) ⟨i,hi⟩
    · intro h
      exact (Submodule.mem_iInf _).mpr (fun i => h i i.property)
  obtain ⟨_,v,hv,hs⟩ := hl
  have hne : M ≠ ⊥ := by
    intro h0
    have hh := (hM v).mpr hs
    rw [h0] at hh
    exact hv hh
  obtain ⟨n,hn,U,hu,hr⟩ := exists_isoFrame M hne
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let T := frameK U K
  have htr (x y j) : U*T x y j=K x y j*U := by
    apply frame_intertwines _ _ hu
    intro w hw
    rw [hr] at hw ⊢
    exact (hM _).mpr (kraus_face_invariant hp (fun i => (hτ i).1) hret L x y j ((hM _).mp hw))
  have ht : TP T := tp_frameK U K hu htp htr
  have hcol (i : {i // i ∈ L}) (j : Fin n) : U.col j ∈ operatorSupport (τ i) := by
    have hh : U.col j ∈ LinearMap.range U.mulVecLin :=
      ⟨Pi.single j 1,by simp [mulVecLin_apply,mulVec_single_one]⟩
    exact (hM _).mp (hr ▸ hh) i i.property
  choose H hpd hlo hsup using fun (i : {i // i ∈ L}) =>
    singular_short (τ i) (hτ i).1 U (isoFrame_injective hu) (hcol i)
  have hex (i : {i // i ∈ L}) := raw_short_return U K T (τ i) (H i) (P i) (Q i)
    ht htr (fun x => (hp i x).le) ((hnp i).trans (hnq i).symm) (hret i) (hlo i) (hsup i)
  let c := fun (i : {i // i ∈ L}) => (H i).trace⁻¹
  have htrace (i : {i // i ∈ L}) : 0 < (H i).trace := (hpd i).trace_pos
  have hd (i : {i // i ∈ L}) : (c i • H i).PosDef := (hpd i).smul (inv_pos.mpr (htrace i))
  refine ⟨n,hn,fun i => c i • H i,T,fun i => ⟨(hd i).posSemidef,?_⟩,hd,ht,?_⟩
  · simp [trace_smul,c,smul_eq_mul,(htrace i).ne']
  · intro i y
    have hh := congrArg (fun Z : Operator (Fin n) => c i • Z) (hex i y)
    simp only [Finset.smul_sum] at hh
    simpa only [Matrix.mul_smul,Matrix.smul_mul,smul_comm (c i)] using hh

end Release007.Induction
#print axioms Release007.Induction.faithful_quantum_face