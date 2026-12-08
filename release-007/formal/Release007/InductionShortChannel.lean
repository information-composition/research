import Release007.InductionShort
import Release007.Foundations

/-! # §8.2: exact return of the Schur-shorted state in adapted block coordinates
Given the actual TP Kraus maps on a faithful support and invariance of the
intersection block (encoded as the zero lower-left block), the original
product-return equations imply exact product-return for the Schur short. -/
noncomputable section
namespace Release007.Induction

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def extendTopLinear : Matrix V V ℂ →ₗ[ℂ] Matrix (V ⊕ W) (V ⊕ W) ℂ where
  toFun := extendTop
  map_add' M N := by simp [extendTop, fromBlocks_add]
  map_smul' c M := by simp [extendTop, fromBlocks_smul]

private theorem scalar_short_bound (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ)
    (hD : D.PosDef) (q : ℝ) (hq : 0 < q) (Z : Matrix V V ℂ)
    (hb : ((q:ℂ) • fromBlocks A B Bᴴ D - extendTop (W:=W) Z).PosSemidef) :
    ((q:ℂ) • schurShort A B D - Z).PosSemidef := by
  have hc : (0:ℂ) < (q:ℂ) := Complex.zero_lt_real.mpr hq
  have h1 := hb.smul (inv_nonneg.mpr hc.le)
  have hx : (fromBlocks A B Bᴴ D - extendTop (W:=W) (((q:ℂ)⁻¹) • Z)).PosSemidef := by
    have hlin : extendTop (W:=W) ((q:ℂ)⁻¹ • Z) = (q:ℂ)⁻¹ • extendTop (W:=W) Z :=
      (extendTopLinear (V:=V) (W:=W)).map_smul _ _
    simpa only [hlin, smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h1
  have hz := ((short_maximal_iff A B D hD _).mp hx).smul hc.le
  simpa only [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using hz

/-- Conjugating an operator supported on the common block agrees with restriction first. -/
theorem conj_extendTop (U : Matrix V V ℂ) (E : Matrix V W ℂ) (H : Matrix W W ℂ)
    (Z : Matrix V V ℂ) :
    (fromBlocks U E 0 H) * extendTop (W:=W) Z * (fromBlocks U E 0 H)ᴴ =
      extendTop (W:=W) (U * Z * Uᴴ) := by
  simp [extendTop,fromBlocks_conjTranspose,fromBlocks_multiply]

/-- TP is inherited on the invariant common block; no false 'orthogonal compression
commutes with the converter' assumption is used. -/
theorem tp_upper_restriction {X Y J : Type*} [Fintype Y] [Fintype J]
    (U : Kraus X Y J V) (E : X → Y → J → Matrix V W ℂ) (H : Kraus X Y J W)
    (h : TP (fun x y j => fromBlocks (U x y j) (E x y j) 0 (H x y j))) : TP U := by
  intro x
  ext a b
  have he := congrFun (congrFun (h x) (Sum.inl a)) (Sum.inl b)
  simpa [effect,Matrix.sum_apply,fromBlocks_conjTranspose,fromBlocks_multiply,
         Matrix.one_apply] using he

/-- Total output trace of an arbitrary normalized-mass CP TP block kernel. -/
theorem tp_trace_return {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (U : Kraus X Y J V) (htp : TP U) (p : X → ℂ) (Z : Matrix V V ℂ) :
    (∑ y, ((∑ x, ∑ j,p x • (U x y j * Z * (U x y j)ᴴ))).trace) =
      (∑ x,p x) * Z.trace := by
  have hloc (x : X) : (∑ y, ∑ j, (U x y j * Z * (U x y j)ᴴ).trace) = Z.trace := by
    simp_rw [fun y j => Matrix.trace_mul_cycle (U x y j) Z (U x y j)ᴴ]
    simp_rw [← Matrix.trace_sum,← Finset.sum_mul]
    change (effect U x * Z).trace = Z.trace
    rw [htp x,one_mul]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hloc,Finset.sum_mul]

/-- Actual Schur-shorted exact comparison of a single raw row. The physical masses
need only match in total; positivity of q allows the maximality comparison to scale. -/
theorem schur_short_exact_return {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ)
    (hρ : (fromBlocks A B Bᴴ D).PosDef)
    (U : Kraus X Y J V) (E : X → Y → J → Matrix V W ℂ) (H : Kraus X Y J W)
    (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 < q y)
    (hMass : (∑ x, p x) = ∑ y, q y)
    (hTP : TP (fun x y j => fromBlocks (U x y j) (E x y j) 0 (H x y j)))
    (hEq : ∀ y, (∑ x, ∑ j, (p x:ℂ) •
        ((fromBlocks (U x y j) (E x y j) 0 (H x y j)) * (fromBlocks A B Bᴴ D) *
         (fromBlocks (U x y j) (E x y j) 0 (H x y j))ᴴ)) = (q y:ℂ) • fromBlocks A B Bᴴ D) :
    ∀ y, (∑ x, ∑ j, (p x:ℂ) • (U x y j * schurShort A B D * (U x y j)ᴴ)) =
      (q y:ℂ) • schurShort A B D := by
  let ρ := fromBlocks A B Bᴴ D
  let Z := schurShort A B D
  let K := fun x y j => fromBlocks (U x y j) (E x y j) 0 (H x y j)
  have hD := lowerCorner_posDef A B D hρ
  have hres : (ρ - extendTop (W:=W) Z).PosSemidef := extend_short_le A B D hD
  apply exact_of_psd_trace_balance
  · intro y
    apply scalar_short_bound A B D hD _ (hq y)
    change ((q y:ℂ) • ρ -
      extendTopLinear (W:=W) (∑ x, ∑ j, (p x:ℂ) • (U x y j * Z * (U x y j)ᴴ))).PosSemidef
    rw [show (q y:ℂ) • ρ = ∑ x, ∑ j,(p x:ℂ) • (K x y j * ρ * (K x y j)ᴴ) from (hEq y).symm]
    simp_rw [map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
    apply Matrix.posSemidef_sum
    intro x _
    apply Matrix.posSemidef_sum
    intro j _
    apply Matrix.PosSemidef.smul _ (Complex.zero_le_real.mpr (hp x))
    change (K x y j * ρ * (K x y j)ᴴ - extendTop (W:=W) (U x y j * Z * (U x y j)ᴴ)).PosSemidef
    rw [← conj_extendTop (U x y j) (E x y j) (H x y j) Z]
    change (K x y j * ρ * (K x y j)ᴴ - K x y j * extendTop (W:=W) Z * (K x y j)ᴴ).PosSemidef
    rw [← sub_mul,← mul_sub]
    exact hres.mul_mul_conjTranspose_same _
  · rw [tp_trace_return U (tp_upper_restriction U E H hTP)]
    simp_rw [Matrix.trace_smul,smul_eq_mul,← Finset.sum_mul]
    congr 1
    exact_mod_cast hMass

end Release007.Induction

#print axioms Release007.Induction.schur_short_exact_return
