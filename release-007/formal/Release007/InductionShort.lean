import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel

/-! Release 007 §8.2: Anderson–Trapp shorting and saturation, in adapted block coordinates.
    Positive matrices over ℂ, genuine PSD and PD order, no assumed shorting operator. -/
namespace Release007.Induction
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Embed the operator on the intersection block by zero on its orthogonal complement. -/
def extendTop (Z : Matrix V V ℂ) : Matrix (V ⊕ W) (V ⊕ W) ℂ :=
  fromBlocks Z 0 0 0

omit [DecidableEq V] [DecidableEq W] in
/-- A positive definite block matrix has a positive definite lower corner.
    This works even when the complement has dimension zero. -/
theorem lowerCorner_posDef (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ)
    (h : (fromBlocks A B Bᴴ D).PosDef) : D.PosDef := by
  have hHerm : D.IsHermitian := h.1.submatrix Sum.inr
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  let z : V ⊕ W → ℂ := Sum.elim 0 x
  have hz : z ≠ 0 := by
    intro he
    apply hx
    ext j
    exact congrFun he (Sum.inr j)
  have hstar : star z = Sum.elim (0 : V → ℂ) (star x) := by
    funext j
    cases j <;> simp [z]
  have hq := h.dotProduct_mulVec_pos hz
  rw [hstar] at hq
  simpa [z, fromBlocks_mulVec, sumElim_dotProduct_sumElim] using hq

/-- The Schur short of the upper-left state block. -/
noncomputable def schurShort (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ) :
    Matrix V V ℂ := A - B * D⁻¹ * Bᴴ

omit [DecidableEq V] in
/-- Loewner order universal property, for ALL candidate supported operators Z.
    This is stronger than dominance of PSD-supported candidates. -/
theorem short_maximal_iff (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ)
    (hD : D.PosDef) (Z : Matrix V V ℂ) :
    (fromBlocks A B Bᴴ D - extendTop (W:=W) Z).PosSemidef ↔
      (schurShort A B D - Z).PosSemidef := by
  letI := hD.isUnit.invertible
  have hsub : fromBlocks A B Bᴴ D - extendTop (W:=W) Z = fromBlocks (A-Z) B Bᴴ D := by
    ext i j
    cases i <;> cases j <;> simp [extendTop]
  rw [hsub, PosDef.fromBlocks₂₂ (A-Z) B hD]
  unfold schurShort
  abel_nf

omit [DecidableEq V] in
theorem extend_short_le (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ)
    (hD : D.PosDef) : (fromBlocks A B Bᴴ D - extendTop (W:=W) (schurShort A B D)).PosSemidef :=
  (short_maximal_iff A B D hD _).mpr (by simp [PosSemidef.zero])

theorem schurShort_posDef (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ)
    (h : (fromBlocks A B Bᴴ D).PosDef) : (schurShort A B D).PosDef := by
  have hD := lowerCorner_posDef A B D h
  letI := hD.isUnit.invertible
  letI := h.isUnit.invertible
  have hpsd := (PosDef.fromBlocks₂₂ A B hD).mp h.posSemidef
  apply hpsd.posDef_iff_isUnit.mpr
  letI := Matrix.invertibleOfFromBlocks₂₂Invertible A B Bᴴ D
  simpa [Matrix.invOf_eq_nonsing_inv] using (isUnit_of_invertible (A - B * ⅟D * Bᴴ))

omit [DecidableEq V] in
/-- A family of PSD output deficits with zero aggregate trace vanishes entrywise, so
    the shorted inequalities upgrade to exact output equations (paper §8.2). -/
theorem exact_of_psd_trace_balance {Y : Type*} [Fintype Y] (P Q : Y → Matrix V V ℂ)
    (hle : ∀ y, (Q y - P y).PosSemidef)
    (ht : (∑ y, (P y).trace) = ∑ y, (Q y).trace) : ∀ y, P y = Q y := by
  have hz : (∑ y, (Q y - P y).trace) = 0 := by
    simp_rw [trace_sub]
    rw [Finset.sum_sub_distrib, ht, sub_self]
  intro y
  have hz' : (Q y - P y).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => (hle z).trace_nonneg)).mp hz y (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((hle y).trace_eq_zero_iff.mp hz')).symm

end Release007.Induction

#print axioms Release007.Induction.short_maximal_iff
#print axioms Release007.Induction.schurShort_posDef
#print axioms Release007.Induction.exact_of_psd_trace_balance
