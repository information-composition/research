import Release007.InductionGraded
import Release007.Mass
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! Eq. (2) at full rectangular, heterogeneous incidence:
actual substochastic rowwise trace kernels; mass dichotomy for *all* faithful
rows from saturation of one row; and the completed one-hypothesis base of the
full Cartesian selected-grade theorem, with unchanged grade weights. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped ComplexOrder BigOperators Pointwise

variable {I G Z W : Type*} [Fintype Z] [Fintype W]

theorem traceTable_pos (H : Flags I G) : Positive (traceTable H) := by
  intro i c
  haveI : Nonempty (Fin (H.dim c)) := ⟨⟨0,H.dim_pos c⟩⟩
  exact (Complex.pos_iff.mp (H.faithful i c).trace_pos).1

def hBranch (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (i : I) (z : Z) (w : W) : ℝ :=
  ∑ j, (K z w j * H.block i (src z) * (K z w j)ᴴ).trace.re

theorem hBranch_nonneg (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (i : I) (z : Z) (w : W) :
    0 ≤ hBranch H src dst K i z w := by
  apply Finset.sum_nonneg
  intro j _
  exact (Complex.nonneg_iff.mp (((H.faithful i (src z)).posSemidef.mul_mul_conjTranspose_same _).trace_nonneg)).1

theorem hBranch_total (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (i : I) (z : Z) :
    ∑ w, hBranch H src dst K i z w = (hEffect H src dst K z * H.block i (src z)).trace.re := by
  simp only [hBranch,hEffect,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.trace_mul_cycle]

theorem hBranch_column_bound (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (hc : HTNI H src dst K) (i : I) (z : Z) :
    ∑ w, hBranch H src dst K i z w ≤ traceTable H i (src z) := by
  have h := (Complex.nonneg_iff.mp
    (traceProduct_nonneg (H.faithful i (src z)).posSemidef (hc z))).1
  simpa only [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,sub_nonneg,
    hBranch_total,traceTable] using h

theorem hBranch_row (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r)
    (h : HReturn H src dst p q K) (i : I) (w : W) :
    ∑ z,p i z * hBranch H src dst K i z w = q i w * traceTable H i (dst w) := by
  have hh := congrArg (fun A => (Matrix.trace A).re) (h i w)
  simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  simpa only [hBranch,traceTable,Finset.mul_sum] using hh

/-- Row-specific trace transition law: positivity, normalization budget and every
target equation. Generally it is row-dependent; it is a common converter for
one hypothesis, not a purported proof for arbitrary many rows. -/
theorem trace_scalarization (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r)
    (hc : HTNI H src dst K) (h : HReturn H src dst p q K) (i : I) :
    ∃ C : Z → W → ℝ, Substochastic C ∧
      ∀ w, (∑ z, (p i z * traceTable H i (src z)) * C z w) = q i w * traceTable H i (dst w) := by
  let C := fun z w => hBranch H src dst K i z w / traceTable H i (src z)
  have hp := traceTable_pos H
  refine ⟨C,⟨fun z w => div_nonneg (hBranch_nonneg H src dst K i z w) (hp i _).le,fun z => ?_⟩,fun w => ?_⟩
  · change (∑ w, hBranch H src dst K i z w / traceTable H i (src z)) ≤ 1
    rw [← Finset.sum_div]
    exact (div_le_one (hp i (src z))).mpr (hBranch_column_bound H src dst K hc i z)
  · calc
      _ = ∑ z,p i z * hBranch H src dst K i z w := by
        apply Finset.sum_congr rfl
        intro z _
        change p i z * traceTable H i (src z) * (_ / traceTable H i (src z)) = _
        field_simp [(hp i (src z)).ne']
      _ = _ := hBranch_row H src dst p q K h i w

/-- Mass identity underlying the dichotomy; no normalization of physical rows is used. -/
theorem heterogeneous_deficit (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r)
    (h : HReturn H src dst p q K) (i : I) :
    (∑ z,p i z * traceTable H i (src z)) - (∑ w,q i w * traceTable H i (dst w)) =
      ∑ z,p i z * (((1 : Operator (Fin (H.dim (src z)))) - hEffect H src dst K z) *
        H.block i (src z)).trace.re := by
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,mul_sub,
    Finset.sum_sub_distrib,traceTable,← hBranch_total]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hBranch_row H src dst p q K h]
  rfl

theorem tp_of_heterogeneous_row_tight (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r)
    (hc : HTNI H src dst K) (h : HReturn H src dst p q K) (i : I) (hp : ∀ z, 0 < p i z)
    (he : (∑ z,p i z * traceTable H i (src z)) = ∑ w,q i w * traceTable H i (dst w)) :
    HTP H src dst K := by
  have heq := (heterogeneous_deficit H src dst p q K h i).symm
  rw [he,sub_self] at heq
  intro z
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (fun z _ =>
    mul_nonneg (hp z).le (Complex.nonneg_iff.mp (traceProduct_nonneg (H.faithful i (src z)).posSemidef (hc z))).1)).mp heq z (Finset.mem_univ z)
  exact (sub_eq_zero.mp ((re_traceProduct_zero_iff (H.faithful i (src z)) (hc z)).mp
    ((mul_eq_zero.mp hzero).resolve_left (hp z).ne'))).symm

/-- All row gaps vanish (with TP), or *every* row has a strict deficit. -/
theorem heterogeneous_mass_dichotomy (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r)
    (hc : HTNI H src dst K) (h : HReturn H src dst p q K) (hp : Positive p) :
    (HTP H src dst K ∧ ∀ i, (∑ z,p i z*traceTable H i (src z)) = ∑ w,q i w*traceTable H i (dst w)) ∨
    ∀ i, (∑ w,q i w*traceTable H i (dst w)) < ∑ z,p i z*traceTable H i (src z) := by
  classical
  by_cases ht : HTP H src dst K
  · refine Or.inl ⟨ht,fun i => ?_⟩
    have hh := heterogeneous_deficit H src dst p q K h i
    have ht' (z : Z) : hEffect H src dst K z = 1 := ht z
    simpa [ht',sub_eq_zero] using hh
  · right
    intro i
    have hg := heterogeneous_deficit H src dst p q K h i
    have hnn : 0 ≤ (∑ z,p i z * traceTable H i (src z)) - ∑ w,q i w * traceTable H i (dst w) := by
      rw [hg]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (hp i z).le
        (Complex.nonneg_iff.mp (traceProduct_nonneg (H.faithful i (src z)).posSemidef (hc z))).1)
    exact lt_of_le_of_ne (sub_nonneg.mp hnn) (fun he => ht
      (tp_of_heterogeneous_row_tight H src dst p q K hc h i (hp i) he.symm))

end Release007.Graded
#print axioms Release007.Graded.heterogeneous_mass_dichotomy
#print axioms Release007.Graded.trace_scalarization