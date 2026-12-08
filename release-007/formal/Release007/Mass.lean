import Release007.Foundations
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Basic

/-! # Trace defects, single-state readout, and mass rigidity in (1)
The single-state readout generally *depends on the hypothesis*. Replacing it by
one shared classical kernel without further hypotheses would be invalid.
-/
open scoped ComplexOrder Matrix MatrixOrder BigOperators
noncomputable section
namespace Release007

theorem traceProduct_nonneg [Fintype D] {A B : Operator D}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (B * A).trace := by
  classical
  obtain ⟨V,rfl⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := A)).mp hA.nonneg
  change 0 ≤ (B * (V.conjTranspose * V)).trace
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (hB.mul_mul_conjTranspose_same _).trace_nonneg

/-- A faithful state detects every nonzero positive capacity defect, not only
diagonal defects. The direction `trace = 0 ⇒ B = 0` needs full rank. -/
theorem re_traceProduct_zero_iff [Fintype D] [DecidableEq D] {A B : Operator D}
    (hA : A.PosDef) (hB : B.PosSemidef) : (B * A).trace.re = 0 ↔ B = 0 := by
  constructor
  · intro hz
    have hz' : (B * A).trace = 0 := by
      apply Complex.ext
      · simpa using hz
      · exact (Complex.nonneg_iff.mp (traceProduct_nonneg hA.posSemidef hB)).2.symm
    obtain ⟨V,hV,hEq⟩ := (CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self (a := A)).mp hA.isStrictlyPositive
    change A = V.conjTranspose * V at hEq
    rw [hEq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle] at hz'
    have hzero := (hB.mul_mul_conjTranspose_same V).trace_eq_zero_iff.mp hz'
    have hu : IsUnit V.conjTranspose := hV.star
    have hl : V * B = 0 := hu.mul_right_cancel (by simpa using hzero)
    exact hV.mul_left_cancel (by simpa using hl)
  · rintro rfl
    simp

/-- Classical transition probabilities if the input quantum state is fixed to `T`. -/
def stateKernel [Fintype D] [Fintype V] (T : Operator D) (K : Kraus X Y V D) (x : X) (y : Y) : ℝ :=
  ∑ v, (K x y v * T * (K x y v).conjTranspose).trace.re

theorem stateKernel_nonneg [Fintype D] [Fintype V] {T : Operator D} (h : T.PosSemidef)
    (K : Kraus X Y V D) (x : X) (y : Y) : 0 ≤ stateKernel T K x y := by
  apply Finset.sum_nonneg
  intro v _
  exact (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same (K x y v)).trace_nonneg).1

theorem stateKernel_total [Fintype D] [Fintype V] [Fintype Y] (T : Operator D) (K : Kraus X Y V D) (x : X) :
    ∑ y, stateKernel T K x y = ((effect K x) * T).trace.re := by
  simp only [stateKernel, effect, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.trace_mul_cycle]

theorem defect_weight [Fintype D] [DecidableEq D] [Fintype V] [Fintype Y]
    {T : Operator D} (hden : Density T) (K : Kraus X Y V D) (x : X) :
    (((1 : Operator D) - effect K x) * T).trace.re = 1 - ∑ y, stateKernel T K x y := by
  rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re, hden.2, Complex.one_re, stateKernel_total]

theorem stateKernel_substochastic [Fintype D] [DecidableEq D] [Fintype V] [Fintype Y]
    {T : Operator D} {K : Kraus X Y V D} (hden : Density T) (h : TNI K) :
    Substochastic (stateKernel T K) := by
  refine ⟨stateKernel_nonneg hden.1 K,fun x => ?_⟩
  have hpos := (Complex.nonneg_iff.mp (traceProduct_nonneg hden.1 (h x))).1
  rwa [defect_weight hden, sub_nonneg] at hpos

theorem stateKernel_stochastic [Fintype D] [DecidableEq D] [Fintype V] [Fintype Y]
    {T : Operator D} {K : Kraus X Y V D} (hden : Density T) (h : TP K) :
    Stochastic (stateKernel T K) := by
  refine ⟨stateKernel_nonneg hden.1 K,fun x => ?_⟩
  rw [stateKernel_total, h x, one_mul, hden.2, Complex.one_re]

/-- Taking the trace of (1) yields a row-specific, generally not shared, kernel. -/
theorem stateKernel_row [Fintype D] [Fintype V] [Fintype X] {τ : I → Operator D}
    {P : Table I X} {Q : Table I Y} {K : Kraus X Y V D}
    (hden : ∀ i, Density (τ i)) (hex : ProductReturn P Q τ K) (i : I) (y : Y) :
    ∑ x, P i x * stateKernel (τ i) K x y = Q i y := by
  have eq := congrArg (fun M : Operator D => M.trace.re) (hex i y)
  simpa only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, (hden i).2, Complex.one_re, mul_one, stateKernel, Finset.mul_sum] using eq

theorem raw_row_bound [Fintype D] [DecidableEq D] [Fintype V] [Fintype X] [Fintype Y]
    {τ : I → Operator D} {P : Table I X} {Q : Table I Y} {K : Kraus X Y V D}
    (hp : Nonnegative P) (hden : ∀ i, Density (τ i)) (htni : TNI K)
    (hex : ProductReturn P Q τ K) (i : I) : ∑ y, Q i y ≤ ∑ x, P i x := by
  calc
    _ = ∑ y, ∑ x, P i x * stateKernel (τ i) K x y :=
      Finset.sum_congr rfl fun y _ => (stateKernel_row hden hex i y).symm
    _ = ∑ x, P i x * ∑ y, stateKernel (τ i) K x y := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ x, P i x := Finset.sum_le_sum fun x _ => by
      simpa using mul_le_mul_of_nonneg_left ((stateKernel_substochastic (hden i) htni).2 x) (hp i x)

/-- §2 ungraded mass dichotomy: a single saturated faithful row forces every
capacity defect to vanish; hence the given channel itself is trace preserving. -/
theorem tp_of_faithful_row_mass [Fintype D] [DecidableEq D] [Fintype V] [Fintype X] [Fintype Y]
    {τ : I → Operator D} {P : Table I X} {Q : Table I Y} {K : Kraus X Y V D}
    (hden : ∀ i, Density (τ i)) (htni : TNI K) (hex : ProductReturn P Q τ K)
    (i : I) (hp : ∀ x, 0 < P i x) (hfaith : (τ i).PosDef) (hm : ∑ x, P i x = ∑ y, Q i y) :
    TP K := by
  let p : Table Unit X := fun _ => P i
  let q : Table Unit Y := fun _ => Q i
  have hc : Converts p q (stateKernel (τ i) K) := fun _ y => stateKernel_row hden hex i y
  have hs := stochastic_of_mass_eq (stateKernel_substochastic (hden i) htni) hc () hp hm
  intro x
  have hzero := (re_traceProduct_zero_iff hfaith (htni x)).mp (by rw [defect_weight (hden i), hs.2 x, sub_self])
  exact (sub_eq_zero.mp hzero).symm

/-- §2 ungraded version: if not all rows are saturated, every loss is strict. -/
theorem quantum_mass_dichotomy [Fintype D] [DecidableEq D] [Fintype V] [Fintype X] [Fintype Y]
    {τ : I → Operator D} {P : Table I X} {Q : Table I Y} {K : Kraus X Y V D}
    (hp : Positive P) (hden : ∀ i, Density (τ i)) (hf : ∀ i, (τ i).PosDef) (htni : TNI K)
    (hex : ProductReturn P Q τ K) :
    (TP K ∧ ∀ i, ∑ x, P i x = ∑ y, Q i y) ∨ (∀ i, ∑ y, Q i y < ∑ x, P i x) := by
  classical
  by_cases h : ∃ i, ∑ x, P i x = ∑ y, Q i y
  · obtain ⟨i,hi⟩ := h
    have htp := tp_of_faithful_row_mass hden htni hex i (hp i) (hf i) hi
    refine Or.inl ⟨htp,fun j => ?_⟩
    calc
      ∑ x, P j x = ∑ x, P j x * ∑ y, stateKernel (τ j) K x y := by simp [(stateKernel_stochastic (hden j) htp).2]
      _ = ∑ y, Q j y := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => stateKernel_row hden hex j y)
  · refine Or.inr fun i => lt_of_le_of_ne (raw_row_bound (fun j x => (hp j x).le) hden htni hex i) ?_
    exact fun hn => h ⟨i,hn.symm⟩

end Release007
