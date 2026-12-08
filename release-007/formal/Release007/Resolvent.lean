import Release007.Foundations
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Units

/-! # Extract all powers from a one-sided matrix resolvent identity

The auxiliary in §5.2 isolates all words, so it suffices to place all positive
resolvent parameters on the *same* ray. No unproved analytic continuation or
multivariate power-series theorem is used here.
-/
open scoped Matrix Topology BigOperators
open Filter
noncomputable section
namespace Release007.Harmonic

variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def pencil (A : Operator D) (t : ℝ) : Operator D := 1 + (t : ℂ) • A
def inversePencil (A : Operator D) (t : ℝ) : Operator D := (pencil A t)⁻¹

omit [Fintype D] in
@[simp] theorem pencil_zero (A : Operator D) : pencil A 0 = 1 := by simp [pencil]
@[simp] theorem inversePencil_zero (A : Operator D) : inversePencil A 0 = 1 := by simp [inversePencil]

omit [Fintype D] in
lemma pencil_continuous (A : Operator D) : Continuous (pencil A) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

lemma pencil_eventually_unit (A : Operator D) : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (pencil A t).det := by
  have h : Tendsto (fun t => (pencil A t).det) (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa using ((pencil_continuous A).matrix_det.continuousAt (x := 0)).tendsto
  exact (h.eventually_ne one_ne_zero).mono fun _ hn => isUnit_iff_ne_zero.mpr hn

lemma inversePencil_continuousAt (A : Operator D) : ContinuousAt (inversePencil A) 0 := by
  unfold inversePencil
  apply (continuousAt_matrix_inv (pencil A 0) ?_).comp (pencil_continuous A).continuousAt
  simp only [pencil_zero, Matrix.det_one]
  exact (show ContinuousAt Ring.inverse ((1 : ℂˣ) : ℂ) from NormedRing.inverse_continuousAt _)

lemma res_mul (A : Operator D) (u : D → ℂ) {t : ℝ} (h : IsUnit (pencil A t).det) :
    inversePencil A t *ᵥ u + (t : ℂ) • (inversePencil A t *ᵥ (A *ᵥ u)) = u := by
  have H := congrArg (fun B : Operator D => B *ᵥ u) (Matrix.nonsing_inv_mul (pencil A t) h)
  simpa only [← Matrix.mulVec_mulVec, pencil, Matrix.one_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul, inversePencil] using H

/-- Equality tested on exactly one positive ray as it approaches zero. -/
def RayEq (A : Operator D) (B : Operator E) (L : Matrix E D ℂ) (u : D → ℂ) (w : E → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), L *ᵥ (inversePencil A t *ᵥ u) = inversePencil B t *ᵥ w

theorem rayEq_at_zero {A : Operator D} {B : Operator E} {L : Matrix E D ℂ}
    {u : D → ℂ} {w : E → ℂ} (h : RayEq A B L u w) : L *ᵥ u = w := by
  have evA : Continuous (fun M : Operator D => M *ᵥ u) := continuous_id.matrix_mulVec continuous_const
  have evB : Continuous (fun M : Operator E => M *ᵥ w) := continuous_id.matrix_mulVec continuous_const
  have evL : Continuous (fun z : D → ℂ => L *ᵥ z) := continuous_const.matrix_mulVec continuous_id
  have left : ContinuousAt (fun t => L *ᵥ (inversePencil A t *ᵥ u)) 0 :=
    evL.continuousAt.comp (evA.continuousAt.comp (inversePencil_continuousAt A))
  have right : ContinuousAt (fun t => inversePencil B t *ᵥ w) 0 :=
    evB.continuousAt.comp (inversePencil_continuousAt B)
  simpa only [inversePencil_zero, Matrix.one_mulVec] using
    (tendsto_nhds_unique_of_eventuallyEq (left.tendsto.mono_left nhdsWithin_le_nhds)
      (right.tendsto.mono_left nhdsWithin_le_nhds) h)

theorem rayEq_shift {A : Operator D} {B : Operator E} {L : Matrix E D ℂ}
    {u : D → ℂ} {w : E → ℂ} (h : RayEq A B L u w) :
    RayEq A B L (A *ᵥ u) (B *ᵥ w) := by
  have h0 := rayEq_at_zero h
  filter_upwards [h, (pencil_eventually_unit A).filter_mono nhdsWithin_le_nhds,
    (pencil_eventually_unit B).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t he ha hb ht
  have h1 := congrArg (fun z => L *ᵥ z) (res_mul A u ha)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, he, h0] at h1
  have h2 := res_mul B w hb
  have hs := add_left_cancel (h1.trans h2.symm)
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  exact (smul_right_injective _ ht') hs

/-- Resolvent intertwinement on the positive ray yields the exact intertwining
identity on the vacuum orbit at *every* power, with no global intertwining
assumption on the operators. -/
theorem rayEq_powers {A : Operator D} {B : Operator E} {L : Matrix E D ℂ}
    {u : D → ℂ} {w : E → ℂ} (h : RayEq A B L u w) (n : ℕ) :
    L *ᵥ (A ^ n *ᵥ u) = B ^ n *ᵥ w := by
  have hh : ∀ k : ℕ, RayEq A B L (A ^ k *ᵥ u) (B ^ k *ᵥ w) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, Matrix.one_mulVec] using h
    | succ k ih => simpa only [pow_succ', ← Matrix.mulVec_mulVec] using rayEq_shift ih
  exact rayEq_at_zero (hh n)

end Release007.Harmonic

