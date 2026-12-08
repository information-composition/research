import Release007.IntegratedHarmonic
import Mathlib.MeasureTheory.Group.Integral

/-! # §5.1: exact simultaneous homogeneity of the actual integrated family

In log-coordinates, independently scaling denominators is just translation,
not a formal claim about Jacobians. Uniformly scaling all parallel-sum
summands scales their actual matrix parallel sum.
-/
open MeasureTheory Filter
open scoped Matrix BigOperators ComplexOrder Kronecker Topology
noncomputable section
namespace Release007.Harmonic
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] {d : ℕ}

lemma inv_pos_scale (M : Operator D) (hm : M.PosDef) {c : ℝ} (hc : 0<c) :
    ((c : ℂ) • M)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • M⁻¹ := by
  letI : Invertible (c : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr hc.ne')
  rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hm.isUnit), invOf_eq_inv, Complex.ofReal_inv]

lemma parallel_uniform_scale {I : Type*} [Fintype I] [Nonempty I] (A : I → Operator D)
    (ha : ∀ j,(A j).PosDef) {c : ℝ} (hc : 0<c) :
    parallelSum (fun j => (c : ℂ) • A j) = (c : ℂ) • parallelSum A := by
  unfold parallelSum
  simp_rw [inv_pos_scale _ (ha _) hc]
  rw [← Finset.smul_sum,inv_pos_scale _ (inverseSum_pos A ha) (inv_pos.mpr hc),inv_inv]

def logShift (p : Option J → ℝ) (j : J) := Real.log (p none / p (some j))

def scaleFamily (p : Option J → ℝ) (A : Option J → Operator D) (k : Option J) :
    Operator D := (p k : ℂ) • A k

omit [Fintype D] [DecidableEq D] in
lemma translated_amp (p : Option J → ℝ) (hp : ∀ k,0<p k) (A : Option J → Operator D)
    (z : J → ℝ) (k : Option J) :
    amplified d (scaleFamily p A) (expParam z) k =
      (p none : ℂ) • amplified d A (expParam (z+logShift p)) k := by
  cases k with
  | none => exact Matrix.kronecker_smul ..
  | some j =>
    rw [amplified_exp_component,amplified_exp_component,scaleFamily,Matrix.kronecker_smul,smul_smul,smul_smul]
    congr 1
    change (Real.exp (-z j) : ℂ) * (p (some j) : ℂ) =
      (p none : ℂ) * (Real.exp (-(z j + Real.log (p none / p (some j)))) : ℂ)
    norm_cast
    rw [Real.exp_neg,Real.exp_neg,Real.exp_add,Real.exp_log (div_pos (hp _) (hp _))]
    field_simp [(hp none).ne',(hp (some j)).ne']

lemma kernel_translate (p : Option J → ℝ) (hp : ∀ k,0<p k) (A : Option J → Operator D)
    (ha : ∀ j,(A j).PosDef) (z : J → ℝ) (v : D → ℂ) :
    testKernel (d := d) (scaleFamily p A) z v =
      p none * testKernel (d := d) A (z+logShift p) v := by
  unfold testKernel
  rw [show (amplified d (scaleFamily p A) (expParam z)) =
    (fun k => (p none : ℂ) • amplified d A (expParam (z+logShift p)) k) from funext (translated_amp p hp A z)]
  rw [parallel_uniform_scale (amplified d A (expParam (z+logShift p))) (amplified_pos A ha (fun _ => Real.exp_pos _)) (hp none),quadratic_real_smul]

omit [DecidableEq J] in
lemma logWeight_add (u z b : J → ℝ) : logWeight u (z+b) = logWeight u z * logWeight u b := by
  simp only [logWeight,Pi.add_apply,mul_add,Finset.sum_add_distrib, Real.exp_add]

/-- Product of the denominator scalings, with missing exponent assigned to
the anchor. This is the actual factor in the paper's equality formula (16). -/
def scaleWeight (u : J → ℝ) (p : Option J → ℝ) :=
  (p none) ^ (1-∑ j,u j) * ∏ j,(p (some j)) ^ (u j)

omit [DecidableEq J] in
lemma scaleWeight_eq (u : J → ℝ) (p : Option J → ℝ) (hp : ∀ j,0 < p j) :
    scaleWeight u p = p none / logWeight u (logShift p) := by
  have h (j : J) : u j * Real.log (p none / p (some j)) =
      u j * Real.log (p none) - u j * Real.log (p (some j)) := by
    rw [Real.log_div (hp _).ne' (hp _).ne']; ring
  have he : ∑ j,u j * Real.log (p none / p (some j)) =
      (∑ j,u j)*Real.log (p none) - ∑ j,u j*Real.log (p (some j)) := by
    simp_rw [h,Finset.sum_sub_distrib,Finset.sum_mul]
  unfold scaleWeight logWeight logShift
  simp_rw [Real.rpow_def_of_pos (hp _)]
  rw [← Real.exp_sum,← Real.exp_add, he]
  conv_rhs => rw [← Real.exp_log (hp none),← Real.exp_sub]
  congr 1
  simp only [Real.log_exp]
  simp_rw [mul_comm (Real.log _) (u _)]
  ring

theorem harmonic_homogeneous [Nonempty J] (u : J → ℝ) (p : Option J → ℝ) (hp : ∀ j,0 < p j)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (v : D → ℂ) :
    harmonicForm d u (scaleFamily p A) v = scaleWeight u p * harmonicForm d u A v := by
  let δ := logShift p
  have hf (z : J → ℝ) : logWeight u z * testKernel (d := d) (scaleFamily p A) z v =
      scaleWeight u p * (logWeight u (z+δ) * testKernel (d := d) A (z+δ) v) := by
    rw [kernel_translate p hp A ha,logWeight_add,scaleWeight_eq u p hp]
    have hw : logWeight u δ ≠ 0 := (Real.exp_pos _).ne'
    change logWeight u z * (p none * testKernel (d := d) A (z+δ) v) =
       (p none / logWeight u δ) * (logWeight u z * logWeight u δ * testKernel (d := d) A (z+δ) v)
    field_simp
  unfold harmonicForm
  simp_rw [hf]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun z => logWeight u z * testKernel (d := d) A z v) δ

end Release007.Harmonic

