import Release007.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
open scoped BigOperators
namespace Release007.Analytic

/-- Reserving a sufficiently small rare slice loses only linear logarithmic row budget. -/
theorem row_budget {h d ε : ℝ} (hh : 0<h) (hd : 0≤d) (hε : 0≤ε)
    (hsmall : ε*(d/h) ≤ 1/2) :
    0 < h-ε*d ∧ |Real.log ((h-ε*d)/h)| ≤ 2*ε*(d/h) := by
  let x := ε*(d/h)
  have hx : 0 ≤ x := mul_nonneg hε (div_nonneg hd hh.le)
  have hx' : x ≤ 1/2 := hsmall
  have hy : 0 < 1-x := by linarith
  have he : (h-ε*d)/h = 1-x := by dsimp [x]; field_simp
  have hlog := Real.log_nonpos hy.le (by linarith : 1-x≤1)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
  rw [Real.log_inv] at hl
  constructor
  · apply (div_pos_iff_of_pos_right hh).1
    rwa [he]
  · rw [he,abs_of_nonpos hlog]
    rw [mul_assoc]
    change -Real.log (1-x) ≤ 2*x
    apply hl.trans
    have hr : (1-x)⁻¹ ≤ 2*x+1 := by
      rw [inv_eq_one_div,div_le_iff₀ hy]
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1/2-x)]
    linarith

/-- Elementary relative error for the exact exponential row tilt, insensitive to sign. -/
theorem exp_sub_one_abs (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hp | hn
  · rw [abs_of_nonneg hp,abs_of_nonneg (by linarith [Real.one_le_exp hp] : 0≤Real.exp u-1)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  · rw [abs_of_nonpos hn,abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hn] : Real.exp u-1≤0)]
    have h := Real.add_one_le_exp u
    have h1 := Real.one_le_exp (neg_nonneg.2 hn)
    nlinarith [mul_nonneg (neg_nonneg.2 hn) (sub_nonneg.2 h1)]

/-- True moment perturbation from (12), with explicit ℓ¹ dependence and the same positive
bundle budget factor η. Applied on an exterior ray the exponent factor is exactly 1+2t. -/
theorem perturb_moment_relative {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    (P : I→L→ℝ) (hp : ∀i l, 0<P i l) (α b : I→ℝ) (η : ℝ) (hb : ∀i, |b i| ≤ η) :
    |moment (fun i l => Real.exp (b i)*P i l) α / moment P α-1| ≤
    ((∑i, |α i|)*η) * Real.exp ((∑i, |α i|)*η) := by
  rw [moment_rowScale P hp, mul_div_cancel_right₀ _ (moment_pos P α).ne']
  exact (exp_sub_one_abs _).trans <| mul_le_mul (abs_dot_le α b η hb)
    (Real.exp_le_exp.2 (abs_dot_le α b η hb)) (Real.exp_pos _).le
    ((abs_nonneg _).trans (abs_dot_le α b η hb))

#print axioms row_budget
#print axioms exp_sub_one_abs
#print axioms perturb_moment_relative
end Release007.Analytic
