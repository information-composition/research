import Release007.InductionFiberEffects
import Release007.InductionEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-dimensional variational resolvent for the relative modular measure.
This is the ordered-KL strictness lane (§6.2, independent of the positive
noncommuting ratio calculation used for §7.3). -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 650000
variable {D:Type*} [Fintype D] [DecidableEq D]

def ip (X Y:Operator D):ℝ:=(Xᴴ*Y).trace.re

theorem ip_symm (X Y:Operator D):ip X Y=ip Y X := by
  have h:=congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ*Y))
  simpa only [ip,conjTranspose_mul,conjTranspose_conjTranspose,Complex.star_def,Complex.conj_re] using h.symm

theorem ip_add (X Y Z:Operator D):ip X (Y+Z)=ip X Y+ip X Z := by
  simp only [ip,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
theorem ip_sub (X Y Z:Operator D):ip X (Y-Z)=ip X Y-ip X Z := by
  simp only [ip,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
theorem ip_sub_left (X Y Z:Operator D):ip (X-Y) Z=ip X Z-ip Y Z := by
  simp only [ip,conjTranspose_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
theorem ip_rsmul (X Y:Operator D) (s:ℝ):ip X ((s:ℂ) • Y)=s*ip X Y := by
  simp only [ip,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem ip_left (A:Operator D) (ha:A.IsHermitian) (X Y:Operator D):ip X (A*Y)=ip (A*X) Y := by
  simp only [ip,conjTranspose_mul,ha.eq,Matrix.mul_assoc]
theorem ip_right (B:Operator D) (hb:B.IsHermitian) (X Y:Operator D):ip X (Y*B)=ip (X*B) Y := by
  unfold ip
  rw [conjTranspose_mul,hb.eq]
  exact congrArg Complex.re (by rw [←Matrix.mul_assoc,Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc])

def cost (A B:Operator D) (s:ℝ) (X Y:Operator D):ℝ:=ip X (A*Y)+s*ip X (Y*B)
def score (A B:Operator D) (s:ℝ) (X:Operator D):ℝ:=2*ip X B-cost A B s X X

theorem cost_symmetric (A B:Operator D) (ha:A.IsHermitian) (hb:B.IsHermitian) (s:ℝ) (X Y:Operator D) :
    cost A B s X Y=cost A B s Y X := by
  unfold cost
  rw [ip_left _ ha,ip_right _ hb,ip_symm (A*X),ip_symm (X*B)]

theorem cost_sub_left (A B:Operator D) (s:ℝ) (X Y Z:Operator D):
    cost A B s (X-Y) Z=cost A B s X Z-cost A B s Y Z := by
  simp only [cost,ip_sub_left]; ring
theorem cost_sub (A B:Operator D) (s:ℝ) (X Y Z:Operator D):
    cost A B s X (Y-Z)=cost A B s X Y-cost A B s X Z := by
  simp only [cost,Matrix.mul_sub,Matrix.sub_mul,ip_sub]; ring

theorem cost_nonneg (A B:Operator D) (ha:A.PosSemidef) (hb:B.PosSemidef) {s:ℝ} (hs:0≤s) (X:Operator D):
    0≤cost A B s X X := by
  apply add_nonneg
  · have h:0≤(Xᴴ*A*X).trace.re := (Complex.nonneg_iff.mp ((ha.conjTranspose_mul_mul_same X).trace_nonneg)).1
    simpa only [ip,Matrix.mul_assoc] using h
  · apply mul_nonneg hs
    have h:0≤(Xᴴ*X*B).trace.re:=(Complex.nonneg_iff.mp (traceProduct_nonneg hb (posSemidef_conjTranspose_mul_self _))).1
    simpa only [ip,Matrix.mul_assoc] using h

theorem score_at_solution (A B:Operator D) (s:ℝ) (U:Operator D) (h:A*U+(s:ℂ) • (U*B)=B) :
    score A B s U=ip U B := by
  have hr := congrArg (ip U) h
  rw [ip_add,ip_rsmul] at hr
  unfold score cost
  linarith

theorem score_upper (A B:Operator D) (ha:A.PosSemidef) (hb:B.PosSemidef) {s:ℝ} (hs:0≤s)
    (U:Operator D) (h:A*U+(s:ℂ) • (U*B)=B) (X:Operator D):score A B s X ≤ ip U B := by
  have hr (Z:Operator D):cost A B s Z U=ip Z B := by
    have hh:=congrArg (ip Z) h; simpa only [cost,ip_add,ip_rsmul] using hh
  have hc:=cost_nonneg A B ha hb hs (X-U)
  rw [cost_sub_left,cost_sub,cost_sub,cost_symmetric A B ha.isHermitian hb.isHermitian s U X,hr X,hr U] at hc
  unfold score
  linarith
end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.score_upper