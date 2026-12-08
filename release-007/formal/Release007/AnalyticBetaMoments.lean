import Release007.AnalyticDirichlet
import Mathlib.Tactic.FunProp
/-! # Exact mixed moments of the honest beta integral in the Dirichlet construction
The scalar moments are ratios of polynomials in the shape parameters, including
their continuous extension to either endpoint law. -/
noncomputable section
open Set ProbabilityTheory
open scoped BigOperators
namespace Release007.Analytic

/-- Rising factorial for an arbitrary real starting value. -/
def rise (x : ℝ) : ℕ→ℝ
  | 0 => 1
  | n+1 => (x+n)*rise x n

theorem rise_continuous (n : ℕ) : Continuous (fun x : ℝ => rise x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_id.add continuous_const).mul ih

theorem rise_pos {x : ℝ} (hx : 0<x) (n : ℕ) : 0<rise x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (by positivity) ih

@[simp] theorem rise_zero_succ (n : ℕ) : rise 0 (n+1)=0 := by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise,ih,mul_zero]

theorem Gamma_add_nat_of_pos {p : ℝ} (hp : 0<p) (i : ℕ) :
    Real.Gamma (p+i) = rise p i * Real.Gamma p := by
  induction i with
  | zero => simp [rise]
  | succ i ih =>
    rw [Nat.cast_succ,←add_assoc,Real.Gamma_add_one (by positivity : p+(i:ℝ)≠0),ih,rise,mul_assoc]

theorem beta_shift_ratio {p q : ℝ} (hp : 0<p) (hq : 0<q) (i j : ℕ) :
    beta (p+i) (q+j)/beta p q=rise p i*rise q j/rise (p+q) (i+j) := by
  have h : p+i+(q+j)=p+q+((i+j:ℕ):ℝ) := by push_cast;ring
  rw [beta,beta,h,Gamma_add_nat_of_pos hp i,Gamma_add_nat_of_pos hq j,
    Gamma_add_nat_of_pos (add_pos hp hq) (i+j)]
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos hp),ne_of_gt (Real.Gamma_pos_of_pos hq),
    ne_of_gt (Real.Gamma_pos_of_pos (add_pos hp hq)),ne_of_gt (rise_pos (add_pos hp hq) (i+j))]

theorem beta_mixed_moment {p q : ℝ} (hp : 0<p) (hq : 0<q) (i j : ℕ) :
    betaAvg p q (fun x=>x^i*(1-x)^j) = rise p i * rise q j / rise (p+q) (i+j) := by
  have hB := beta_pos hp hq
  have hBi := beta_pos (by positivity : 0<p+(i:ℝ)) (by positivity : 0<q+(j:ℝ))
  have hpow (a x : ℝ) (hx : 0<x) (n : ℕ) :
      x^(a-1)*x^n=x^((a+n)-1) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hx];congr 1;ring
  calc
    _ = (beta (p+i) (q+j)/beta p q)*betaAvg (p+i) (q+j) (fun _=>1) := by
      unfold betaAvg
      rw [←MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have hpdf (a b : ℝ) : betaPDFReal a b x = 1/beta a b*x^(a-1)*(1-x)^(b-1) := if_pos hx
      dsimp only
      rw [hpdf p q,hpdf (p+i) (q+j),mul_one,←hpow _ _ hx.1,←hpow _ _ (sub_pos.2 hx.2)]
      field_simp [hB.ne',hBi.ne']
    _ = _ := by rw [betaAvg_one (by positivity) (by positivity),mul_one,beta_shift_ratio hp hq]

/-- The polynomial expression extends through vanishing shapes whenever total
shape stays positive. Its endpoint values are the actual point-mass moments. -/
theorem mixed_moment_continuous {p q : ℝ} (h : 0<p+q) (i j : ℕ) :
    ContinuousAt (fun z : ℝ×ℝ => rise z.1 i*rise z.2 j/rise (z.1+z.2) (i+j)) (p,q) :=
  (((rise_continuous i).comp continuous_fst).mul ((rise_continuous j).comp continuous_snd)).continuousAt.div
    ((rise_continuous _).comp (continuous_fst.add continuous_snd)).continuousAt (rise_pos h _).ne'

theorem mixed_moment_left {q : ℝ} (hq : 0<q) (i j : ℕ) :
    rise 0 i*rise q j/rise (0+q) (i+j)=(0:ℝ)^i*(1-0)^j := by
  cases i with
  | zero => simp [rise,(rise_pos hq j).ne']
  | succ i => simp

theorem mixed_moment_right {p : ℝ} (hp : 0<p) (i j : ℕ) :
    rise p i*rise 0 j/rise (p+0) (i+j)=(1:ℝ)^i*(1-1)^j := by
  cases j with
  | zero => simp [rise,(rise_pos hp i).ne']
  | succ j => simp

#print axioms beta_mixed_moment
#print axioms mixed_moment_continuous
end Release007.Analytic