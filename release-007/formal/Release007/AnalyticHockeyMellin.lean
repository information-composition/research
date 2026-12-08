import Release007.AnalyticGradedQuantum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Mellin moments of binary testing curves
Alternate exterior profile, based on the Hirche--Tomamichel/Frenkel hockey-stick
construction. This file proves the scalar mathematics; it does not equate this
quantum divergence to the sandwiched divergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace Release007.Analytic.Hockey

def weight (t:ℝ) (h:ℝ→ℝ) (x:ℝ) := Real.exp (t*x)*h (Real.exp x)
def mellin (t:ℝ) (h:ℝ→ℝ) := t*(1+t)*∫x:ℝ,weight t h x
structure Admissible (h:ℝ→ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀x,0≤h x
  bounded : ∃m:ℝ,∀x>0,h x≤m
  cutoff : ∃K>0,∀x≥K,h x=0

theorem Admissible.weight_int {h:ℝ→ℝ} (a:Admissible h) {t:ℝ} (ht:0<t) :
    Integrable (weight t h) := by
  rcases a.bounded with ⟨m,hm⟩
  rcases a.cutoff with ⟨K,hK,hz⟩
  let E:=Iic (Real.log K)
  have hi:Integrable (E.indicator (fun x:ℝ=>Real.exp (t*x)*m)) :=
    (integrable_indicator_iff measurableSet_Iic).2 ((integrableOn_exp_mul_Iic ht _).mul_const m)
  apply hi.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (a.cont.comp Real.continuous_exp)).aestronglyMeasurable
  filter_upwards with x
  change ‖Real.exp (t*x)*h (Real.exp x)‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (a.nonneg _))]
  by_cases hx:x≤Real.log K
  · rw [Set.indicator_of_mem (show x∈E from hx)];exact mul_le_mul_of_nonneg_left (hm _ (Real.exp_pos _)) (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem (show x∉E from hx),hz _ (le_of_lt ((Real.log_lt_iff_lt_exp hK).1 (lt_of_not_ge hx))),mul_zero]

theorem mellin_mono {f g:ℝ→ℝ} (a:Admissible f) (b:Admissible g) {t:ℝ} (ht:0<t)
    (h:∀x>0,f x≤g x) : mellin t f≤mellin t g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact integral_mono (a.weight_int ht) (b.weight_int ht)
    (fun x=>mul_le_mul_of_nonneg_left (h _ (Real.exp_pos x)) (Real.exp_pos _).le)

theorem mellin_rigidity {f g:ℝ→ℝ} (a:Admissible f) (b:Admissible g) {t:ℝ} (ht:0<t)
    (h:∀x>0,f x≤g x) (eq:mellin t f=mellin t g) : ∀x>0,f x=g x := by
  intro x hx
  by_contra hne
  have diff:Continuous (fun y=>weight t g y-weight t f y) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (b.cont.comp Real.continuous_exp)).sub
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (a.cont.comp Real.continuous_exp))
  have nn (y:ℝ):0≤weight t g y-weight t f y :=
    sub_nonneg.2 (mul_le_mul_of_nonneg_left (h _ (Real.exp_pos _)) (Real.exp_pos _).le)
  have ne:weight t g (Real.log x)-weight t f (Real.log x)≠0:=by
    simp only [weight,Real.exp_log hx,←mul_sub]
    exact mul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.2 (Ne.symm hne))
  have hh:=integral_pos_of_integrable_nonneg_nonzero diff ((b.weight_int ht).sub (a.weight_int ht)) nn ne
  rw [integral_sub (b.weight_int ht) (a.weight_int ht)] at hh
  unfold mellin at eq
  have he:=mul_left_cancel₀ (mul_pos ht (by linarith : 0<1+t)).ne' eq
  linarith

theorem mellin_scalar {a b t:ℝ} (ha:0<a) (hb:0<b) (ht:0<t) :
    mellin t (fun s=>max (a-s*b) 0) = a*(a/b)^t := by
  let r:=Real.log (a/b)
  have cut (x:ℝ): x≤r ↔ Real.exp x*b≤a:=by
    rw [←le_div_iff₀ hb];exact (Real.le_log_iff_exp_le (div_pos ha hb))
  have eq:weight t (fun s=>max (a-s*b) 0)=(Iic r).indicator
      (fun x:ℝ=>Real.exp (t*x)*a-Real.exp ((1+t)*x)*b) := by
    funext x
    by_cases hx:x≤r
    · rw [Set.indicator_of_mem (show x∈Iic r from hx)]
      simp only [weight,max_eq_left (sub_nonneg.2 ((cut x).1 hx)),add_mul,one_mul,Real.exp_add];ring
    · rw [Set.indicator_of_notMem (show x∉Iic r from hx)]
      simp only [weight,max_eq_right (sub_nonpos.2 (le_of_not_ge (mt (cut x).2 hx))),mul_zero]
  have ht':0<1+t:=by linarith
  unfold mellin;rw [eq,integral_indicator measurableSet_Iic,
    integral_sub ((integrableOn_exp_mul_Iic ht r).mul_const a) ((integrableOn_exp_mul_Iic ht' r).mul_const b),
    integral_mul_const,integral_mul_const,integral_exp_mul_Iic ht,integral_exp_mul_Iic ht']
  rw [add_mul,one_mul,Real.exp_add,show Real.exp r=a/b from Real.exp_log (div_pos ha hb),
    Real.rpow_def_of_pos (div_pos ha hb),mul_comm (Real.log (a/b)) t]
  dsimp only [r]
  field_simp [ht.ne',ht'.ne',hb.ne'];ring

theorem mellin_smul_shift (h:ℝ→ℝ) (t:ℝ) {a b:ℝ} (ha:0<a) (hb:0<b) :
    mellin t (fun s=>a*h (s/(a/b)))=a*(a/b)^t*mellin t h := by
  let r:=Real.log (a/b)
  have e:weight t (fun s=>a*h (s/(a/b)))=fun x=> (a*(a/b)^t)*weight t h (x-r) := by
    funext x
    simp only [weight,Real.exp_sub,mul_sub,Real.rpow_def_of_pos (div_pos ha hb),r,Real.exp_log (div_pos ha hb)]
    rw [mul_comm (Real.log (a/b)) t]
    field_simp <;> ring
  unfold mellin;rw [e,integral_const_mul]
  have sh:(∫x:ℝ,weight t h (x-r))=∫x:ℝ,weight t h x:=by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (f:=weight t h) (-r)
  rw [sh];ring

#print axioms mellin_scalar
#print axioms mellin_rigidity
#print axioms mellin_smul_shift
end Release007.Analytic.Hockey