import Release007.AnalyticHockeyDPI
import Release007.AnalyticHockeyContinuous
/-! # Exact finite-order tail formula for the alternate testing-integral exterior
Completes the divergence's subtraction at order one with no normalization
assumed, and supplies the exact two tails that Frenkel's identity measures. -/
noncomputable section
set_option maxHeartbeats 800000
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem integrableOn_tail {c R:ℝ} (f:ℝ→ℝ) (hc:ContinuousOn f (Ici c)) (hz:∀x>R,f x=0) :
    IntegrableOn f (Ici c) := by
  let S:=Icc c R
  have hS:Integrable (S.indicator f):=(integrable_indicator_iff measurableSet_Icc).2
    ((hc.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc)
  apply hS.integrableOn.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ici] with x hx
  by_cases h:x≤R
  · exact indicator_of_mem (show x∈S from ⟨hx,h⟩) _
  · rw [indicator_of_notMem (show x∉S from fun z=>h z.2),hz x (lt_of_not_ge h)]

theorem posTail_int {h:ℝ→ℝ} (a:Admissible h) (r:ℝ) :
    IntegrableOn (weight r h) (Ici 0) := by
  obtain ⟨K,hK,hz⟩:=a.cutoff
  apply integrableOn_tail (R:=Real.log K)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (a.cont.comp Real.continuous_exp)).continuousOn
  · intro x hx
    simp [weight,hz _ ((Real.log_lt_iff_lt_exp hK).1 hx).le]

def tails (t:ℝ) (A B:Mat I) := ∫x:ℝ in Ioi 0,weight t (curve A B) x+weight (-(1+t)) (curve B A) x
def frenkelLog (A B:Mat I) := A.trace.re-B.trace.re+tails 0 A B

theorem moment_expansion {A B:Mat I} (ha:A.PosDef) (hb:B.PosDef) {t:ℝ} (ht:0<t) :
    moment t A B=A.trace.re+t*(A.trace.re-B.trace.re)+t*(1+t)*tails t A B := by
  let f:=curve A B
  let g:=curve B A
  let a:=A.trace.re
  let b:=B.trace.re
  have h₁:Integrable (weight t f):=(curve_admissible ha hb).weight_int ht
  have ht':0<1+t:=by linarith
  have iu:=integrableOn_exp_mul_Iic ht 0
  have iv:=integrableOn_exp_mul_Iic ht' 0
  have j:(∫x:ℝ in Iic 0,weight t f x)=a/t-b/(1+t)+∫x:ℝ in Ioi 0,weight (-(1+t)) g x:=by
    have eq (x:ℝ):weight t f x=(Real.exp (t*x)*a-Real.exp ((1+t)*x)*b)+weight (-(1+t)) g (-x):=by
      simp only [weight,f,g,neg_mul_neg,Real.exp_neg,a,b]
      rw [curve_flip ha hb (Real.exp_pos x),add_mul,one_mul,Real.exp_add]
      ring
    simp_rw [eq]
    have bint:IntegrableOn (fun x:ℝ=>weight (-(1+t)) g (-x)) (Iic 0) := by
      have ii:IntegrableOn (fun x:ℝ=>Real.exp (t*x)*a-Real.exp ((1+t)*x)*b) (Iic 0):=(iu.mul_const a).sub (iv.mul_const b)
      refine (h₁.integrableOn.sub ii).congr ?_
      filter_upwards with x
      change weight t f x-(Real.exp (t*x)*a-Real.exp ((1+t)*x)*b)=_
      rw [eq];ring
    have iiu:IntegrableOn (fun x:ℝ=>Real.exp (t*x)*a-Real.exp ((1+t)*x)*b) (Iic 0):=(iu.mul_const a).sub (iv.mul_const b)
    rw [integral_add iiu bint,integral_sub (iu.mul_const a) (iv.mul_const b),
      integral_mul_const,integral_mul_const,integral_exp_mul_Iic ht,integral_exp_mul_Iic ht',integral_comp_neg_Iic]
    simp;ring
  change t*(1+t)*(∫x:ℝ,weight t f x)=a+t*(a-b)+t*(1+t)*_
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) h₁.integrableOn h₁.integrableOn,j]
  rw [tails,integral_add h₁.integrableOn ((posTail_int (curve_admissible hb ha) (-(1+t))).mono_set Ioi_subset_Ici_self)]
  change t*(1+t)*(a/t-b/(1+t)+(∫x:ℝ in Ioi 0,weight (-(1+t)) g x)+∫x:ℝ in Ioi 0,weight t f x) = _
  field_simp [ht.ne',ht'.ne'] <;> ring

theorem exp_image_pos : Real.exp '' Ioi 0=Ioi 1 := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact Real.one_lt_exp_iff.2 hy
  · intro hx
    have h:0<x:=lt_trans zero_lt_one hx
    exact ⟨Real.log x,Real.log_pos hx,Real.exp_log h⟩

theorem exp_image_nonneg : Real.exp '' Ici 0=Ici 1 := by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;exact Real.one_le_exp hy
  · intro hx
    have h:0<x:=lt_of_lt_of_le zero_lt_one hx
    exact ⟨Real.log x,Real.log_nonneg hx,Real.exp_log h⟩

theorem logTail_substitution {h:ℝ→ℝ} (a:Admissible h) (k:ℕ) :
    (∫x:ℝ in Ioi 0,weight (-(k:ℝ)) h x)=∫s:ℝ in Ioi 1,h s/s^(k+1):=by
  let g (s:ℝ):=h s/s^(k+1)
  have cg:ContinuousOn g (Ici 1):=a.cont.continuousOn.div (continuous_id.pow _).continuousOn
    (fun x hx=>pow_ne_zero _ (by have h:0<x:=lt_of_lt_of_le zero_lt_one hx;exact h.ne'))
  obtain ⟨R,hR,hz⟩:=a.cutoff
  have hg:IntegrableOn g (Ici 1):=integrableOn_tail (R:=R) g cg (fun x hx=>by simp [g,hz _ hx.le])
  have eq:(fun x=>(g ∘ Real.exp) x*Real.exp x)=weight (-(k:ℝ)) h:=by
    funext x
    simp only [g,Function.comp_apply,weight,neg_mul,Real.exp_neg,Real.exp_nat_mul,pow_succ]
    field_simp
  have hi:IntegrableOn (fun x=>(g ∘ Real.exp) x*Real.exp x) (Ici 0):=eq ▸ posTail_int a _
  have e:=integral_comp_mul_deriv_Ioi (a:=0) (f:=Real.exp) (f':=Real.exp) (g:=g)
    Real.continuous_exp.continuousOn Real.tendsto_exp_atTop
    (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt)
    (by rw [exp_image_pos];exact cg.mono Ioi_subset_Ici_self) (by rwa [exp_image_nonneg]) hi
  rw [eq] at e
  simpa only [Real.exp_zero] using e

/-- The KL first-order coefficient as the standard two γ-domain integrals
appearing in Frenkel's formula. No equality to rawKL assumed. -/
theorem frenkelLog_eq {A B:Mat I} (ha:A.PosDef) (hb:B.PosDef) :
    frenkelLog A B=A.trace.re-B.trace.re+
      ((∫s:ℝ in Ioi 1,curve A B s/s)+(∫s:ℝ in Ioi 1,curve B A s/s^2)):=by
  rw [frenkelLog,tails,integral_add ((posTail_int (curve_admissible ha hb) 0).mono_set Ioi_subset_Ici_self)
    ((posTail_int (curve_admissible hb ha) _).mono_set Ioi_subset_Ici_self)]
  have h0:=logTail_substitution (curve_admissible ha hb) 0
  have h1:=logTail_substitution (curve_admissible hb ha) 1
  norm_num only [Nat.cast_zero,neg_zero,zero_add,add_zero,one_add_one_eq_two,pow_one,Nat.cast_one] at h0 h1 ⊢
  rw [h0,h1]

#print axioms moment_expansion
#print axioms frenkelLog_eq
end Release007.Analytic.Hockey