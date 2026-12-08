import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive beta / Dirichlet change of weights (Release 007, §4.1)
The binary projective tilt is proved by a genuine substitution in the beta density.
In particular exponents and shape parameters are real, not just integers.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Release007.Analytic

def mixMass (a b x : ℝ) : ℝ := x*a+(1-x)*b

def betaTilt (a b x : ℝ) : ℝ := x*a / mixMass a b x

theorem mixMass_pos {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo 0 1) :
    0 < mixMass a b x := add_pos (mul_pos hx.1 ha) (mul_pos (sub_pos.2 hx.2) hb)

theorem betaTilt_mem {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo 0 1) :
    betaTilt a b x ∈ Ioo 0 1 := by
  have hl := mixMass_pos ha hb hx
  constructor
  · exact div_pos (mul_pos hx.1 ha) hl
  · apply (div_lt_one hl).2
    dsimp [mixMass]
    linarith [mul_pos (sub_pos.2 hx.2) hb]

theorem one_sub_tilt {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo 0 1) :
    1 - betaTilt a b x = (1-x)*b / mixMass a b x := by
  have hl := (mixMass_pos ha hb hx).ne'
  unfold betaTilt
  field_simp
  unfold mixMass
  ring

theorem betaTilt_inverse {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo 0 1) :
    betaTilt b a (betaTilt a b x) = x := by
  have lpos := mixMass_pos ha hb hx
  have vpos := mixMass_pos hb ha (betaTilt_mem ha hb hx)
  rw [betaTilt, div_eq_iff vpos.ne']
  unfold mixMass
  rw [one_sub_tilt ha hb hx, betaTilt]
  field_simp
  ring

theorem image_betaTilt {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (betaTilt a b) '' (Ioo (0:ℝ) 1) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact betaTilt_mem ha hb hx
  · intro hy
    exact ⟨betaTilt b a y,betaTilt_mem hb ha hy,betaTilt_inverse hb ha hy⟩

theorem betaTilt_hasDeriv {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (betaTilt a b) (a*b/(mixMass a b x)^2) x := by
  have hx' : HasDerivAt (fun t : ℝ => t*a) a x := by simpa using (hasDerivAt_id x).mul_const a
  have h1 : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa using (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  have h2 : HasDerivAt (mixMass a b) (a-b) x := by
    simpa [mixMass] using hx'.add (h1.mul_const b)
  convert hx'.div h2 (mixMass_pos ha hb hx).ne' using 1
  dsimp [mixMass]
  ring

theorem betaTilt_monotone {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    MonotoneOn (betaTilt a b) (Ioo 0 1) := by
  intro x hx y hy hxy
  apply (div_le_div_iff₀ (mixMass_pos ha hb hx) (mixMass_pos ha hb hy)).2
  dsimp [mixMass]
  nlinarith [mul_nonneg (mul_pos ha hb).le (sub_nonneg.2 hxy)]

def betaAvg (p q : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo (0:ℝ) 1, betaPDFReal p q x * F x

/-- The beta density transforms by the projective Jacobian. -/
theorem betaTilt_density {a b p q x : ℝ} (ha : 0<a) (hb : 0<b)
    (hp : 0<p) (hq : 0<q) (hx : x ∈ Ioo 0 1) :
    (a*b / (mixMass a b x)^2) * betaPDFReal p q (betaTilt a b x) =
    a^p * b^q * (mixMass a b x)^(-(p+q)) * betaPDFReal p q x := by
  have hz := betaTilt_mem ha hb hx
  have hl := mixMass_pos ha hb hx
  have hx0 := hx.1
  have hx1 : 0 < 1-x := sub_pos.2 hx.2
  have hB := beta_pos hp hq
  have hpdf (y : ℝ) (hy : y ∈ Ioo 0 1) : betaPDFReal p q y =
      1 / beta p q * y^(p-1) * (1-y)^(q-1) := if_pos ⟨hy.1,hy.2⟩
  rw [hpdf _ hz,hpdf _ hx,one_sub_tilt ha hb hx, betaTilt]
  apply Real.log_injOn_pos
  · apply Set.mem_Ioi.mpr; positivity
  · apply Set.mem_Ioi.mpr; positivity
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow,
    Real.log_pow, Real.log_one]
  ring

/-- A positive tilt converts the WHOLE distribution, not just its scalar monomial.
No premise about convergence of an undocumented formal density is used. -/
theorem beta_tilt_identity {a b p q : ℝ} (ha : 0<a) (hb : 0<b)
    (hp : 0<p) (hq : 0<q) (F : ℝ → ℝ) :
    betaAvg p q (fun x => (mixMass a b x)^(-(p+q)) * F (betaTilt a b x)) =
      a^(-p) * b^(-q) * betaAvg p q F := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := betaTilt a b) measurableSet_Ioo (fun x hx => (betaTilt_hasDeriv ha hb hx).hasDerivWithinAt)
    (betaTilt_monotone ha hb) (fun x => betaPDFReal p q x * F x)
  rw [image_betaTilt ha hb] at h
  unfold betaAvg
  rw [h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hd := betaTilt_density ha hb hp hq hx
  dsimp only [smul_eq_mul]
  rw [← mul_assoc (a*b / mixMass a b x ^ 2), hd, Real.rpow_neg ha.le,Real.rpow_neg hb.le]
  field_simp

/-- This is the real beta probability normalization. -/
theorem betaAvg_one {p q : ℝ} (hp : 0<p) (hq : 0<q) : betaAvg p q (fun _ => 1) = 1 := by
  unfold betaAvg
  simp only [mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · have h := lintegral_betaPDF_eq_one hp hq
    rw [lintegral_betaPDF] at h
    have ht := congrArg ENNReal.toReal h
    simp only [ENNReal.toReal_one] at ht
    refine (congrArg ENNReal.toReal ?_).trans ht
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact congrArg ENNReal.ofReal (if_pos ⟨hx.1,hx.2⟩)
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      (betaPDFReal_pos hx.1 hx.2 hp hq).le
  · exact (measurable_betaPDFReal p q).aestronglyMeasurable

theorem betaAvg_const_mul (p q c : ℝ) (F : ℝ → ℝ) :
    betaAvg p q (fun x => c * F x) = c * betaAvg p q F := by
  unfold betaAvg
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  ring

theorem betaAvg_congr {p q : ℝ} {F G : ℝ → ℝ} (h : EqOn F G (Ioo 0 1)) :
    betaAvg p q F = betaAvg p q G := by
  unfold betaAvg
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  exact congrArg (fun z => betaPDFReal p q x * z) (h hx)

/-- Eq. (9), two nonzero Dirichlet parameters. -/
theorem beta_inverse_moment {a b p q : ℝ} (ha : 0<a) (hb : 0<b) (hp : 0<p) (hq : 0<q) :
    betaAvg p q (fun x => (mixMass a b x)^(-(p+q))) = a^(-p) * b^(-q) := by
  simpa only [mul_one, betaAvg_one hp hq] using
    beta_tilt_identity ha hb hp hq (fun _ => 1)

/-- The β-average used in the recursive construction is exactly the expectation with
respect to mathlib's beta probability measure, not a formal quadrature rule. -/
theorem betaAvg_eq_measure {p q : ℝ} (hp : 0<p) (hq : 0<q) (F : ℝ→ℝ) :
    betaAvg p q F = ∫ x, F x ∂(betaMeasure p q) := by
  have hm : Measurable (betaPDF p q) := ENNReal.measurable_ofReal.comp (measurable_betaPDFReal p q)
  have ht : ∀ᵐ x : ℝ, betaPDF p q x < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [betaMeasure,integral_withDensity_eq_integral_toReal_smul hm ht,betaAvg,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem hx]
    simp only [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 hp hq).le, smul_eq_mul]
  · rw [Set.indicator_of_notMem hx]
    simp [betaPDF, betaPDFReal, show ¬(0 < x ∧ x < 1) from hx]

#print axioms betaAvg_eq_measure
#print axioms beta_tilt_identity
#print axioms beta_inverse_moment
end Release007.Analytic
