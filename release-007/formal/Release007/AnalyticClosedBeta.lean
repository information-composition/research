import Release007.AnalyticBetaMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Weierstrass
/-! # Closed-face beta laws and their moments
The positive-shape law is a pushforward of mathlib's genuine beta measure.
On either vanishing-shape face with positive total it is exactly the
corresponding endpoint point mass. The both-zero fallback has no mathematical
meaning here and is never used by a continuity theorem. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic

def clipI : ℝ→unitInterval := projIcc 0 1 zero_le_one

theorem clipI_cont : Continuous clipI := continuous_projIcc

theorem clipI_of_mem (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : (clipI x : ℝ)=x := by
  simp only [clipI,projIcc_of_mem _ hx]

def closedBeta (p q : ℝ) : Measure unitInterval :=
  if p≤0 then Measure.dirac 0 else if q≤0 then Measure.dirac 1 else (betaMeasure p q).map clipI

instance closedBeta_probability (p q : ℝ) : IsProbabilityMeasure (closedBeta p q) := by
  unfold closedBeta
  split
  · infer_instance
  split
  · infer_instance
  rename_i hp hq
  letI := isProbabilityMeasureBeta (lt_of_not_ge hp) (lt_of_not_ge hq)
  exact Measure.isProbabilityMeasure_map clipI_cont.aemeasurable

theorem closedBeta_integral {p q : ℝ} (hp : 0<p) (hq : 0<q) (F : C(unitInterval,ℝ)) :
    ∫x,F x ∂closedBeta p q=betaAvg p q (fun x=>F (clipI x)) := by
  rw [closedBeta,if_neg hp.not_ge,if_neg hq.not_ge,
    integral_map clipI_cont.aemeasurable F.continuous.aestronglyMeasurable,betaMeasure]
  have hm : Measurable (betaPDF p q) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun x=> ENNReal.ofReal_lt_top)),
    betaAvg,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈Ioo (0:ℝ) 1
  · rw [indicator_of_mem hx]
    simp [betaPDF,ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 hp hq).le]
  · rw [indicator_of_notMem hx]
    simp [betaPDF,betaPDFReal,show ¬(0<x ∧ x<1) from hx]

theorem closedBeta_mixed {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (hs : 0<p+q) (i j : ℕ) :
    ∫x : unitInterval,(x:ℝ)^i*(1-(x:ℝ))^j ∂closedBeta p q = rise p i*rise q j/rise (p+q) (i+j) := by
  rcases hp.eq_or_lt with rfl | hp
  · have hz : 0<q := by linarith
    rw [mixed_moment_left hz,closedBeta,if_pos le_rfl,integral_dirac]
    rfl
  rcases hq.eq_or_lt with rfl | hq
  · rw [mixed_moment_right hp,closedBeta,if_neg hp.not_ge,if_pos le_rfl,integral_dirac]
    rfl
  let F : C(unitInterval,ℝ) := ⟨fun x=>(x:ℝ)^i*(1-(x:ℝ))^j,by fun_prop⟩
  change ∫x,F x ∂closedBeta p q=_
  rw [closedBeta_integral hp hq F,←beta_mixed_moment hp hq i j]
  apply betaAvg_congr
  intro x hx
  change (clipI x:ℝ)^i*(1-(clipI x:ℝ))^j=x^i*(1-x)^j
  rw [clipI_of_mem x ⟨hx.1.le,hx.2.le⟩]

theorem closedBeta_pow {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (hs : 0<p+q) (i : ℕ) :
    ∫x : unitInterval,(x:ℝ)^i ∂closedBeta p q=rise p i/rise (p+q) i := by
  simpa only [pow_zero,mul_one,rise,Nat.add_zero] using closedBeta_mixed hp hq hs i 0

/-- A probability integral is 1-Lipschitz in the uniform norm. -/
theorem integral_uniform_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : C(X,ℝ)) : |(∫x,f x ∂μ)-(∫x,g x ∂μ)|≤‖f-g‖ := by
  have hi (F : C(X,ℝ)) : Integrable (fun x=>F x) μ :=
    Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  rw [←integral_sub (hi f) (hi g),←Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ (f-g).norm_coe_le_norm))

#print axioms closedBeta_mixed
#print axioms integral_uniform_bound
end Release007.Analytic