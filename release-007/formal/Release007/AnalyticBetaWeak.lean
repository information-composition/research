import Release007.AnalyticClosedBeta
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! # Weak boundary continuity of beta stick laws, including point-mass faces
For every positive total shape, even at a vanishing shape, the *actual*
probability distribution on the unit interval is weakly continuous. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic
abbrev Shape2 := {z : ℝ×ℝ // 0≤z.1 ∧ 0≤z.2 ∧ 0<z.1+z.2}

def probBeta (p q : ℝ) : ProbabilityMeasure unitInterval := ⟨closedBeta p q,inferInstance⟩

theorem closedBeta_poly {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (hs : 0<p+q) (P : ℝ[X]) :
    ∫x : unitInterval, P.eval (x:ℝ) ∂closedBeta p q =
      ∑i∈P.support,P.coeff i * (rise p i/rise (p+q) i) := by
  have hi (i : ℕ) : Integrable (fun x : unitInterval=>P.coeff i*(x:ℝ)^i) (closedBeta p q) := by
    let F : C(unitInterval,ℝ) := ⟨fun x=>P.coeff i*(x:ℝ)^i,by fun_prop⟩
    exact Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,closedBeta_pow hp hq hs]

theorem beta_poly_continuous (P : ℝ[X]) :
    Continuous (fun z : Shape2=>∫x : unitInterval,P.eval (x:ℝ) ∂closedBeta z.1.1 z.1.2) := by
  simp_rw [fun z : Shape2 => closedBeta_poly z.2.1 z.2.2.1 z.2.2.2 P]
  apply continuous_finset_sum
  intro i _
  have hc₁ : Continuous (fun z : Shape2=> z.1.1) := continuous_fst.comp continuous_subtype_val
  have hc₂ : Continuous (fun z : Shape2=> z.1.2) := continuous_snd.comp continuous_subtype_val
  exact continuous_const.mul (((rise_continuous i).comp hc₁).div
    ((rise_continuous i).comp (hc₁.add hc₂)) (fun z => (rise_pos z.2.2.2 i).ne'))

/-- Weak convergence here includes convergence to an endpoint point mass when
one shape tends to zero. The total is required to stay positive at the limit. -/
theorem probBeta_continuous : Continuous (fun z : Shape2=>probBeta z.1.1 z.1.2) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2
  intro F
  change Continuous (fun z : Shape2=>∫x,F x ∂closedBeta z.1.1 z.1.2)
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,hP⟩ := exists_polynomial_near_continuousMap 0 1 F (ε/3) (by linarith)
  let G := P.toContinuousMapOn (Icc (0:ℝ) 1)
  have near (z' : Shape2) : |(∫x,G x ∂closedBeta z'.1.1 z'.1.2)-(∫x,F x ∂closedBeta z'.1.1 z'.1.2)|<ε/3 :=
    (integral_uniform_bound _ G F).trans_lt hP
  have h := (Metric.tendsto_nhds.1 ((beta_poly_continuous P).continuousAt (x:=z)) (ε/3) (by linarith))
  filter_upwards [h] with z' h'
  rw [Real.dist_eq] at h' ⊢
  change |(∫x,G x ∂closedBeta z'.1.1 z'.1.2)-(∫x,G x ∂closedBeta z.1.1 z.1.2)|<ε/3 at h'
  have h₁ := abs_sub_le (∫x,F x ∂closedBeta z'.1.1 z'.1.2) (∫x,G x ∂closedBeta z'.1.1 z'.1.2) (∫x,F x ∂closedBeta z.1.1 z.1.2)
  have h₂ := abs_sub_le (∫x,G x ∂closedBeta z'.1.1 z'.1.2) (∫x,G x ∂closedBeta z.1.1 z.1.2) (∫x,F x ∂closedBeta z.1.1 z.1.2)
  linarith [near z',near z,abs_sub_comm (∫x,F x ∂closedBeta z'.1.1 z'.1.2) (∫x,G x ∂closedBeta z'.1.1 z'.1.2)]

#print axioms probBeta_continuous
end Release007.Analytic