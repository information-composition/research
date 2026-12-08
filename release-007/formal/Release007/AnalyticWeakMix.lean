import Release007.AnalyticBetaWeak
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod
/-! # A collapsing stick remains continuous even if all remaining shapes vanish
The unrestricted tail probability law need not converge. A stick whose law
tends to its right endpoint discards that tail uniformly on every compact
space. This is what makes the finite-Dirichlet induction work at arbitrary
faces, not just when a fixed last shape stays positive. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology unitInterval
namespace Release007.Analytic
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def pointLaw {Y : Type*} [MeasurableSpace Y] (a : Y) : ProbabilityMeasure Y := ⟨Measure.dirac a,inferInstance⟩

def mixLaw (h : C(unitInterval×X,X)) (μ : ProbabilityMeasure unitInterval) (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  (μ.prod ν).map h.continuous.aemeasurable

theorem mixLaw_cont (h : C(unitInterval×X,X)) :
    Continuous (fun p : ProbabilityMeasure unitInterval×ProbabilityMeasure X=>mixLaw h p.1 p.2) :=
  (ProbabilityMeasure.continuous_map h.continuous).comp ProbabilityMeasure.continuous_prod

theorem compact_integrable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (F : C(Y,ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (fun x=>F x) μ :=
  Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)

theorem integral_mix (h : C(unitInterval×X,X)) (μ : ProbabilityMeasure unitInterval) (ν : ProbabilityMeasure X) (F : C(X,ℝ)) :
    ∫x,F x ∂(mixLaw h μ ν : Measure X) = ∫p, F (h p) ∂((μ:Measure unitInterval).prod (ν:Measure X)) := by
  exact integral_map h.continuous.aemeasurable F.continuous.aestronglyMeasurable

theorem integral_mix_tail (h : C(unitInterval×X,X)) (μ : ProbabilityMeasure unitInterval) (ν : ProbabilityMeasure X) (F : C(X,ℝ)) :
    ∫x,F x ∂(mixLaw h μ ν : Measure X) = ∫y,∫x,F (h (x,y)) ∂(μ:Measure unitInterval) ∂(ν:Measure X) := by
  rw [integral_mix]
  exact integral_prod_symm _ (compact_integrable (F.comp h) _)

def mixError (h : C(unitInterval×X,X)) (a : X) (F : C(X,ℝ)) : C(unitInterval,ℝ) :=
  ⟨fun x => ‖(F.comp h).curry x-ContinuousMap.const X (F a)‖,
   (((F.comp h).curry.continuous.sub continuous_const).norm)⟩

theorem integral_mix_error (h : C(unitInterval×X,X)) (a : X) (F : C(X,ℝ))
    (μ : ProbabilityMeasure unitInterval) (ν : ProbabilityMeasure X) :
    |(∫x,F x ∂(mixLaw h μ ν : Measure X))-F a| ≤ ∫x,mixError h a F x ∂(μ:Measure unitInterval) := by
  rw [integral_mix]
  let l := (μ:Measure unitInterval).prod (ν:Measure X)
  let G := F.comp h
  let H := mixError h a F
  have c : ∫_ : unitInterval×X,F a ∂l=F a := by simp [l]
  change |(∫p,G p ∂l)-F a|≤∫x,H x ∂(μ:Measure unitInterval)
  rw [←c,←integral_sub (compact_integrable G l) (integrable_const _),←Real.norm_eq_abs]
  have h₁ : Integrable (fun p : unitInterval×X=>H p.1) l :=
    compact_integrable (H.comp (ContinuousMap.fst ..)) l
  have h₂ (p : unitInterval×X) : ‖F (h p)-F a‖≤H p.1 :=
    ((G.curry p.1)-ContinuousMap.const X (F a)).norm_coe_le_norm p.2
  have h₃ : ∫p : unitInterval×X,H p.1 ∂l=∫x,H x ∂(μ:Measure unitInterval) := by
    rw [integral_prod _ h₁]
    simp
  exact (norm_integral_le_of_norm_le h₁ (ae_of_all _ h₂)).trans h₃.le

theorem mixLaw_point_left (h : C(unitInterval×X,X)) (h₀ : ∀y,h (0,y)=y) (ν : ProbabilityMeasure X) :
    mixLaw h (pointLaw 0) ν=ν := by
  apply Subtype.ext
  change ((Measure.dirac 0).prod (ν : Measure X)).map h=ν
  rw [Measure.dirac_prod,Measure.map_map h.continuous.measurable measurable_prodMk_left]
  change (ν:Measure X).map (fun y=>h (0,y))=ν
  simp_rw [h₀];exact Measure.map_id

theorem mixLaw_point_right (h : C(unitInterval×X,X)) (a : X) (h₁ : ∀y,h (1,y)=a) (ν : ProbabilityMeasure X) :
    mixLaw h (pointLaw 1) ν=pointLaw a := by
  apply Subtype.ext
  change ((Measure.dirac 1).prod (ν : Measure X)).map h=Measure.dirac a
  rw [Measure.dirac_prod,Measure.map_map h.continuous.measurable measurable_prodMk_left]
  change (ν:Measure X).map (fun y=>h (1,y))=Measure.dirac a
  simp [h₁,Measure.map_const]

/-- No weak-limit or compactness assumption about the varying tail laws. -/
theorem mixLaw_collapse {L : Type*} {l : Filter L} (h : C(unitInterval×X,X)) (a : X)
    (ha : ∀y,h (1,y)=a) (μ : L→ProbabilityMeasure unitInterval) (ν : L→ProbabilityMeasure X)
    (hm : Tendsto μ l (𝓝 (pointLaw (1:unitInterval)))) :
    Tendsto (fun i=>mixLaw h (μ i) (ν i)) l (𝓝 (pointLaw a)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let F : C(X,ℝ) := f.toContinuousMap
  let H := mixError h a F
  have hz : H 1=0 := by
    have he : (F.comp h).curry 1=ContinuousMap.const X (F a) := by ext y;exact congrArg F (ha y)
    change ‖(F.comp h).curry 1-ContinuousMap.const X (F a)‖=0
    rw [he,sub_self,norm_zero]
  have he : Tendsto (fun i=>∫x,H x ∂(μ i : Measure unitInterval)) l (𝓝 0) := by
    have ht := ((ProbabilityMeasure.continuous_integral_continuousMap H).continuousAt.tendsto.comp hm)
    simpa [pointLaw,hz,Function.comp_def] using ht
  have rend : (∫x,f x ∂(pointLaw a : Measure X))=F a := integral_dirac _ _
  rw [rend,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with i hi
  exact (integral_mix_error h a F (μ i) (ν i)).trans_lt hi

#print axioms mixLaw_collapse
end Release007.Analytic