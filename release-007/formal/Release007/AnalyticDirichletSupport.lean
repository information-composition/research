import Release007.AnalyticDirichletWeak
import Mathlib.MeasureTheory.Measure.OpenPos
/-! # Strict Dirichlet mass near every active endpoint
The hypothesis needed to transport strict sandwiched-Rényi loss from a single
denominator state to the true Dirichlet average is proved with genuine
positive local measure. No positivity-of-the-average premise is assumed. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology unitInterval ENNReal
namespace Release007.Analytic
def ChargesAt {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X) (x : X) :=
  ∀ U : Set X, IsOpen U → x∈U → 0<μ U

theorem beta_charges {p q : ℝ} (hp : 0<p) (hq : 0<q) (z : unitInterval) :
    ChargesAt (closedBeta p q) z := by
  intro U hU hz
  let S := clipI ⁻¹' U
  have ho : IsOpen S := hU.preimage clipI_cont
  have hue : clipI (z:ℝ)=z := Subtype.ext (clipI_of_mem _ z.2)
  have hsz : (z:ℝ)∈S := by change clipI (z:ℝ)∈U;simpa [hue] using hz
  have hcl : (z:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)];exact z.2
  have hne : (S∩Ioo (0:ℝ) 1).Nonempty := (mem_closure_iff.1 hcl) S ho hsz
  have hv := (ho.inter isOpen_Ioo).measure_pos volume hne
  have hm : Measurable (betaPDF p q) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [closedBeta,if_neg hp.not_ge,if_neg hq.not_ge,Measure.map_apply clipI_cont.measurable hU.measurableSet,
    betaMeasure,withDensity_apply _ ho.measurableSet,setLIntegral_pos_iff hm]
  apply hv.trans_le (measure_mono ?_)
  intro x hx
  exact ⟨show betaPDF p q x≠0 from (ENNReal.ofReal_pos.2 (betaPDFReal_pos hx.2.1 hx.2.2 hp hq)).ne',hx.1⟩

theorem point_charges {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (x : X) : ChargesAt (pointLaw x : Measure X) x := by
  intro U hU hx
  change 0<Measure.dirac x U
  simp [Measure.dirac_apply' _ hU.measurableSet,hx]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
theorem mixLaw_charges (h : C(unitInterval×X,X)) (μ : ProbabilityMeasure unitInterval) (ν : ProbabilityMeasure X)
    {x : unitInterval} {y : X} (hx : ChargesAt (μ:Measure unitInterval) x) (hy : ChargesAt (ν:Measure X) y) :
    ChargesAt (mixLaw h μ ν : Measure X) (h (x,y)) := by
  intro U hU hu
  change 0<((μ:Measure unitInterval).prod (ν:Measure X)).map h U
  rw [Measure.map_apply h.continuous.measurable hU.measurableSet]
  have hp : h ⁻¹' U∈𝓝 (x,y) := (hU.preimage h.continuous).mem_nhds hu
  obtain ⟨V,W,hV,hxV,hW,hyW,hsub⟩ := mem_nhds_prod_iff'.1 hp
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.2 (mul_ne_zero (hx V hV hxV).ne' (hy W hW hyW).ne')

/-- Every specified atom belongs to the topological support of the FULL
Dirichlet averaged law, not merely of the univariate density. -/
theorem dirLaw_charges (mix : X→C(unitInterval×X,X)) (h₀ : ∀a y,mix a (0,y)=y)
    (h₁ : ∀a y,mix a (1,y)=a) (n : ℕ) (p : Fin (n+1)→ℝ) (hp : ∀i,0<p i) (v : Fin (n+1)→X)
    (i : Fin (n+1)) : ChargesAt (dirLaw mix n p v : Measure X) (v i) := by
  induction n with
  | zero => have h : i=0 := Fin.ext (by omega);rw [h];exact point_charges _
  | succ n ih =>
    have hq : 0<∑j : Fin (n+1),p j.succ := Finset.sum_pos (fun j _ => hp _) Finset.univ_nonempty
    have tail (j : Fin (n+1)) := ih (fun j=>p j.succ) (fun i=>hp i.succ) (fun j=>v j.succ) j
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [dirLaw]
      simpa only [h₁] using mixLaw_charges (mix (v 0)) (probBeta (p 0) _) (dirLaw mix n (fun j=>p j.succ) (fun j=>v j.succ))
        (x:=1) (y:=v (Fin.succ 0)) (beta_charges (hp 0) hq 1) (tail 0)
    · rw [dirLaw]
      simpa only [h₀] using mixLaw_charges (mix (v 0)) (probBeta (p 0) _) (dirLaw mix n (fun j=>p j.succ) (fun j=>v j.succ))
        (x:=0) (y:=v j.succ) (beta_charges (hp 0) hq 0) (tail j)

/-- Endpoint strictness plus weak pointwise comparison imply strict integral
comparison. This is what the [Jenčová] equality case furnishes to (8). -/
theorem strict_average_of_vertex {μ : Measure X} [IsProbabilityMeasure μ] {x : X} (hx : ChargesAt μ x)
    (F G : C(X,ℝ)) (h : ∀y,G y≤F y) (hv : G x<F x) :
    (∫y,G y ∂μ)<∫y,F y ∂μ := by
  rw [←sub_pos,←integral_sub (compact_integrable _ _) (compact_integrable _ _)]
  apply (integral_pos_iff_support_of_nonneg _ (compact_integrable (F-G) _)).2
  · let U := {y : X | 0<F y-G y}
    have hU : IsOpen U := isOpen_lt continuous_const (F.continuous.sub G.continuous)
    exact (hx U hU (sub_pos.2 hv)).trans_le <| measure_mono (fun y hy => (show F y-G y≠0 from hy.ne'))
  · exact fun y=>sub_nonneg.2 (h y)

#print axioms beta_charges
#print axioms dirLaw_charges
#print axioms strict_average_of_vertex
end Release007.Analytic