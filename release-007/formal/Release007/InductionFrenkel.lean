import Release007.InductionFrenkelIntegrals
/-! **Frenkel's integral representation of quantum relative entropy.**
For any two *unnormalized*, faithful complex finite-dimensional matrices,
the true Umegaki trace divergence equals the trace imbalance plus the two
actual physical testing-curve integrals. Not restricted to commuting
matrices, a qubit, trace-one inputs, or a semiclassical test.

Mathematical sources: P. E. Frenkel, *Integral formula for quantum relative
entropy implies data processing inequality*, Quantum 7, 1102 (2023);
G. Yoeli and G. Gour, *A half-page proof of Frenkel's integral formula*,
arXiv:2612.06196v1, §II (common-shift approach).
-/
noncomputable section
namespace Release007.Induction.Frenkel
open Set MeasureTheory Relative Analytic.QuantumHinge
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 950000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

theorem density_integrable (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian):
    Integrable (density ha hb) ((volume:Measure ℝ).prod volume):=by
  apply (integrable_prod_iff (density_measurable a b ha hb).aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall (fun r=>(shift_marginal a b ha hb r).1),?_⟩
  have e:(fun r=>∫t,‖density ha hb (r,t)‖)=(Ioi 0).indicator (shiftMix a b):=by
    funext r;simp only [Real.norm_eq_abs,abs_of_nonneg (density_nn ha hb _)];exact (shift_marginal a b ha hb r).2
  rw [e];exact (integrable_indicator_iff measurableSet_Ioi).2 (mixture_integral a b ha).1

theorem fractions (ha:A.IsHermitian) (hb:B.IsHermitian) (t:ℝ):
   (∫r,sig wf ha hb (r,t))=(Ioi 1).indicator (fun t=>hingeProfile ha hb t/t) t ∧
   (∫r,sig wr hb ha (r,t))=(Ioi 1).indicator (fun t=>hingeProfile hb ha t/t^2) t:=by
  constructor
  · rw [(phy_marginal wf ha hb t).2]
    by_cases ht:1<t
    · rw [Set.indicator_of_mem (show t∈Ioi 1 from ht),Set.indicator_of_mem (show t∈Ioi 1 from ht),wf,if_pos ht,forwardWeight]
      field_simp [(sub_pos.mpr ht).ne',(lt_trans zero_lt_one ht).ne'] <;> ring
    · rw [Set.indicator_of_notMem (show t∉Ioi 1 from ht),Set.indicator_of_notMem (show t∉Ioi 1 from ht)]
  · rw [(phy_marginal wr hb ha t).2]
    by_cases ht:1<t
    · rw [Set.indicator_of_mem (show t∈Ioi 1 from ht),Set.indicator_of_mem (show t∈Ioi 1 from ht),wr,if_pos ht,reverseWeight]
      field_simp [(sub_pos.mpr ht).ne',(lt_trans zero_lt_one ht).ne'] <;> ring
    · rw [Set.indicator_of_notMem (show t∉Ioi 1 from ht),Set.indicator_of_notMem (show t∉Ioi 1 from ht)]

theorem faithful_identity (ha:A.PosDef) (hb:B.PosDef):
    IntegrableOn (fun t=>hingeProfile ha.1 hb.1 t/t) (Ioi 1) ∧
    IntegrableOn (fun t=>hingeProfile hb.1 ha.1 t/t^2) (Ioi 1) ∧
    Graded.rawKL A B=A.trace.re-B.trace.re+
      (∫t in Ioi (1:ℝ),hingeProfile ha.1 hb.1 t/t)+(∫t in Ioi (1:ℝ),hingeProfile hb.1 ha.1 t/t^2):=by
  let a:=Relative.canonical _ ha
  let b:=Relative.canonical _ hb
  let u:ℝ→ℝ:=(Ioi 1).indicator (fun t=>hingeProfile ha.1 hb.1 t/t)
  let v:ℝ→ℝ:=(Ioi 1).indicator (fun t=>hingeProfile hb.1 ha.1 t/t^2)
  have hd:=density_integrable a b ha.1 hb.1
  have cm:=cuts_measurable a b ha.1 hb.1
  have up(x:ℝ×ℝ):0≤sig wf ha.1 hb.1 x:=mul_nonneg (wf_nn _) (cut_nn _ _)
  have vp(x:ℝ×ℝ):0≤sig wr hb.1 ha.1 x:=mul_nonneg (wr_nn _) (cut_nn _ _)
  have hu:Integrable (sig wf ha.1 hb.1) ((volume:Measure ℝ).prod volume):=by
    apply hd.mono' (((w_measurable.1.comp measurable_snd).mul cm.1).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x=>by change ‖sig wf ha.1 hb.1 x‖ ≤ density ha.1 hb.1 x;rw [Real.norm_of_nonneg (up _)];exact le_add_of_nonneg_right (vp x))
  have hv:Integrable (sig wr hb.1 ha.1) ((volume:Measure ℝ).prod volume):=by
    apply hd.mono' (((w_measurable.2.comp measurable_snd).mul cm.2).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x=>by change ‖sig wr hb.1 ha.1 x‖ ≤ density ha.1 hb.1 x;rw [Real.norm_of_nonneg (vp _)];exact le_add_of_nonneg_left (up x))
  have eu:(fun t=>∫r,sig wf ha.1 hb.1 (r,t))=u:=funext (fun t=>(fractions ha.1 hb.1 t).1)
  have ev:(fun t=>∫r,sig wr hb.1 ha.1 (r,t))=v:=funext (fun t=>(fractions ha.1 hb.1 t).2)
  have hiu:Integrable u:=eu ▸ hu.integral_prod_right
  have hiv:Integrable v:=ev ▸ hv.integral_prod_right
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).1 hiu,(integrable_indicator_iff measurableSet_Ioi).1 hiv,?_⟩
  have swap:=integral_integral_swap (f:=fun r t:ℝ=>density ha.1 hb.1 (r,t)) hd
  have er(r:ℝ): (∫ t,density ha.1 hb.1 (r,t))=(Ioi 0).indicator (shiftMix a b) r:=(shift_marginal a b ha.1 hb.1 r).2
  have et(t:ℝ):(∫r,density ha.1 hb.1 (r,t))=u t+v t:=by
    unfold density;rw [integral_add (phy_marginal wf ha.1 hb.1 t).1 (phy_marginal wr hb.1 ha.1 t).1]
    exact congrArg₂ (·+·) ((fractions ha.1 hb.1 t).1) ((fractions ha.1 hb.1 t).2)
  simp only [er,et,integral_indicator measurableSet_Ioi,(mixture_integral a b ha.1).2,integral_add hiu hiv] at swap
  change _=(∫t,u t)+(∫t,v t) at swap
  simp only [u,v,integral_indicator measurableSet_Ioi] at swap
  linarith only [swap]

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.faithful_identity