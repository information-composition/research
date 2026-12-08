import Release007.HarmonicGluingSelection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
/-! # Uniform sign stability across compact order/direction families
A strictly positive derivative at a shared vertex in *all* directions of a
compact family gives a single width AND a single ε budget working from both sides.
No pointwise-for-uniform exchange. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Release007.GluingStability
variable {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]

theorem compact_tube (s:Set B) (hs:IsCompact s) (a:A) (P:A×B→Prop)
    (h:∀b∈s,∀ᶠ u in 𝓝 (a,b),P u):∀ᶠ x in 𝓝 a,∀b∈s,P (x,b):=by
  have hn:{u|P u}∈𝓝 a ×ˢ 𝓝ˢ s:=hs.mem_prod_nhdsSet_of_forall (fun b hb=>by simpa only [←nhds_prod_eq] using h b hb)
  obtain ⟨U,hU,T,hT,inc⟩:=Filter.mem_prod_iff.mp hn
  filter_upwards [hU] with x hx
  exact fun b hb=>inc ⟨hx,subset_of_mem_nhdsSet hT hb⟩
theorem compact_positive (s:Set B) (hs:IsCompact s) (a:A) (f:A×B→ℝ)
    (hc:∀b∈s,ContinuousAt f (a,b)) (h:∀b∈s,0<f (a,b)):∀ᶠ x in 𝓝 a,∀b∈s,0<f (x,b):=
  compact_tube s hs a _ (fun b hb=>(hc b hb).eventually_const_lt (h b hb))

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def atLine (f:ℝ×E→ℝ) (x:E) (ε:ℝ) (w:E) (t:ℝ):ℝ:=f (ε,x+t • w)
def gradLine (f:ℝ×E→ℝ) (x:E) (u:(ℝ×ℝ)×E):ℝ:=
   fderiv ℝ f (u.1.1,x+u.1.2 • u.2) (0,u.2)

theorem line_derivative (f:ℝ×E→ℝ) (x:E) (ε:ℝ) (w:E) (t:ℝ) (hd:DifferentiableAt ℝ f (ε,x+t • w)):
    HasDerivAt (atLine f x ε w) (gradLine f x ((ε,t),w)) t:=by
  have path:HasDerivAt (fun s:ℝ=>(ε,x+s • w)) (0,w) t:=by
    apply HasDerivAt.prodMk
    · exact hasDerivAt_const t ε
    · simpa only [Pi.add_apply,id_eq,one_smul,zero_add] using (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const w)
  exact hd.hasFDerivAt.comp_hasDerivAt t path

theorem gradLine_continuousAt_zero (f:ℝ×E→ℝ) (x:E) (w:E) (hf:ContDiffAt ℝ 1 f (0,x)):
    ContinuousAt (gradLine f x) ((0,0),w):=by
  let loc(u:(ℝ×ℝ)×E):ℝ×E:=(u.1.1,x+u.1.2 • u.2)
  have locC:Continuous loc:=by dsimp [loc];fun_prop
  have hg:ContinuousAt (fun u=>(fderiv ℝ f) (loc u)) ((0,0),w):=by
    have h:ContinuousAt (fderiv ℝ f) (loc ((0,0),w)):=by simpa [loc] using hf.continuousAt_fderiv (by norm_num)
    exact h.comp locC.continuousAt
  exact hg.clm_apply (show ContinuousAt (fun u:(ℝ×ℝ)×E=>((0:ℝ),u.2)) ((0,0),w) by fun_prop)

/-- A genuine uniform two-sided interval of strictly increasing perturbations in
all directions: for matched vertices (value 0) this immediately gives the correct
negative and positive signs on the inward/outward halves. -/
theorem uniform_linear_collar (f:ℝ×E→ℝ) (x:E) (W:Set E) (hW:IsCompact W)
    (hf:ContDiffAt ℝ 1 f (0,x)) (hd:∀ᶠ z in 𝓝 ((0:ℝ),x),DifferentiableAt ℝ f z)
    (hpos:∀w∈W,0<gradLine f x ((0,0),w)):
    ∃r:ℝ,0<r ∧ ∀ε,|ε|<r→∀w∈W,StrictMonoOn (atLine f x ε w) (Ioo (-r) r) ∧
      ∀t∈Ioo (-r) r,0<deriv (atLine f x ε w) t:=by
  have hlocal(w:E)(hw:w∈W):∀ᶠ u:((ℝ×ℝ)×E) in 𝓝 ((0,0),w),
      DifferentiableAt ℝ f (u.1.1,x+u.1.2 • u.2) ∧ 0<gradLine f x u:=by
    have lc:Tendsto (fun u:(ℝ×ℝ)×E=>(u.1.1,x+u.1.2 • u.2)) (𝓝 ((0,0),w)) (𝓝 ((0:ℝ),x)):=by
      have hc:Continuous (fun u:(ℝ×ℝ)×E=>(u.1.1,x+u.1.2 • u.2)):=by fun_prop
      simpa only [zero_smul,add_zero] using (hc.continuousAt (x:=((0,0),w))).tendsto
    exact (lc.eventually hd).and ((gradLine_continuousAt_zero f x w hf).eventually_const_lt (hpos w hw))
  have hu:=compact_tube W hW ((0:ℝ),0) _ hlocal
  obtain ⟨r,hr,hh⟩:=Metric.mem_nhds_iff.mp hu
  refine ⟨r,hr,?_⟩
  intro ε hε w hw
  have localDer(t:ℝ)(ht:t∈Ioo (-r) r):HasDerivAt (atLine f x ε w) (gradLine f x ((ε,t),w)) t ∧ 0<gradLine f x ((ε,t),w):=by
    have inside:(ε,t)∈Metric.ball ((0:ℝ),0) r:=by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      exact ⟨hε,abs_lt.mpr ht⟩
    obtain ⟨h₀,h₁⟩:=hh inside w hw
    exact ⟨line_derivative f x ε w t h₀,h₁⟩
  have der(t:ℝ)(ht:t∈Ioo (-r) r):0<deriv (atLine f x ε w) t:=by rw [(localDer t ht).1.deriv];exact (localDer t ht).2
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun t ht=>(localDer t ht).1.continuousAt.continuousWithinAt) ?_,der⟩
  intro t ht;exact der t (interior_subset ht)

theorem uniform_margin_collar (f:ℝ×E→ℝ) (x:E) (W:Set E) (hW:IsCompact W)
    (hf:ContDiffAt ℝ 1 f (0,x)) (hd:∀ᶠ z in 𝓝 ((0:ℝ),x),DifferentiableAt ℝ f z)
    (η:ℝ) (hη:0≤η) (hpos:∀w∈W,η<gradLine f x ((0,0),w)):
    ∃r:ℝ,0<r ∧ ∀ε,|ε|<r→∀w∈W,StrictMonoOn (atLine f x ε w) (Ioo (-r) r) ∧
      ∀t∈Ioo (-r) r,η<deriv (atLine f x ε w) t:=by
  have hlocal(w:E)(hw:w∈W):∀ᶠ u:((ℝ×ℝ)×E) in 𝓝 ((0,0),w),
      DifferentiableAt ℝ f (u.1.1,x+u.1.2 • u.2) ∧ η<gradLine f x u:=by
    have lc:Tendsto (fun u:(ℝ×ℝ)×E=>(u.1.1,x+u.1.2 • u.2)) (𝓝 ((0,0),w)) (𝓝 ((0:ℝ),x)):=by
      have hc:Continuous (fun u:(ℝ×ℝ)×E=>(u.1.1,x+u.1.2 • u.2)):=by fun_prop
      simpa only [zero_smul,add_zero] using (hc.continuousAt (x:=((0,0),w))).tendsto
    exact (lc.eventually hd).and ((gradLine_continuousAt_zero f x w hf).eventually_const_lt (hpos w hw))
  have hu:=compact_tube W hW ((0:ℝ),0) _ hlocal
  obtain ⟨r,hr,hh⟩:=Metric.mem_nhds_iff.mp hu
  refine ⟨r,hr,?_⟩
  intro ε hε w hw
  have localDer(t:ℝ)(ht:t∈Ioo (-r) r):HasDerivAt (atLine f x ε w) (gradLine f x ((ε,t),w)) t ∧ η<gradLine f x ((ε,t),w):=by
    have inside:(ε,t)∈Metric.ball ((0:ℝ),0) r:=by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      exact ⟨hε,abs_lt.mpr ht⟩
    obtain ⟨h₀,h₁⟩:=hh inside w hw
    exact ⟨line_derivative f x ε w t h₀,h₁⟩
  have der(t:ℝ)(ht:t∈Ioo (-r) r):η<deriv (atLine f x ε w) t:=by rw [(localDer t ht).1.deriv];exact (localDer t ht).2
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun t ht=>(localDer t ht).1.continuousAt.continuousWithinAt) ?_,der⟩
  intro t ht;exact hη.trans_lt (der t (interior_subset ht))

end Release007.GluingStability
#print axioms Release007.GluingStability.uniform_linear_collar


