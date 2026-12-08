import Release007.AnalyticSandwichDerivative
import Release007.AnalyticDirichletVertex
import Release007.AnalyticExteriorRate
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
/-! # Exterior derivative at a moving physical vertex, with the true Dirichlet law
Controls all simultaneous approaches to the vertex, including weights tending to
arbitrary proper faces. No assumed differentiability, uniformity or support limits. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem kl_tendsto_right {J : Type*} {l:Filter J} {B:J→Mat I} {A B₀:Mat I}
    (hB:∀j,(B j).PosDef) (h₀:B₀.PosDef) (H:Tendsto B l (𝓝 B₀)) :
    Tendsto (fun j=>Graded.rawKL A (B j)) l (𝓝 (Graded.rawKL A B₀)) := by
  let tr := (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.continuousAt.tendsto.comp (tr.continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (log_tendsto_faithful hB h₀ H))))

theorem exterior_vertex {A:Mat I} (hA:A.PosDef) (n:ℕ) (B:Fin (n+1)→Mat I)
    (hB:∀i,(B i).PosDef) {J:Type*} {l:Filter J} (t:J→ℝ) (u:J→Fin (n+1)→ℝ) (p:Fin (n+1)→ℝ)
    (ht:∀j,0<t j) (hu:∀j i,0<u j i) (hs:∀j,∑i,u j i=1) (hp:∀i,0≤p i) (hsp:∑i,p i=1)
    (T:Tendsto t l (𝓝 0)) (U:∀i,Tendsto (fun j=>u j i) l (𝓝 (p i))) :
    Tendsto (fun j=>(exteriorProfile A n B (t j) (u j)-A.trace.re)/t j) l
      (𝓝 (∑i,p i*Graded.rawKL A (B i))) := by
  classical
  letI : MeasurableSpace (Mat I) := borel _
  letI : BorelSpace (Mat I) := ⟨rfl⟩
  let S := convexHull ℝ (range B)
  have cS : Convex ℝ S := convex_convexHull _ _
  letI : CompactSpace S := isCompact_iff_compactSpace.mp ((finite_range B).isCompact_convexHull)
  let Bs (i) : S := ⟨B i,subset_convexHull ℝ _ (mem_range_self i)⟩
  have hinc : range B ⊆ {M : Mat I | M.PosDef} := by rintro M ⟨i,rfl⟩;exact hB i
  have hS (Y:S):(Y:Mat I).PosDef := convexHull_min hinc (matrix_pd_convex (I:=I)) Y.2
  let μ (j:J) := dirLaw (X:=S) (affineMix (S:=S) cS) n (fun i=>t j*u j i) Bs
  obtain ⟨ν,hν,intν⟩ := dirLaw_zero_total (affineMix (S:=S) cS) (affineMix_zero cS)
    (affineMix_one cS) n t u Bs p ht hu hs hp hsp T U
  let F (j:J) : C(S,ℝ) := ⟨fun y=>qExtended (1+t j) A y,(sandwich_continuousOn hA _).comp_continuous
    continuous_subtype_val (fun y=>hS y)⟩
  let G : C(S,ℝ) := ⟨fun y=>Graded.rawKL A y,continuous_iff_continuousAt.2 fun y=>
    kl_tendsto_right hS (hS y) continuous_subtype_val.continuousAt.tendsto⟩
  let Q (j:J) : C(S,ℝ) := ⟨fun y=>(F j y-A.trace.re)/t j,((F j).continuous.sub continuous_const).div_const _⟩
  have QU : TendstoUniformly (fun j y=>Q j y) G l := by
    apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    apply tendstoLocallyUniformly_iff_forall_tendsto.2
    intro y
    let m := l ×ˢ 𝓝 y
    have H : Tendsto (fun q:J×S=>(q.2:Mat I)) m (𝓝 (y:Mat I)) :=
      continuous_subtype_val.continuousAt.tendsto.comp tendsto_snd
    have g : Tendsto (fun q:J×S=>G q.2) m (𝓝 (G y)) := G.continuous.continuousAt.tendsto.comp tendsto_snd
    have s := sandwiched_order_one (l:=m) (fun q:J×S=>t q.1) (fun q=>(q.2:Mat I)) hA
      (fun q=>hS q.2) (hS y) (fun q=>ht q.1) (T.comp tendsto_fst) H
    have z : Tendsto (fun q:J×S=>Q q.1 q.2) m (𝓝 (G y)) := by
      simpa only [Q,F,G,ContinuousMap.coe_mk,qExtended,if_pos (hS _)] using s
    exact (g.prodMk_nhds z).mono_right (nhds_le_uniformity _)
  have Qlim : Tendsto Q l (𝓝 G) := ContinuousMap.tendsto_iff_tendstoUniformly.2 QU
  have Glim := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp hν
  have mass (j:J) : exteriorProfile A n B (t j) (u j)=∫y,F j y ∂(μ j:Measure S) :=
    dirAvg_eq_integral cS n _ (fun i=>mul_pos (ht j) (hu j i)) Bs _ (F j) (fun _=>rfl)
  have eq (j:J) : (exteriorProfile A n B (t j) (u j)-A.trace.re)/t j
      =∫y,Q j y ∂(μ j:Measure S) := by
    change _=∫y,(F j y-A.trace.re)/t j ∂(μ j:Measure S)
    rw [integral_div,integral_sub (compact_integrable _ _) (integrable_const _),mass]
    simp
  have endval : (∫y,G y ∂(ν:Measure S))=∑i,p i*Graded.rawKL A (B i) := intν G
  rw [←endval,Metric.tendsto_nhds]
  rw [Metric.tendsto_nhds] at Qlim Glim
  intro ε he
  filter_upwards [Qlim (ε/2) (half_pos he),Glim (ε/2) (half_pos he)] with j hq hg
  rw [eq,Real.dist_eq]
  rw [dist_eq_norm] at hq
  rw [Real.dist_eq] at hg
  change |(∫y,G y ∂(μ j:Measure S))-(∫y,G y ∂(ν:Measure S))|<ε/2 at hg
  exact (abs_sub_le (∫y,Q j y ∂(μ j:Measure S)) (∫y,G y ∂(μ j:Measure S)) (∫y,G y ∂(ν:Measure S))).trans_lt
    (by linarith [integral_uniform_bound (μ j:Measure S) (Q j) G])

#print axioms exterior_vertex
end Release007.Analytic.QuantumHinge