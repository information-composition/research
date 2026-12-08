import Release007.AnalyticHockeyTail
import Release007.AnalyticDirichletVertex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Joint actual order-one derivative of the alternate quantum moment
Uniformly valid when the denominator ranges over an arbitrary compact faithful
set. The limiting coefficient is the genuine two-sided Frenkel integral. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge

theorem posIntegral_eq_interval (f:ℝ→ℝ) {R:ℝ} (hr:0≤R) (hc:Continuous f) (hz:∀x>R,f x=0) :
    (∫x:ℝ in Ioi 0,f x)=∫x:ℝ in (0:ℝ)..R,f x:=by
  rw [intervalIntegral.integral_of_le hr]
  have hi:=integrableOn_tail (c:=0) (R:=R) f hc.continuousOn hz
  have eq:Ioi (0:ℝ)=Ioc 0 R ∪ Ioi R:=by
    ext x
    simp only [mem_Ioi,mem_Ioc,mem_union]
    constructor
    · intro h
      by_cases hx:x≤R
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr (lt_of_not_ge hx)
    · intro h
      rcases h with h|h
      · exact h.1
      · exact hr.trans_lt h
  have hd:Disjoint (Ioc 0 R) (Ioi R):=Set.disjoint_left.2 fun x h hx=>(lt_irrefl x) (h.2.trans_lt hx)
  rw [eq,setIntegral_union hd measurableSet_Ioi (hi.mono_set (fun _ h=>h.1.le)) (hi.mono_set (fun _ h=>hr.trans h.le)),
    setIntegral_eq_zero_of_forall_eq_zero (t:=Ioi R) (μ:=volume) (fun x hx=>hz x hx),add_zero]

variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
theorem uniform_sandwich_order {S:Set (Mat I)} [CompactSpace S] [Nonempty S]
    (hS:∀b:S,(b:Mat I).PosDef) {A:Mat I} (ha:A.PosDef) :
    ∃R:ℝ,1<R ∧ ∀b:S,A≤R • (b:Mat I) ∧ (b:Mat I)≤R • A:=by
  obtain ⟨m,M,hm,hM,fa,fb,ca,cb⟩:=faithful_compact_bounds hS ha
  let R:=(M+1)/m+1
  have hr:1<R:=by dsimp [R];linarith [div_pos (by linarith : 0<M+1) hm]
  have lo:R*m≥M:=by dsimp [R];rw [add_mul,div_mul_cancel₀ _ hm.ne',one_mul];linarith
  have all {U V:Mat I} (cu:entryBudget U≤M) (fv:∀v:UnitRay I,m≤rayValue V v) (hu:U.PosDef) (hv:V.PosDef) : U≤R • V := by
    apply ray_order hu.1 hv.1;intro v
    exact ((le_abs_self _).trans ((ray_upper_budget U v).trans cu)).trans (lo.trans (mul_le_mul_of_nonneg_left (fv v) (by linarith)))
  exact ⟨R,hr,fun b=>⟨all ca (fb b) ha (hS b),all (cb b) fa (hS b) ha⟩⟩

theorem tails_continuous {S:Set (Mat I)} [CompactSpace S] [Nonempty S]
    (hS:∀b:S,(b:Mat I).PosDef) {A:Mat I} (ha:A.PosDef) :
    Continuous (fun p:ℝ×S=>tails p.1 A (p.2:Mat I)) := by
  obtain ⟨R,hr,ord⟩:=uniform_sandwich_order hS ha
  let F (q:ℝ×S) (x:ℝ):=weight q.1 (curve A (q.2:Mat I)) x+weight (-(1+q.1)) (curve (q.2:Mat I) A) x
  have cF:Continuous F.uncurry:=by
    apply continuous_iff_continuousAt.2
    intro z
    have b:ContinuousAt (fun z:(ℝ×S)×ℝ=>(z.1.2:Mat I)) z:=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousAt
    have t:ContinuousAt (fun z:(ℝ×S)×ℝ=>z.1.1) z := (continuous_fst.comp continuous_fst).continuousAt
    have x:ContinuousAt (fun z:(ℝ×S)×ℝ=>z.2) z := continuous_snd.continuousAt
    have C:=curve_tendsto (fun _=>ha.1) (fun z':(ℝ×S)×ℝ=>(hS z'.1.2).1) ha.1 (hS z.1.2).1
      tendsto_const_nhds b.tendsto (Real.continuous_exp.continuousAt.tendsto.comp x.tendsto)
    have D:=curve_tendsto (fun z':(ℝ×S)×ℝ=>(hS z'.1.2).1) (fun _=>ha.1) (hS z.1.2).1 ha.1
      b.tendsto tendsto_const_nhds (Real.continuous_exp.continuousAt.tendsto.comp x.tendsto)
    exact ((Real.continuous_exp.continuousAt.tendsto.comp (t.mul x).tendsto).mul C).add
      ((Real.continuous_exp.continuousAt.tendsto.comp (((continuousAt_const.add t).neg).mul x).tendsto).mul D)
  have eq (q:ℝ×S):tails q.1 A (q.2:Mat I)=∫x:ℝ in 0..Real.log R,F q x := by
    apply posIntegral_eq_interval _ (Real.log_nonneg hr.le)
    · exact cF.comp (continuous_const.prodMk continuous_id)
    · intro x hx
      have rx:R≤Real.exp x:=((Real.log_lt_iff_lt_exp (by linarith)).1 hx).le
      have e₁:=curve_zero_of_le ha (hS q.2) ((ord q.2).1.trans (smul_le_smul_of_nonneg_right rx (hS q.2).posSemidef.nonneg))
      have e₂:=curve_zero_of_le (hS q.2) ha ((ord q.2).2.trans (smul_le_smul_of_nonneg_right rx ha.posSemidef.nonneg))
      simp [F,weight,e₁,e₂]
  simp_rw [eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF _ _

theorem moment_jet_on_support {S:Set (Mat I)} [CompactSpace S] [Nonempty S]
    (hS:∀b:S,(b:Mat I).PosDef) {A:Mat I} (ha:A.PosDef) {J:Type*} {l:Filter J}
    {t:J→ℝ} {B:J→S} {b:S} (ht:∀j,0<t j) (T:Tendsto t l (𝓝 0)) (H:Tendsto B l (𝓝 b)) :
    Tendsto (fun j=>(moment (t j) A (B j:Mat I)-A.trace.re)/t j) l (𝓝 (frenkelLog A (b:Mat I))) := by
  let tr:=(Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  have TB:=Complex.continuous_re.continuousAt.tendsto.comp (tr.continuous.continuousAt.tendsto.comp
    (continuous_subtype_val.continuousAt.tendsto.comp H))
  have TT:=(tails_continuous hS ha).continuousAt.tendsto.comp (T.prodMk_nhds H)
  have lim: Tendsto (fun j=>A.trace.re-(B j:Mat I).trace.re+(1+t j)*tails (t j) A (B j:Mat I)) l
      (𝓝 (A.trace.re-(b:Mat I).trace.re+(1+0)*tails 0 A b)):=
    (tendsto_const_nhds.sub TB).add ((tendsto_const_nhds.add T).mul TT)
  change Tendsto _ l (𝓝 (A.trace.re-(b:Mat I).trace.re+tails 0 A b))
  apply (show Tendsto (fun j=>A.trace.re-(B j:Mat I).trace.re+(1+t j)*tails (t j) A (B j:Mat I))
    l (𝓝 (A.trace.re-(b:Mat I).trace.re+tails 0 A b)) from by simpa using lim).congr'
  filter_upwards with j
  rw [moment_expansion ha (hS (B j)) (ht j)]
  field_simp [(ht j).ne'] <;> ring

#print axioms tails_continuous
#print axioms moment_jet_on_support
end Release007.Analytic.Hockey