import Release007.AnalyticHockeyMoment
import Release007.AnalyticQuantumCompact
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Jointly continuous all-order hockey-stick moments on faithful compact supports -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem curve_tendsto {J:Type*} {l:Filter J} {A B:J→Mat I} {a b:Mat I} {s:J→ℝ} {q:ℝ}
    (hA:∀j,(A j).IsHermitian) (hB:∀j,(B j).IsHermitian) (ha:a.IsHermitian) (hb:b.IsHermitian)
    (TA:Tendsto A l (𝓝 a)) (TB:Tendsto B l (𝓝 b)) (TS:Tendsto s l (𝓝 q)) :
    Tendsto (fun j=>curve (A j) (B j) (s j)) l (𝓝 (curve a b q)) := by
  letI : CStarAlgebra (Mat I) := {}
  let X (j:J):=A j-s j • B j
  let Y:=a-q • b
  have H:Tendsto X l (𝓝 Y):=TA.sub (TS.smul TB)
  let R:=‖Y‖+1
  let S:=Metric.closedBall (0:ℝ) R
  have hy:spectrum ℝ Y⊆S:=(spectrum.subset_closedBall_norm Y).trans (Metric.closedBall_subset_closedBall (by dsimp [R];linarith))
  have hsp:∀ᶠj in l,spectrum ℝ (X j)⊆S:=by
    filter_upwards [H.norm.eventually_lt_const (by dsimp [R];linarith : ‖Y‖<R)] with j hj
    exact (spectrum.subset_closedBall_norm (X j)).trans (Metric.closedBall_subset_closedBall hj.le)
  have C:=H.cfc (isCompact_closedBall (0:ℝ) R) (fun x:ℝ=>max x 0) hsp
    (Eventually.of_forall (fun j=>pencil_hermitian (hA j) (hB j) (s j))) hy (pencil_hermitian ha hb q)
    ((continuous_id.max continuous_const).continuousOn)
  let tr:=(Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.continuousAt.tendsto.comp (tr.continuous.continuousAt.tendsto.comp C)

theorem curve_zero_of_le {A B:Mat I} (ha:A.PosDef) (hb:B.PosDef) {s:ℝ} (h:A≤s • B) :
    curve A B s=0 := by
  rw [curve_eq ha.1 hb.1,hingeProfile]
  exact positiveTrace_of_nonpos _ (by simpa only [neg_sub] using Matrix.le_iff.1 h)

theorem curve_bound {A B:Mat I} (ha:A.PosDef) (hb:B.PosDef) {s:ℝ} (hs:0≤s) : curve A B s≤A.trace.re:=by
  let X:=pencil_hermitian ha.1 hb.1 s
  have up:=true_positive_trace ha.1 _ (projector_attains X).1
  rw [positiveTrace_of_nonneg _ ha.posSemidef] at up
  rw [curve_test ha.1 hb.1]
  exact (sub_le_self _ (mul_nonneg hs (projector_pair_pos X hb.posSemidef))).trans up

theorem moment_tendsto_bounded {J:Type*} {l:Filter J} [l.IsCountablyGenerated]
    {A B:J→Mat I} {a b:Mat I} {t:J→ℝ} {t₀ R M:ℝ}
    (hA:∀j,(A j).PosDef) (hB:∀j,(B j).PosDef) (ha:a.PosDef) (hb:b.PosDef)
    (TA:Tendsto A l (𝓝 a)) (TB:Tendsto B l (𝓝 b)) (T:Tendsto t l (𝓝 t₀)) (ht:0<t₀)
    (hR:0<R) (hM:0≤M) (ord:∀j,A j≤R • B j) (cap:∀j,(A j).trace.re≤M) :
    Tendsto (fun j=>moment (t j) (A j) (B j)) l (𝓝 (moment t₀ a b)) := by
  classical
  let m:=t₀/2
  let N:=t₀+1
  let E:=Iic (Real.log R)
  let W:=E.indicator (fun x:ℝ=>(Real.exp (m*x)+Real.exp (N*x))*M)
  have hi:Integrable W := (integrable_indicator_iff measurableSet_Iic).2
    (((integrableOn_exp_mul_Iic (half_pos ht) _).add
      (integrableOn_exp_mul_Iic (show 0<N by dsimp [N];linarith) _)).mul_const M)
  have H:Tendsto (fun j=>∫x:ℝ,weight (t j) (curve (A j) (B j)) x) l
      (𝓝 (∫x:ℝ,weight t₀ (curve a b) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence W ?_ ?_ hi ?_
    · exact Eventually.of_forall fun j=>((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((curve_admissible (hA j) (hB j)).cont.comp Real.continuous_exp)).aestronglyMeasurable
    · filter_upwards [T.eventually_const_lt (by dsimp [m];linarith : m<t₀),T.eventually_lt_const
        (by dsimp [N];linarith : t₀<N)] with j hmin hmax
      filter_upwards with x
      have hnn:0≤curve (A j) (B j) (Real.exp x):=curve_nonneg (hA j).1 (hB j).1 _
      dsimp only [weight]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
      change Real.exp (t j*x)*curve (A j) (B j) (Real.exp x)≤E.indicator _ x
      by_cases hx:x∈E
      · rw [Set.indicator_of_mem hx]
        apply mul_le_mul _ ((curve_bound (hA j) (hB j) (Real.exp_pos _).le).trans (cap j)) hnn (by positivity)
        by_cases h:x≤0
        · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hmin.le h)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hmax.le (le_of_not_ge h))).trans
            (le_add_of_nonneg_left (Real.exp_pos _).le)
      · rw [Set.indicator_of_notMem hx]
        have le:R≤Real.exp x:=((Real.log_lt_iff_lt_exp hR).1 (lt_of_not_ge hx)).le
        have hx':A j≤Real.exp x • B j := (ord j).trans (smul_le_smul_of_nonneg_right le (hB j).posSemidef.nonneg)
        simp [weight,curve_zero_of_le (hA j) (hB j) hx']
    · filter_upwards with x
      exact (Real.continuous_exp.continuousAt.tendsto.comp (T.mul tendsto_const_nhds)).mul (curve_tendsto (fun i=>(hA i).1) (fun i=>(hB i).1)
        ha.1 hb.1 TA TB tendsto_const_nhds)
  exact (T.mul (tendsto_const_nhds.add T)).mul H

theorem moment_on_support {S:Set (Mat I)} [CompactSpace S] [Nonempty S] (hS:∀B:S,(B:Mat I).PosDef)
    {A:Mat I} (ha:A.PosDef) {t:ℝ} (ht:0<t) : Continuous (fun B:S=>moment t A (B:Mat I)) := by
  obtain ⟨m,M,hm,hM,_,floor,cap,_⟩:=faithful_compact_bounds hS ha
  let R:=(M+1)/m
  have r:0<R:=div_pos (by linarith) hm
  have h (B:S):A≤R • (B:Mat I):=by
    apply ray_order ha.1 (hS B).1;intro v
    have hh:=mul_le_mul_of_nonneg_left (floor B v) r.le
    have er:R*m=M+1:=div_mul_cancel₀ _ hm.ne'
    linarith [(le_abs_self _).trans ((ray_upper_budget A v).trans cap)]
  exact continuous_iff_continuousAt.2 fun B=>moment_tendsto_bounded (fun _=>ha) hS ha (hS B)
    tendsto_const_nhds continuous_subtype_val.continuousAt.tendsto tendsto_const_nhds ht r
    (Complex.nonneg_iff.mp ha.posSemidef.trace_nonneg).1 h (fun _=>le_rfl)

#print axioms curve_tendsto
#print axioms moment_tendsto_bounded
#print axioms moment_on_support
end Release007.Analytic.Hockey