import Release007.HarmonicGluingFormal
import Release007.HarmonicGluingStability
import Release007.AnalyticSectorJets
/-! # Joint smoothness and the outward positive derivative of the actual perturbed central germ
The datum at ε=0 is identified with the true sector's quantum Umegaki derivative. -/
noncomputable section
open scoped BigOperators Topology
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability Set Filter
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

theorem gap_smooth (L:ℝ) (z:RareAtlas.Z (V:=V)):ContDiff ℝ 1 (R.rareGap L z):=by
  unfold rareGap Analytic.moment;fun_prop
theorem centerFormal_smoothAt (L:ℝ) (z:RareAtlas.Z (V:=V)) (ε:ℝ) (α:I→ℝ) (hr:Positive (R.reserve L ε)):
    ContDiffAt ℝ 1 (R.centerFormal L z) (ε,α):=by
  have rr(c:Fin H.count)(i:I):ContDiffAt ℝ 1 (fun u:ℝ×(I→ℝ)=>Real.log (R.reserve L u.1 i c)) (ε,α):=by
    have rr':ContDiffAt ℝ 1 (fun u:ℝ×(I→ℝ)=>R.reserve L u.1 i c) (ε,α):=by unfold reserve rareRates;fun_prop
    exact rr'.log (hr i c).ne'
  have ce(c:Fin H.count):ContDiff ℝ 1 (centerProfile H c):=
    contDiff_iff_contDiffAt.mpr (fun x=>(Analytic.Center.moment_analytic (fun i=>H.block i c) x).contDiffAt)
  have co(c:Fin H.count):ContDiff ℝ 1 (idealRatio (traceTable H) (centerProfile H) c):=by
    apply (ce c).div _ (fun _=>Real.exp_ne_zero _)
    unfold score;fun_prop
  have gp(c:Fin H.count):ContDiff ℝ 1 (gradeMoment p a (z.1-H.grade c)):=gradeMoment_smooth .. 
  have gq(c:Fin H.count):ContDiff ℝ 1 (gradeMoment q b (z.1-H.grade c)):=gradeMoment_smooth .. 
  have rare:=R.gap_smooth L z
  unfold centerFormal formal
  apply ContDiffAt.add
  · apply ContDiffAt.sum;intro c _
    apply ContDiffAt.mul
    · exact ((gp c).sub (gq c)).contDiffAt.comp _ contDiffAt_snd
    · apply ContDiffAt.mul
      · apply ContDiffAt.exp
        unfold score
        apply ContDiffAt.sum;intro i _
        exact (by fun_prop :ContDiffAt ℝ 1 (fun u:ℝ×(I→ℝ)=>u.2 i) (ε,α)).mul (rr c i)
      · exact (co c).contDiffAt.comp _ contDiffAt_snd
  · exact contDiffAt_fst.mul (rare.contDiffAt.comp _ contDiffAt_snd)

theorem centerFormal_eventually_diff (L:ℝ) (z:RareAtlas.Z (V:=V)) (α:I→ℝ):
    ∀ᶠ u in 𝓝 ((0:ℝ),α),DifferentiableAt ℝ (R.centerFormal L z) u:=by
  have ht:Tendsto (Prod.fst:ℝ×(I→ℝ)→ℝ) (𝓝 ((0:ℝ),α)) (𝓝 0):=continuous_fst.continuousAt
  filter_upwards [ht.eventually (R.reserve_positive_near_zero L)] with u hu
  exact (R.centerFormal_smoothAt L z u.1 u.2 hu).differentiableAt (by norm_num)

theorem vertex_eq_single (i:I):Analytic.vertex i=Pi.single i (1:ℝ):=by
  funext j;by_cases hi:j=i
  · subst j;simp [Analytic.vertex]
  · simp [Analytic.vertex,Pi.single_eq_of_ne hi,hi]
theorem outward_jet (L:ℝ) (z:RareAtlas.Z (V:=V)) (hp:Positive p) (hq:Positive q) (D:ExteriorData I):
    HasDerivAt (atLine (R.centerFormal L z) (Analytic.vertex D.apex) 0 (dir D))
       (∑j,D.w j*(sectorKL p a H D.apex j z.1-sectorKL q b H D.apex j z.1)) 0:=by
  let v:=dir D
  have h:=(center_jet p hp a H z.1 D.apex v (dir_sum D)).sub (center_jet q hq b H z.1 D.apex v (dir_sum D))
  have ef:atLine (R.centerFormal L z) (Analytic.vertex D.apex) 0 v =
    (fun t=>trueCenter p a H z.1 (vertexLine D.apex v t))-(fun t=>trueCenter q b H z.1 (vertexLine D.apex v t)):=by
    funext t
    rw [atLine,R.center_zero,vertex_eq_single]
    rfl
  rw [ef]
  convert h using 1
  have cut (l:I→ℝ):(∑j,ExteriorLayout.spike D.apex 1 j*l j)=l D.apex:=by simp [ExteriorLayout.spike,ite_mul]
  simp only [v,dir,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,cut,kl_self_zero]
  simp only [mul_sub,Finset.sum_sub_distrib];ring

def dirsAt (i:I):Set (I→ℝ):=(fun w=>ExteriorLayout.spike i 1-w) '' (stdSimplex ℝ I ∩ {w|w i=0})
theorem dirsAt_compact (i:I):IsCompact (dirsAt i):=
  ((isCompact_stdSimplex I).inter_right (isClosed_eq (continuous_apply i) continuous_const)).image (continuous_const.sub continuous_id)
theorem mem_dirs (D:ExteriorData I):dir D∈dirsAt D.apex:=⟨D.w,⟨⟨D.nonneg,D.sum_one⟩,D.zero_apex⟩,rfl⟩
theorem dir_rep {i:I} {w:I→ℝ} (h:w∈dirsAt i):∃D:ExteriorData I,D.apex=i ∧ dir D=w:=by
  obtain ⟨v,⟨hv,hi⟩,rfl⟩:=h
  exact ⟨⟨i,v,hv.1,hv.2,hi⟩,rfl,rfl⟩

theorem collar_at (L:ℝ) (z:RareAtlas.Z (V:=V)) (hp:Positive p) (hq:Positive q) (hpair:∀i j:I,i≠j→StrictPair p q a b H i j z.1)
    (i:I):∃κ:ℝ,0<κ ∧ ∃r:ℝ,0<r ∧ ∀ε,|ε|<r→∀D:ExteriorData I,D.apex=i→
      StrictMonoOn (fun t=>R.centerFormal L z (ε,ray D t)) (Ioo (-r) r) ∧
       ∀t∈Ioo (-r) r,κ<deriv (fun s=>R.centerFormal L z (ε,ray D s)) t:=by
  obtain ⟨c,hc,hqj⟩:=center_gap_jet_uniform p q a b H z.1 hpair
  have hr:Positive (R.reserve L 0):=by rw [R.reserve_at_zero];exact traceTable_pos H
  have hC:=R.centerFormal_smoothAt L z 0 (Analytic.vertex i) hr
  obtain ⟨r,hR,hh⟩:=uniform_margin_collar (R.centerFormal L z) (Analytic.vertex i) (dirsAt i) (dirsAt_compact i) hC
    (R.centerFormal_eventually_diff L z _) (c/2) (by linarith) (by
      intro w hw;obtain ⟨D,rfl,rfl⟩:=dir_rep hw
      have hl:=line_derivative (R.centerFormal L z) (Analytic.vertex D.apex) 0 (dir D) 0 (by simpa using hC.differentiableAt (by norm_num))
      rw [hl.unique (R.outward_jet L z hp hq D)]
      exact lt_of_lt_of_le (by linarith : c/2<c) (hqj D))
  refine ⟨c/2,by linarith,r,hR,?_⟩
  intro ε hε D hi
  subst i
  exact hh ε hε (dir D) (mem_dirs D)

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.collar_at

