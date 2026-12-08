import Release007.HarmonicGluingGerm
import Release007.InductionRareMargins
/-! # One strictly positive radius for every true vertex, sector and ray
On a tight sector the signed moment gap has a positive two-sided derivative.
On a deficit sector the raw budget is already positive even at the vertex.
Both margins are uniform under the same small perturbations of the real reserve. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic GluingStability
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

theorem deficit_collar_at (L:ℝ) (z:RareAtlas.Z (V:=V)) (hp:Positive p) (hq:Positive q)
    (ha:AllDeficit p q a b H z.1) (i:I):
    ∃κ:ℝ,0<κ ∧ ∃r:ℝ,0<r ∧ ∀ε,|ε|<r→∀D:ExteriorData I,D.apex=i→
    ∀t∈Ioo (-r) r,κ<R.centerFormal L z (ε,ray D t):=by
  let κ:ℝ:=(occMass p a H i z.1-occMass q b H i z.1)/2
  have hk:0<κ:=by dsimp [κ];linarith [ha i]
  have hr:Positive (R.reserve L 0):=by rw [R.reserve_at_zero];exact traceTable_pos H
  have hc:ContinuousAt (R.centerFormal L z) (0,Analytic.vertex i):=(R.centerFormal_smoothAt L z 0 _ hr).continuousAt
  have v:R.centerFormal L z (0,Analytic.vertex i)=κ+κ:=by
    rw [R.center_zero,vertex_eq_single,center_vertex p hp,center_vertex q hq];dsimp [κ];ring
  let F (u:(ℝ×ℝ)×(I→ℝ)):=R.centerFormal L z (u.1.1,Analytic.vertex i+u.1.2 • u.2)-κ
  have hcon(w:I→ℝ):ContinuousAt F ((0,0),w):=by
    have ce:Continuous (fun u:(ℝ×ℝ)×(I→ℝ)=>(u.1.1,Analytic.vertex i+u.1.2 • u.2)):=by fun_prop
    have pe:Tendsto (fun u:(ℝ×ℝ)×(I→ℝ)=>(u.1.1,Analytic.vertex i+u.1.2 • u.2)) (𝓝 ((0,0),w)) (𝓝 (0,Analytic.vertex i)):=by simpa only [zero_smul,add_zero] using ce.tendsto ((0,0),w)
    change Tendsto _ _ (𝓝 (R.centerFormal L z (0,Analytic.vertex i+(0:ℝ) • w)-κ))
    rw [zero_smul,add_zero]
    exact (hc.tendsto.comp pe).sub (tendsto_const_nhds (x:=κ))
  have loc:=compact_positive (dirsAt i) (dirsAt_compact i) ((0:ℝ),0) F (fun w _=>hcon w) (fun w _=>by simpa [F,v] using hk)
  obtain ⟨r,hR,hh⟩:=Metric.mem_nhds_iff.mp loc
  refine ⟨κ,hk,r,hR,?_⟩
  intro ε hε D he t ht
  subst i
  have inside:(ε,t)∈Metric.ball ((0:ℝ),0) r:=by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact ⟨hε,abs_lt.mpr ht⟩
  exact sub_pos.mp (hh inside (dir D) (mem_dirs D))

def CollarCase (L r κ:ℝ) (z:RareAtlas.Z (V:=V)) (i:I):Prop:=
  (AllDeficit p q a b H z.1 ∧ ∀ε,|ε|<r→∀D:ExteriorData I,D.apex=i→
    ∀t∈Ioo (-r) r,κ<R.centerFormal L z (ε,ray D t)) ∨
  (TightSector p q a b H z.1 ∧ ∀ε,|ε|<r→∀D:ExteriorData I,D.apex=i→
    StrictMonoOn (fun t=>R.centerFormal L z (ε,ray D t)) (Ioo (-r) r) ∧
    ∀t∈Ioo (-r) r,κ<deriv (fun s=>R.centerFormal L z (ε,ray D s)) t)

theorem collars (L:ℝ) (hp:Positive p) (hq:Positive q)
    (sig:∀z:RareAtlas.Z (V:=V),AllDeficit p q a b H z.1 ∨
      (TightSector p q a b H z.1 ∧ ∀i j:I,i≠j→StrictPair p q a b H i j z.1)):
    ∃r:ℝ,0<r ∧ ∃κ:ℝ,0<κ ∧ ∀z i,R.CollarCase L r κ z i:=by
  classical
  have all(s:RareAtlas.Z (V:=V)×I):∃r:ℝ,0<r ∧ ∃κ:ℝ,0<κ ∧ R.CollarCase L r κ s.1 s.2:=by
    rcases sig s.1 with hd|⟨hm,hp'⟩
    · obtain ⟨κ,hκ,r,hr,h⟩:=R.deficit_collar_at L s.1 hp hq hd s.2
      exact ⟨r,hr,κ,hκ,Or.inl ⟨hd,h⟩⟩
    · obtain ⟨κ,hκ,r,hr,h⟩:=R.collar_at L s.1 hp hq hp' s.2
      exact ⟨r,hr,κ,hκ,Or.inr ⟨hm,h⟩⟩
  choose rr rrpos kk kkpos HH using all
  obtain ⟨r,rp,hR⟩:=RareBounds.finite_lower rr rrpos
  obtain ⟨κ,kp,hK⟩:=RareBounds.finite_lower kk kkpos
  refine ⟨r,rp,κ,kp,?_⟩
  intro z i
  let s:RareAtlas.Z (V:=V)×I:=(z,i)
  have inc:Ioo (-r) r⊆Ioo (-(rr s)) (rr s):=Ioo_subset_Ioo (neg_le_neg (hR s)) (hR s)
  rcases HH s with ⟨hd,ha⟩|⟨hm,ha⟩
  · exact Or.inl ⟨hd,fun ε he D hD t ht=>(hK s).trans_lt (ha ε (he.trans_le (hR s)) D hD t (inc ht))⟩
  · refine Or.inr ⟨hm,fun ε he D hD=>?_⟩
    obtain ⟨mono,der⟩:=ha ε (he.trans_le (hR s)) D hD
    exact ⟨mono.mono inc,fun t ht=>(hK s).trans_lt (der t (inc ht))⟩

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.collars
