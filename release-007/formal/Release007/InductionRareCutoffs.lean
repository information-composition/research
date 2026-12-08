import Release007.InductionRareRealizedTail
/-! A single simultaneous selection straight from the local partial converters.
The archive is finite, and every cutoff uses only previously selected data. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}

/-- No proxy 'eventually' hypotheses: a plan proves both true analytic
tails and a genuine tropical gap with one archive of actual channels. -/
structure TailPlan (R:RareAtlas P Q a b H V) (F:Profile I (Flag (H:=H))) (J:ℝ) where
  K:ℝ
  L:ℝ
  M:ℝ
  g:ℝ
  c:ℝ
  η:ℝ
  T₀:ℝ
  ε₀:ℝ
  bound:BulkBound P Q a b H.grade (traceTable H) F K
  shift_pos:0<L
  margin:K+6+2*J<M
  gap_pos:0<g
  leading_pos:0<c
  reserve_pos:0<η
  epsilon_pos:0<ε₀
  cutoff_one:1≤T₀
  top:∀(D:ExteriorData I) (z:Z (V:=V)),∃u:R.allSrc z,M<score (dir D) (R.shiftedSource L z) u ∧
    ∀v:R.allTgt z,g+score (dir D) (R.shiftedTarget L z) v≤score (dir D) (R.shiftedSource L z) u
  reserve:∀ε:ℝ,0≤ε→ε≤ε₀→η*ε≤1 ∧ ∀i c,0<R.remaining L ε i c ∧ |R.tilt L ε c i|≤η*ε
  formal:∀ε:ℝ,0<ε→ε≤ε₀→∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T₀→0<R.formalGap F L ε z D t
  realized:∀ε:ℝ,0<ε→ε≤ε₀→∃B₀:ℝ,T₀≤B₀ ∧ ∀B≥B₀,∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥B→
    ∀(b₀:Flag (H:=H)→I→ℝ), (∀c i,|b₀ c i|≤1)→∀(ρ:Flag (H:=H)→ℝ), (∀c,0≤ρ c)→
    (∀c,ρ c≤Real.exp (J*(1+B)))→
    bulk Q b H.grade z.1 (R.realized L ε D t b₀ ρ) (ray D t)<ε*R.rareGap L z (ray D t)

/-- Definitive choice order: fixed flags/profile/J → finite bounds K →
arbitrarily strong absolute rare-vs-bulk margin M → common translation L
→ formal cutoff T₀ → any sufficiently small ε → actual approximation cutoff B
→ any degree or actual positive polynomial respecting its prescribed range. -/
theorem select_cutoffs (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G)
    (hp:Positive P) (hq:Positive Q)
    (loc:∀β∈exterior I,∃W:RawFlagTable I (Fin H.count),∀t∈V,∃k:SectorPeel P Q a b (flagGrades H.grade W.label) (flagRows W.row) t,k.Strict (coords β))
    (F:Profile I (Fin H.count)) {C J:ℝ} (cn:0≤C) (jn:0≤J)
    (ratio:RatioBound F (traceTable H) C)
    (orig:∀z:Z (V:=V),∀D t,t≥1→bulk Q b H.grade z.1 (F D t) (ray D t)≤bulk P a H.grade z.1 (F D t) (ray D t)):
    ∃R:RareAtlas P Q a b H V,(∀j z,(R.k j z).Conserves) ∧ Nonempty (TailPlan R F J):=by
  obtain ⟨K,bounds⟩:=bounds_of_ratio P Q a b H.grade (traceTable H) F cn ratio
  obtain ⟨R,con,ready⟩:=rare_preparation P Q a b H V hp hq loc
  let M:=K+8+2*J
  have ma:K+2<M:=by dsimp [M];linarith only [jn]
  have mb:K+6+2*J<M:=by dsimp [M];linarith
  obtain ⟨L,hL,g,hg,c,hc,T,hT,top,sur⟩:=ready M
  obtain ⟨η,hη,ε₀,hε₀,res⟩:=R.budget_uniform L
  obtain ⟨T₀,one,f⟩:=R.formal_tail F (L:=L) bounds orig sur ma hc hη.le
  refine ⟨R,con,⟨⟨K,L,M,g,c,η,T₀,ε₀,bounds,hL,mb,hg,hc,hη,hε₀,one,top,res,?_,?_⟩⟩⟩
  · intro ε ep es;obtain ⟨e,tilt⟩:=res ε ep.le es
    exact f ε ep e (fun i c=>(tilt i c).2)
  · intro ε ep es;obtain ⟨e,tilt⟩:=res ε ep.le es
    obtain ⟨B,hB,bound⟩:=R.realized_tail bounds sur hc mb jn ep (fun i c=>((tilt i c).2).trans e)
    exact ⟨max T₀ B,le_max_left _ _,fun _ hz=>bound _ ((le_max_right _ _).trans hz)⟩

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.select_cutoffs