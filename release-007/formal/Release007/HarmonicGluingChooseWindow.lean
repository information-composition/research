import Release007.HarmonicGluingBands
/-! # A single positive ε before the possibly much larger sample window B
Start with physical compact signs only on [0,T]. After choosing ε, append the
known positive outer tail; its minimum over [T,B] can depend on B, as it should. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability Analytic.Chart
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

theorem true_window {n:ℕ} (e:Fin (n+1)≃I) {δ:ℝ} (wd:GoodWidth p q a b H V δ)
    (L T budget:ℝ) (bp:0<budget) (hp:Positive p) (hq:Positive q)
    (s:∀z:RareAtlas.Z (V:=V),quantumSector p q a b H z.1 ∧ (AllDeficit p q a b H z.1 ∨
      (TightSector p q a b H z.1 ∧ ∀i j:I,i≠j→StrictPair p q a b H i j z.1)))
    (tail:∀ε:ℝ,0<ε→ε≤budget→Positive (R.reserve L ε)→∀(D:ExteriorData I) (z:RareAtlas.Z (V:=V)) t,T≤t→
      0<R.formal L ε (mixedProfile e H δ) z (ray D t)):
    ∃ε:ℝ,0<ε ∧ ε≤budget ∧ Positive (R.reserve L ε) ∧ ∀B:ℝ,T≤B→
      ∃ρ κ η:ℝ,R.WindowMargins e L ε δ ρ κ η B:=by
  classical
  obtain ⟨r,rp,κ,kp,CC⟩:=R.collars L hp hq (fun z=>(s z).2)
  let ρ:=min (r/2) (δ/2)
  have ρp:0<ρ:=lt_min (half_pos rp) (half_pos wd.pos)
  have ρr:ρ<r:=(min_le_left _ _).trans_lt (half_lt_self rp)
  have ρδ:ρ≤δ/2:=min_le_right _ _
  obtain ⟨u,up,hu⟩:=Metric.mem_nhds_iff.mp ((R.band_stability e wd L ρ T ρp hp hq s).and (R.reserve_positive_near_zero L))
  let ε:=min (u/2) (min (r/2) budget)
  have ep:0<ε:=lt_min (half_pos up) (lt_min (half_pos rp) bp)
  have eu:ε<u:=(min_le_left _ _).trans_lt (half_lt_self up)
  have er:|ε|<r:=by rw [abs_of_pos ep];exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self rp)
  have eb:ε≤budget:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨old,rem⟩:=hu (show ε∈Metric.ball 0 u by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ep] using eu)
  refine ⟨ε,ep,eb,rem,?_⟩
  intro B hBT
  let M:=mixedProfile e H δ
  have outer(z:RareAtlas.Z (V:=V)):∃η:ℝ,0<η ∧ ∀α∈exteriorBand ρ B,η<R.formal L ε M z α:=by
    apply compact_margin _ (compact_exteriorBand ρ B) _ (R.formal_on L ε M z _ (fun c=>mixed_cont_on_plane e wd.pos c _ (fun _ h=>plane_exterior h)))
    rintro α ⟨D,t,ht,rfl⟩
    by_cases cut:t≤T
    · exact (old z).2 _ ⟨D,t,⟨ht.1,cut⟩,rfl⟩
    · simpa only [ray_eq_out] using tail ε ep eb rem D z t (le_of_not_ge cut)
  have inner(z:RareAtlas.Z (V:=V)):∃η:ℝ,0<η ∧ (TightSector p q a b H z.1→∀α∈centralBand ρ,η < -R.formal L ε M z α):=by
    by_cases ht:TightSector p q a b H z.1
    · obtain ⟨η,ep,he⟩:=compact_margin _ (compact_centralBand ρ) _ (R.formal_on L ε M z _ (fun c=>mixed_cont_on_plane e wd.pos c _ (fun _ h=>h.1.2))).neg
        (fun α h=>neg_pos.mpr ((old z).1 ht α h))
      exact ⟨η,ep,fun _=>he⟩
    · exact ⟨1,zero_lt_one,fun h=>False.elim (ht h)⟩
  choose co cpos ctest using inner
  choose ex epos etest using outer
  obtain ⟨η,ηp,hη⟩:=RareBounds.finite_lower (fun z=>min (co z) (ex z)) (fun z=>lt_min (cpos z) (epos z))
  refine ⟨ρ,κ,η,ρp,ρδ,kp,ηp,?_,?_,?_,?_⟩
  · intro z ht α hc hcore
    have h:=((hη z).trans (min_le_left _ _)).trans_lt (ctest z ht α ⟨hc.1,hcore⟩)
    linarith
  · intro z D t ht hB
    have h:=((hη z).trans (min_le_right _ _)).trans_lt (etest z (out D t) ⟨D,t,⟨ht,hB⟩,rfl⟩)
    simpa only [ray_eq_out] using h
  · intro z hd D t ht
    rcases CC z D.apex with ⟨_,hc⟩|⟨hm,_⟩
    · exact hc ε er D rfl t (abs_lt.mp (ht.trans_lt ρr))
    · exact False.elim ((ne_of_lt (hd D.apex)) (hm _).symm)
  · intro z hm D t ht
    rcases CC z D.apex with ⟨hd,_⟩|⟨_,hc⟩
    · exact False.elim ((ne_of_lt (hd D.apex)) (hm _).symm)
    · exact (hc ε er D rfl).2 t (abs_lt.mp (ht.trans_lt ρr))

theorem tail_from_hockey {n:ℕ} {p:Table (Fin (n+1)) X} {q:Table (Fin (n+1)) Y}
    {H:Flags (Fin (n+1)) G} (A:RareAtlas p q a b H V) {δ:ℝ} (wd:GoodWidth p q a b H V δ)
    (L T budget:ℝ) (t1:1≤T)
    (h:∀ε:ℝ,0<ε→ε≤budget→∀(D:ExteriorData (Fin (n+1))) (z:RareAtlas.Z (V:=V)) t,T≤t→
      0<A.formalGap (RareBounds.quantumProfile H) L ε z D t):
    ∀ε:ℝ,0<ε→ε≤budget→Positive (A.reserve L ε)→∀(D:ExteriorData (Fin (n+1))) (z:RareAtlas.Z (V:=V)) t,T≤t→
      0<A.formal L ε (mixedProfile (Equiv.refl _) H δ) z (ray D t):=by
  intro ε ep eb rem D z t ht
  refine A.formal_match_test rem T (h ε ep eb) D z t ht _ ?_
  intro c
  rw [mixedProfile,ray_eq_out,mixed_out _ _ wd.pos D (by linarith),gate_one wd.pos (by linarith [wd.small])]
  simp only [sub_self,zero_mul,one_mul,zero_add];rfl
end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.true_window
#print axioms Release007.Graded.RareAtlas.tail_from_hockey