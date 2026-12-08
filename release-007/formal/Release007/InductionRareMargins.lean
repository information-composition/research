import Release007.InductionRareAtlas
import Release007.HarmonicRawTail
/-! Quantitative, simultaneous strictness on the actual closed comparison
cones. A source maximizer is among the residual columns, not an arbitrary
matrix witness or a supremum at a missing label. -/
noncomputable section
namespace Release007.Graded
open Set Metric Induction
open scoped BigOperators InnerProductSpace Pointwise
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable
namespace RareBounds

theorem finite_lower {J:Type*} [Fintype J] (f:J→ℝ) (hp:∀j,0<f j):∃e:ℝ,0<e ∧ ∀j,e≤f j:=by
  classical
  let V:=insert 1 (Finset.univ.image f)
  let h:V.Nonempty:=Finset.insert_nonempty ..
  have p:0<V.min' h:=by
    rcases Finset.mem_insert.mp (V.min'_mem h) with e|e
    · rw [e];exact zero_lt_one
    · obtain ⟨j,_,h⟩:=Finset.mem_image.mp e;rw [←h];exact hp j
  exact ⟨V.min' h,p,fun j=>V.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩

theorem compact_bounds {E J:Type*} [TopologicalSpace E] [Fintype J] {K:Set E} (hk:IsCompact K)
    (f:J→E→ℝ) (c:∀j,ContinuousOn (f j) K):∃C:ℝ,0≤C ∧ ∀j x,x∈K→|f j x|≤C:=by
  classical
  choose u hu using fun j=>hk.bddAbove_image (c j).abs
  let C:=∑j,|u j|
  refine ⟨C,Finset.sum_nonneg (fun _ _=>abs_nonneg _),fun j x hx=>?_⟩
  have e:|f j x|≤u j:=hu j (Set.mem_image_of_mem _ hx)
  exact e.trans ((le_abs_self _).trans (Finset.single_le_sum (f:=fun k=>|u k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)))

theorem compact_margin {E J:Type*} [TopologicalSpace E] [Fintype J] (K:J→Set E) (hk:∀j,IsCompact (K j))
    (f:J→E→ℝ) (hc:∀j,ContinuousOn (f j) (K j)) (hp:∀j x,x∈K j→0<f j x):
    ∃d:ℝ,0<d ∧ ∀j x,x∈K j→d≤f j x:=by
  choose u hu hb using (fun j=>(hk j).exists_forall_le' (hc j) (hp j))
  obtain ⟨d,hd,small⟩:=finite_lower u hu
  exact ⟨d,hd,fun j x hx=>(small j).trans (hb j x hx)⟩
end RareBounds
namespace RareAtlas
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
abbrev E:=EuclideanSpace ℝ I
abbrev Sindex := Σj:R.J,Σz:Z (V:=V),R.Src j z
abbrev Tindex := Σj:R.J,Σz:Z (V:=V),R.Tgt j z

theorem score_contE {T:Type*} (p:Table I T) (u:T):Continuous (fun x:E (I:=I)=>score (coords x) p u):=
  (show Continuous (fun β:I→ℝ=>score β p u) from by unfold score;fun_prop).comp coords_continuous

theorem raw_bounds:
    ∃C:ℝ,0≤C ∧ ∀x∈exterior I,
       (∀j z (u:R.Src j z),-C≤score (coords x) (R.srcRows j z) u) ∧
       ∀j z (u:R.Tgt j z),score (coords x) (R.tgtRows j z) u≤C:=by
  let S:=fun (q:R.Sindex) (x:E (I:=I))=>score (coords x) (R.srcRows q.1 q.2.1) q.2.2
  let T:=fun (q:R.Tindex) (x:E (I:=I))=>score (coords x) (R.tgtRows q.1 q.2.1) q.2.2
  have cS(u:R.Sindex):Continuous (S u):=score_contE _ _
  have cT(u:R.Tindex):Continuous (T u):=score_contE _ _
  obtain ⟨C,hC,bS⟩:=RareBounds.compact_bounds isCompact_exterior S (fun u=>(cS u).continuousOn)
  obtain ⟨D,hD,bT⟩:=RareBounds.compact_bounds isCompact_exterior T (fun u=>(cT u).continuousOn)
  refine ⟨max C D,le_trans hC (le_max_left _ _),fun x hx=>⟨?_,?_⟩⟩
  · intro j z u;exact (neg_le_neg (le_max_left _ _)).trans ((abs_le.mp (bS ⟨j,z,u⟩ x hx)).1)
  · intro j z u;exact (abs_le.mp (bT ⟨j,z,u⟩ x hx)).2.trans (le_max_right _ _)

theorem inside_margin (hp:Positive P):
    ∃e:ℝ,0<e ∧ ∀j x,x∈exterior I→x∈closedBall (R.atlas.center j).1 (2*R.atlas.radius j)→
      ∀z,∀y:R.Tgt j z,∃u:R.Src j z,e+score (coords x) (R.tgtRows j z) y≤score (coords x) (R.srcRows j z) u:=by
  letI (j:R.J) (z:Z (V:=V)):Nonempty (R.Src j z):=R.src_inhab j z
  let M(j:R.J) (z:Z (V:=V)) (x:E (I:=I)):=StrictRaw.hill (R.srcRows j z) (coords x)
  let K(q:R.Tindex):Set (E (I:=I)):=exterior I ∩ closedBall (R.atlas.center q.1).1 (2*R.atlas.radius q.1)
  let F(q:R.Tindex) (x:E (I:=I)):=M q.1 q.2.1 x-score (coords x) (R.tgtRows q.1 q.2.1) q.2.2
  have cM(j z):Continuous (M j z):=(StrictRaw.hill_continuous _).comp coords_continuous
  have cF(q):Continuous (F q):=(cM ..).sub (score_contE _ _)
  have cK(q):IsCompact (K q):=isCompact_exterior.inter_right isClosed_closedBall
  have p(q:R.Tindex) (x:E (I:=I)) (hx:x∈K q):0<F q x:=by
    obtain ⟨u,hu⟩:=R.inside hp q.1 x hx.1 hx.2 q.2.1 q.2.2
    exact sub_pos.mpr (hu.trans_le (StrictRaw.hill_bound _ _ u))
  obtain ⟨e,he,h⟩:=RareBounds.compact_margin K cK F (fun q=>(cF q).continuousOn) p
  refine ⟨e,he,?_⟩
  intro j x hx hb z y
  obtain ⟨u,hu⟩:=StrictRaw.hill_attained (R.srcRows j z) (coords x)
  have q:=h ⟨j,z,y⟩ x ⟨hx,hb⟩
  change e≤StrictRaw.hill (R.srcRows j z) (coords x)-_ at q
  exact ⟨u,by rw [←hu];linarith only [q]⟩

end RareAtlas
end Release007.Graded
#print axioms Release007.Graded.RareAtlas.inside_margin