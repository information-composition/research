import Release007.InductionStrictGate
/-! §4.3 rare slices from the genuine per-direction, per-physical-flag
hypothesis. Each slice keeps the SAME actual partial converter on its
closed double ball for every selected sector. Residuals are the real
fractional input columns and the unfilled whole output columns. -/
noncomputable section
namespace Release007.Graded
open Set Metric Induction
open scoped BigOperators InnerProductSpace Pointwise
set_option maxHeartbeats 800000
attribute [local instance] Classical.propDecidable
variable {I X Y G:Type} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

structure RareAtlas (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G) where
  atlas:BallAtlas (EuclideanSpace ℝ I) (exterior I)
  table:(j:Fin atlas.n)→RawFlagTable I (Fin H.count)
  k:(j:Fin atlas.n)→(z:{z:G//z∈V})→SectorPeel P Q a b (flagGrades H.grade (table j).label) (flagRows (table j).row) z.1
  strict:∀j x,x∈closedBall (atlas.center j).1 (2*atlas.radius j)→∀z,(k j z).Strict (coords x)

theorem make_rare_atlas (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G)
    (h:∀β∈exterior I,∃L:RawFlagTable I (Fin H.count),∀t∈V,∃k:SectorPeel P Q a b (flagGrades H.grade L.label) (flagRows L.row) t,k.Strict (coords β)):
    Nonempty (RareAtlas P Q a b H V):=by
  classical
  choose L hL using (fun x:exterior I=>h x.1 x.2)
  choose K hK using (fun (x:exterior I) (z:{t:G//t∈V})=>hL x z.1 z.2)
  let O(x:exterior I):Set (EuclideanSpace ℝ I):={v | ∀z,(K x z).Strict (coords v)}
  have ho(x:exterior I):IsOpen (O x):=by
    change IsOpen {v | ∀z,(K x z).Strict (coords v)}
    rw [Set.setOf_forall];apply isOpen_iInter_of_finite;intro z
    exact (K x z).isOpen_strict.preimage coords_continuous
  have hm(x:exterior I):x.1∈O x:=hK x
  obtain ⟨A,hA⟩:=compact_double_cover (exterior I) isCompact_exterior O ho hm
  exact ⟨⟨A,fun j=>L (A.center j),fun j z=>K (A.center j) z,fun j x hx=>hA j hx⟩⟩

theorem make_rare_atlas_with (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G)
    (F:∀(L:RawFlagTable I (Fin H.count)) (t:G),SectorPeel P Q a b (flagGrades H.grade L.label) (flagRows L.row) t→Prop)
    (h:∀β∈exterior I,∃L:RawFlagTable I (Fin H.count),∀t∈V,∃k:SectorPeel P Q a b (flagGrades H.grade L.label) (flagRows L.row) t,
       k.Strict (coords β) ∧ F L t k):
    ∃R:RareAtlas P Q a b H V,∀j z,F (R.table j) z.1 (R.k j z):=by
  classical
  choose L hL using (fun x:exterior I=>h x.1 x.2)
  choose K hK fk using (fun (x:exterior I) (z:{t:G//t∈V})=>hL x z.1 z.2)
  let O(x:exterior I):Set (EuclideanSpace ℝ I):={v | ∀z,(K x z).Strict (coords v)}
  have ho(x:exterior I):IsOpen (O x):=by
    change IsOpen {v | ∀z,(K x z).Strict (coords v)}
    rw [Set.setOf_forall];apply isOpen_iInter_of_finite;intro z
    exact (K x z).isOpen_strict.preimage coords_continuous
  obtain ⟨A,hA⟩:=compact_double_cover (exterior I) isCompact_exterior O ho (fun x=>hK x)
  exact ⟨⟨A,fun j=>L (A.center j),fun j z=>K (A.center j) z,fun j x hx=>hA j hx⟩,fun j z=>fk (A.center j) z⟩

namespace RareAtlas
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
abbrev Z:= {t:G//t∈V}
abbrev J:=Fin R.atlas.n
abbrev g (j:R.J):=flagGrades H.grade (R.table j).label
abbrev row (j:R.J):=flagRows (R.table j).row
abbrev Src (j:R.J) (z:Z (V:=V)):={x:Occ a (R.g j) z.1//(R.k j z).frac x<1}
abbrev Tgt (j:R.J) (z:Z (V:=V)):={y:Occ b (R.g j) z.1//(R.k j z).filled y=false}

theorem src_inhab (j:R.J) (z:Z (V:=V)):Nonempty (R.Src j z):=by
  have hh:=(R.strict j (R.atlas.center j).1 (mem_closedBall_self (by have :=R.atlas.positive j;linarith)) z).1
  obtain ⟨x,hx⟩:=hh;exact ⟨⟨x,hx⟩⟩

def srcRows (j:R.J) (z:Z (V:=V)):Table I (R.Src j z):=
  fun i x=>(1-(R.k j z).frac x.1)*sectorTable P a (R.g j) (R.row j) z.1 i x.1
def tgtRows (j:R.J) (z:Z (V:=V)):Table I (R.Tgt j z):=
  fun i y=>sectorTable Q b (R.g j) (R.row j) z.1 i y.1

theorem src_pos (hp:Positive P) (j:R.J) (z:Z (V:=V)):Positive (R.srcRows j z):=
  fun i x=>mul_pos (sub_pos.mpr x.2) (mul_pos (hp _ _) ((R.table j).field_pos _ _))
theorem tgt_pos (hq:Positive Q) (j:R.J) (z:Z (V:=V)):Positive (R.tgtRows j z):=
  fun i y=>mul_pos (hq _ _) ((R.table j).field_pos _ _)

theorem source_score (hp:Positive P) (j:R.J) (z:Z (V:=V)) (x:R.Src j z) (β:I→ℝ) (hz:(∑i,β i)=0):
    score β (R.srcRows j z) x=score β (sectorTable P a (R.g j) (R.row j) z.1) x.1:=by
  have hh(i:I):0<sectorTable P a (R.g j) (R.row j) z.1 i x.1:=mul_pos (hp _ _) ((R.table j).field_pos _ _)
  simp only [score,srcRows,Real.log_mul (sub_pos.mpr x.2).ne' (hh _).ne',mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hz,zero_mul,zero_add]

theorem inside (hp:Positive P) (j:R.J) (x:EuclideanSpace ℝ I) (hx:x∈exterior I)
    (h:x∈closedBall (R.atlas.center j).1 (2*R.atlas.radius j)) (z:Z (V:=V)) (y:R.Tgt j z):
    ∃p:R.Src j z,score (coords x) (R.tgtRows j z) y<score (coords x) (R.srcRows j z) p:=by
  obtain ⟨p,hp',hs⟩:=(R.strict j x h z).2 y.1 y.2
  exact ⟨⟨p,hp'⟩,by rw [R.source_score hp _ _ _ _ hx.2.1];exact hs⟩

end RareAtlas
end Release007.Graded
#print axioms Release007.Graded.make_rare_atlas
#print axioms Release007.Graded.RareAtlas.inside