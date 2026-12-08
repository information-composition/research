import Release007.InductionStrictGate
/-! A nonneutral finite family meets ALL the actual §4.2 hypotheses:
quantum signatures, per-direction common per-flag local tables and genuine
strict partial maps. Empty-target grades are handled by an actual zero kernel. -/
noncomputable section
namespace Release007.Graded
open Induction Set Metric
open scoped BigOperators Pointwise
set_option maxHeartbeats 1000000
variable {I X Y G:Type} [Fintype I] [LinearOrder I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {U:Set G} {C:Finset G}
open PacketBank

theorem common_strict (hGate:StrictGluing I) (hp:Positive P) (hq:Positive Q)
    (A:BallAtlas (EuclideanSpace ℝ I) (exterior I)) (M:Fin A.n→Packet P Q a b U C)
    (hM:∀j,∀x∈closedBall (A.center j).1 (2*A.radius j),coords x∈(M j).O)
    (H:Flags I G) (hC:flagSupport H.grade=C) (sig:Signatures P Q a b H U)
    (B:(k:RowPairs I)→SecondaryPack P Q a b (Hstar M H) (Valid M) k):
    ∃W:RawFlagTable I (Fin (Hstar M H).count),(∀c i,∑l,W.row c i l=traceTable (Hstar M H) i c) ∧
     ∀t∈erosion (Valid M) (flagSupport (SecondaryPack.degree B)),SecondaryPack.Need B t→
      classicalSector (product P (SecondaryPack.rows B)) (product Q (SecondaryPack.rows B)) (extGrade a (SecondaryPack.degree B))
        (extGrade b (SecondaryPack.degree B)) (flagGrades (Hstar M H).grade W.label) (flagRows W.row) t := by
  classical
  let d:=SecondaryPack.degree B
  let R:=SecondaryPack.rows B
  let Rpos:Positive R:=SecondaryPack.rows_pos B
  let P':=product P R;let Q':=product Q R
  let a':=extGrade a d;let b':=extGrade b d
  let He:=Hstar M H
  have sh:flagSupport He.grade=Common M:=Hstar_support M H hC
  let U':=erosion (Valid M) (flagSupport d)
  let V:Finset G:=(flagSupport b'+flagSupport He.grade).filter (fun t=>t∈U' ∧ SecondaryPack.Need B t)
  have hh(t:G)(ht:t∈V):t∈flagSupport b'+flagSupport He.grade ∧ t∈U' ∧ SecondaryPack.Need B t:=Finset.mem_filter.mp ht
  have hs:=valid_sig M hp hq H sig
  have hP':Positive P':=product_pos P R hp Rpos
  have hQ':Positive Q':=product_pos Q R hq Rpos
  have hlocal:∀β∈exterior I,∃L:RawFlagTable I (Fin He.count),∀t∈V,
      ∃E:SectorPeel P' Q' a' b' (flagGrades He.grade L.label) (flagRows L.row) t,E.Strict (coords β) := by
    intro β hβ
    obtain ⟨j,hj⟩:=A.cover _ hβ
    have ho:coords β∈(M j).O:=hM j β (mem_closedBall.mpr (by linarith [A.positive j]))
    obtain ⟨old⟩:=window M hp hq j
    obtain ⟨loc⟩:=old.physical d R hp hq (rows_pos M j) Rpos
    obtain ⟨i,j',hne,ha⟩:=(M j).pair
    obtain ⟨L,cl⟩:=cloned_raw He.grade (g M j) (rows M j) (rows_pos M j) ((support M j).trans sh.symm) (X:=X×SecondaryPack.Label B) (Y:=Y×SecondaryPack.Label B)
    refine ⟨L,?_⟩
    intro t ht
    have hh':=hh t ht
    have hpart:=SecondaryPack.need_all B hp hq hh'.2.2 i j' hne
    rw [sh] at hpart
    exact cl P' Q' a' b' hP' hQ' t β hβ _ (loc.strong t hh'.2.1 (Finset.add_subset_add ha (Finset.Subset.refl _) hpart) _ ho)
  obtain ⟨W,wh,wmap⟩:=hGate P' Q' a' b' He V hP' hQ'
    (fun t ht=>occ_nonempty b' He.grade t (hh t ht).1)
    (fun t ht=>SecondaryPack.strict_data B hp hq hs t (hh t ht).2.1 (hh t ht).2.2) hlocal
  refine ⟨W,wh,?_⟩
  intro t ht hneed
  by_cases hv:t∈flagSupport b'+flagSupport He.grade
  · exact wmap t (Finset.mem_filter.mpr ⟨hv,ht,hneed⟩)
  · apply empty_target;rw [W.support He.grade];exact hv

end Release007.Graded
#print axioms Release007.Graded.common_strict