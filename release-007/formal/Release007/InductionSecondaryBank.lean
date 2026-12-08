import Release007.InductionFinishTensor

/-! Whole §7.4 separation: build an actual secondary helper for every unordered
pair from the smaller-state IH, certify the precise nonneutral subfamily, and
reduce the remaining common-helper choice to this subfamily only. -/
noncomputable section
namespace Release007.Graded
open Induction Module
open scoped BigOperators Pointwise
set_option maxHeartbeats 900000
variable {I X Y G:Type*} [Fintype I] [LinearOrder I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

abbrev RowPairs (I:Type*) [LinearOrder I]:= {ij:I×I//ij.1 < ij.2}

structure PositiveFactor (I G:Type*) where
  count:ℕ
  count_pos:0<count
  grade:Fin count→G
  row:Table I (Fin count)
  pos:Positive row
  norm:Normalized row

structure SecondaryPack (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (U:Set G) (k:RowPairs I) where
  S:Finset G
  Spos:S.Nonempty
  W:PositiveFactor I G
  support:flagSupport W.grade=flagSupport H.grade+S
  shifts:Table I {g:G//g∈S}
  shifts_pos:Positive shifts
  shifts_norm:Normalized shifts
  mass:∀i t,flagMass W.grade W.row i t=paddedMass H S shifts i t
  solve:∀t∈erosion {t:G|t∈U ∧ t∉(pairDef P Q a b k.1.1 k.1.2).support+flagSupport H.grade} S,
        classicalSector P Q a b W.grade W.row t

def secondaryPack [Nonempty X] [Nonempty Y] [IsTorsionFree ℤ (G×ℝ)]
    (ih:SelectedGradeStatement (Fintype.card I-1)) (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a:X→G) (b:Y→G) (H:Flags I G) (U:Set G) (raw:∀t∈U,quantumSector P Q a b H t) (k:RowPairs I):
    SecondaryPack P Q a b H U k := by
  classical
  let V : Set G:={t|t∈U ∧ t∉(pairDef P Q a b k.1.1 k.1.2).support+flagSupport H.grade}
  apply Classical.choice
  have sec:=neutral_secondary k.1.1 k.1.2 k.2.ne' ih P Q a b H V hp hq (fun t ht=>raw t ht.1)
    (fun t ht=>(neutral_iff P Q hp hq a b H k.1.1 k.1.2 t).2 ht.2)
  obtain ⟨S,hS,u,hu,hun,n,hn,g,R,hR,hRn,hg,hm,hs⟩:=sec
  exact ⟨⟨S,hS,⟨n,hn,g,R,hR,hRn⟩,hg,u,hu,hun,hm,hs⟩⟩

namespace SecondaryPack
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {U:Set G}
variable (B:(k:RowPairs I)→SecondaryPack P Q a b H U k)

abbrev Label:= (k:RowPairs I)→Fin (B k).W.count
def degree : Label B→G:=factorGrade (fun k=>(B k).W.grade)
def rows : Table I (Label B):=factorTable (fun k=>(B k).W.row)
theorem hasLabel:Nonempty (Label B):=⟨fun k=>⟨0,(B k).W.count_pos⟩⟩
theorem rows_pos:Positive (rows B):=factorTable_pos _ fun k=>(B k).W.pos
theorem rows_norm:Normalized (rows B):=factorTable_norm _ fun k=>(B k).W.norm

def Need (t:G):Prop:=∀k:RowPairs I,t∈(pairDef P Q a b k.1.1 k.1.2).support+(flagSupport H.grade+flagSupport (degree B))

theorem need_all (hp:Positive P) (hq:Positive Q) {t:G} (h:Need B t) (i j:I) (hij:i≠j):
    t∈(pairDef P Q a b i j).support+(flagSupport H.grade+flagSupport (degree B)) := by
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact h ⟨(i,j),hl⟩
  · have hh:=h ⟨(j,i),hl⟩
    change t∈(pairPhys P a j i-pairPhys Q b j i).support+_ at hh
    rwa [pairPhys_reverse_support P Q hp hq a b i j] at hh

theorem strict_data (hp:Positive P) (hq:Positive Q) (sig:Signatures P Q a b H U) (t:G)
    (ht:t∈erosion U (flagSupport (degree B))) (hn:Need B t):
    quantumSector (product P (rows B)) (product Q (rows B)) (extGrade a (degree B)) (extGrade b (degree B)) H t ∧
    (AllDeficit (product P (rows B)) (product Q (rows B)) (extGrade a (degree B)) (extGrade b (degree B)) H t ∨
      (TightSector (product P (rows B)) (product Q (rows B)) (extGrade a (degree B)) (extGrade b (degree B)) H t ∧
       ∀i j:I,i≠j→StrictPair (product P (rows B)) (product Q (rows B)) (extGrade a (degree B)) (extGrade b (degree B)) H i j t)) :=
  final_quantum_signature P Q hp hq a b H U sig _ _ (rows_pos B) (rows_norm B) t ht (need_all B hp hq hn)

theorem full_from_strict {L:Type*} [Fintype L] (l:L→G) (W:Table I L) (hs:flagSupport l=flagSupport H.grade)
    (hc:∀t∈erosion U (flagSupport (degree B)),Need B t→classicalSector (product P (rows B)) (product Q (rows B))
      (extGrade a (degree B)) (extGrade b (degree B)) l W t):
    ∀t∈erosion U (flagSupport (degree B)),classicalSector P Q a b (extGrade (degree B) l) (product (rows B) W) t := by
  classical
  intro t ht
  by_cases hn:Need B t
  · exact join_helper P Q a b _ _ l W t (hc t ht hn)
  · obtain ⟨k,hk⟩:=not_forall.mp hn
    exact final_neutral P Q a b (fun k=>(B k).W.grade) (fun k=>(B k).W.row) k _ (B k).S (flagSupport H.grade) U
      (B k).support (B k).solve l W (fun w=>hs ▸ Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩) t ht hk

theorem finish {D L:Type*} [Fintype D] [Nonempty D] [Fintype L] [Nonempty L] (H₀:Flags I G) (U₀:Set G)
    (d:D→G) (u:Table I D) (hu:Positive u) (hun:Normalized u) (valid:U=erosion U₀ (flagSupport d))
    (su:flagSupport H.grade=flagSupport H₀.grade+flagSupport d)
    (mh:∀i,gradePoly H.grade (traceTable H i)=gradePoly H₀.grade (traceTable H₀ i)*gradePoly d (u i))
    (l:L→G) (W:Table I L) (hw:Positive W) (hwn:Normalized W)
    (hs:flagSupport l=flagSupport H.grade) (hh:∀i,gradePoly l (W i)=gradePoly H.grade (traceTable H i))
    (hc:∀t∈erosion U (flagSupport (degree B)),Need B t→classicalSector (product P (rows B)) (product Q (rows B))
      (extGrade a (degree B)) (extGrade b (degree B)) l W t) :
    SelectedReplacement P Q a b H₀ U₀ := by
  letI:=hasLabel B
  apply finish_tensor P Q a b H₀ H U₀ d u hu hun su mh (degree B) (rows B) (rows_pos B) (rows_norm B) l W hw hwn hs hh
  rw [←valid];exact full_from_strict B l W hs hc

end SecondaryPack
end Release007.Graded
#print axioms Release007.Graded.secondaryPack
#print axioms Release007.Graded.SecondaryPack.finish