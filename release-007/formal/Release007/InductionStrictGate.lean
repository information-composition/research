import Release007.InductionAlignedBank
import Release007.InductionFlagClones

/-! The strict-gate input/conclusion in finite Cartesian selected form, a
specialization of Lemma 4.2. There is NO theorem postulating this gate. Below
we use its proposition as a transparent named hypothesis until its analytic
proof is integrated. All raw local helpers are grouped BY ORIGINAL FLAG. -/
noncomputable section
namespace Release007.Graded
open Induction Set Metric
open scoped BigOperators Pointwise
set_option maxHeartbeats 900000
variable {I X Y G:Type} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

abbrev flagGrades {C:Type} (d:C→G) (L:C→Type): Sigma L→G:=fun z=>d z.1
abbrev flagRows {C:Type} {L:C→Type} (R:(c:C)→Table I (L c)):Table I (Sigma L):=fun i z=>R z.1 i z.2

structure RawFlagTable (I:Type) (C:Type) where
  label:C→Type
  [finiteLabel:∀c,Fintype (label c)]
  [inhabitedLabel:∀c,Nonempty (label c)]
  row:(c:C)→Table I (label c)
  pos:∀c,Positive (row c)
attribute [instance] RawFlagTable.finiteLabel RawFlagTable.inhabitedLabel

namespace RawFlagTable
variable {C:Type} [Fintype C]
def support (R:RawFlagTable I C) (h:C→G):flagSupport (flagGrades h R.label)=flagSupport h := by
  classical
  ext t
  constructor
  · intro hh;obtain ⟨z,_,he⟩:=Finset.mem_image.mp hh;exact Finset.mem_image.mpr ⟨z.1,Finset.mem_univ _,he⟩
  · intro hh;obtain ⟨c,_,he⟩:=Finset.mem_image.mp hh;exact Finset.mem_image.mpr ⟨⟨c,Classical.choice (R.inhabitedLabel c)⟩,Finset.mem_univ _,he⟩

theorem field_pos (R:RawFlagTable I C):Positive (flagRows R.row):=fun i z=>R.pos z.1 i _
theorem grade_mass (R:RawFlagTable I C) (d:C→G) (q:Table I C) (h:∀c i,∑v,R.row c i v=q i c) (i:I):
    gradePoly (flagGrades d R.label) (flagRows R.row i)=gradePoly d (q i) := by
  classical
  apply Finsupp.ext;intro t
  rw [gradePoly_coeff,gradePoly_coeff,Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro c _
  by_cases he:d c=t
  · simpa only [flagGrades,flagRows,he,if_true] using h c i
  · simp [flagGrades,he]
theorem total_mass (R:RawFlagTable I C) (q:Table I C) (h:∀c i,∑v,R.row c i v=q i c) (hN:Normalized q):
    Normalized (flagRows R.row) := by
  intro i;rw [Fintype.sum_sigma];simpa only [flagRows,h] using hN i
end RawFlagTable

/-- Precise finite strict subproblem: every input item is an independent true
mass/entropy/CP/local-map condition. There is no selected-set induction or
baked-in final common converter in the premises. -/
def StrictGluing (I:Type) [Fintype I] : Prop:=
  ∀{X Y G:Type} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
  (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G),
  Positive p→Positive q→(∀t∈V,Nonempty (Occ b H.grade t))→
  (∀t∈V,quantumSector p q a b H t ∧ (AllDeficit p q a b H t ∨
     (TightSector p q a b H t ∧ ∀i j:I,i≠j→StrictPair p q a b H i j t)))→
  (∀β∈exterior I, ∃L:RawFlagTable I (Fin H.count),
    ∀t∈V,∃k:SectorPeel p q a b (flagGrades H.grade L.label) (flagRows L.row) t,k.Strict (coords β))→
  ∃W:RawFlagTable I (Fin H.count),(∀c i,∑v,W.row c i v=traceTable H i c) ∧
    ∀t∈V,classicalSector p q a b (flagGrades H.grade W.label) (flagRows W.row) t

theorem empty_target (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) {F:Type} [Fintype F] (g:F→G)
    (R:Table I F) (t:G) (hh:t∉flagSupport b+flagSupport g):classicalSector p q a b g R t := by
  have ny(w:Occ b g t):False:=hh (Finset.mem_add.mpr
    ⟨_,Finset.mem_image.mpr ⟨w.1.1,Finset.mem_univ _,rfl⟩,_,Finset.mem_image.mpr ⟨w.1.2,Finset.mem_univ _,rfl⟩,w.2⟩)
  exact ⟨fun _ _=>0,⟨fun _ _=>le_rfl,fun _=>by simp⟩,fun _ w=>(ny w).elim⟩
theorem occ_nonempty (b:Y→G) {F:Type} [Fintype F] (g:F→G) (t:G) (hh:t∈flagSupport b+flagSupport g):Nonempty (Occ b g t) := by
  obtain ⟨v,hv,w,hw,he⟩:=Finset.mem_add.mp hh
  obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hv;obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hw
  exact ⟨⟨(y,f),he⟩⟩

theorem cloned_raw {F C:Type} [Fintype F] [Fintype C] (h:C→G) (g:F→G) (R:Table I F) (hr:Positive R)
    (hs:flagSupport g=flagSupport h):
    ∃L:RawFlagTable I C,∀(p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G),Positive p→Positive q→∀t,
      (∀β∈exterior I,∀D:SectorPeel p q a b g R t,D.Strict (coords β)→
        ∃E:SectorPeel p q a b (flagGrades h L.label) (flagRows L.row) t,E.Strict (coords β)) := by
  classical
  let L : RawFlagTable I C:= {
    label := localLabels h g
    finiteLabel := fun c => inferInstance
    inhabitedLabel := nonempty_local h g hs
    row := fun c i l => clonedRows h g R i ⟨c,l⟩
    pos := fun c i l => clonedRows_pos h g R hr i ⟨c,l⟩ }
  refine ⟨L,?_⟩
  intro p q a b hp hq t β hβ D hd
  obtain ⟨E,_,es⟩:=per_flag_peel p q a b g R hp hq hr h hs t D
  exact ⟨E,es _ hβ.2.1 hd⟩

end Release007.Graded
#print axioms Release007.Graded.cloned_raw