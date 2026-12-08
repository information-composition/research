import Release007.HarmonicExteriorCharts
/-! # A common pad and actual helpers for the entire compact exterior, activated by an actual physical pair -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I J r X Y:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y]
  [DecidableEq (r→ℤ)] [Nonempty X] [Nonempty Y]

/-- Coarsening the full likelihood vector onto its apex coordinate gives exactly the old
binary physical atom law, with its original anchor weights. -/
theorem active_apex_proj (p:Table I X) (a:X → r → ℤ) (row:Option J→I) (ap:I) (t:r→ℤ) :
    Finsupp.mapDomain (fun v:ActiveIndex J→ℝ=>v none)
      (Induction.likelihoodPoly (activeRows p row ap) a (activeAnchor J) t)=Graded.pairPhys p a ap (row none) t := by
  classical
  rw [Induction.likelihoodPoly,Induction.gradeAtoms,Graded.pairPhys,Induction.gradeAtoms,
    Induction.gradePoly_coeff,Induction.gradePoly_coeff,Finsupp.mapDomain_finset_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:a x=t
  · simp only [h,if_true]
    exact Finsupp.mapDomain_single
  · simp [h]

theorem pairDef_subset_active (p:Table I X) (q:Table I Y) (a:X → r → ℤ) (b:Y → r → ℤ) (row:Option J→I) (ap:I) :
    (Graded.pairDef p q a b ap (row none)).support⊆(activeDefect a b p q row ap).support := by
  intro t h
  contrapose! h
  have hh:=Finsupp.notMem_support_iff.mp h
  change Induction.likelihoodPoly (activeRows p row ap) a (activeAnchor J) t-
    Induction.likelihoodPoly (activeRows q row ap) b (activeAnchor J) t=0 at hh
  apply Finsupp.notMem_support_iff.mpr
  change Graded.pairPhys p a ap (row none) t-Graded.pairPhys q b ap (row none) t=0
  exact sub_eq_zero.mpr ((active_apex_proj p a row ap t).symm.trans
    ((congrArg (Finsupp.mapDomain (fun v:ActiveIndex J→ℝ=>v none)) (sub_eq_zero.mp hh)).trans (active_apex_proj q b row ap t)))

theorem LocalDirection.weaken {G:Type} [AddCommGroup G] [DecidableEq G]
    {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {C:Finset G} {U:Set G} {A A':Finset G} {β:I→ℝ}
    (h:LocalDirection p q a b C U A β) (hA:A'⊆A):LocalDirection p q a b C U A' β:=by
  obtain ⟨B,hB,n,hn,g,D,hD,hN,hs,h⟩:=h
  refine ⟨B,hB,n,hn,g,D,hD,hN,hs,?_⟩
  intro T hT
  obtain ⟨k,hk,sk⟩:=h T hT
  exact ⟨k,hk,fun ht=>sk (Finset.add_subset_add hA (Finset.Subset.refl _) ht)⟩

/-- One finite positive common pad, every boundary and interior direction, one real helper
per direction, and a specific *distinct* pair whose nonneutral support forces a strict peel.
Includes exact quantum mass and entropy signatures at the same eroded grades. -/
theorem all_exterior_directions (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X → r → ℤ) (b:Y → r → ℤ) (H:Graded.Flags I (r→ℤ)) (U:Set (r→ℤ))
    (hc:∀t∈U,Graded.quantumSector p q a b H t)
    (ih:∀m<Fintype.card I,Graded.SelectedGradeStatement m) :
    ∃(S:Finset (r→ℤ)) (hS:S.Nonempty),Graded.Signatures p q a b (Graded.uniformPad H S hS) (Induction.erosion U S) ∧
      ∀β∈exteriorDirections I,∃i j:I,i≠j ∧ LocalDirection p q a b (Graded.flagSupport H.grade+S) (Induction.erosion U S)
        (Graded.pairDef p q a b i j).support β := by
  classical
  obtain ⟨S,hS,sig,absorb⟩:=exists_common_primary_pad p q hp hq a b H U hc
  refine ⟨S,hS,sig,?_⟩
  intro β hβ
  obtain ⟨D,hd⟩:=exterior_charts hβ
  let L:=D.layout
  have hj:L.apex≠L.keep L.anchor:=D.anchor_ne.symm
  refine ⟨L.apex,L.keep L.anchor,hj,?_⟩
  rw [←hd]
  have h:=L.direction_from_valid_grades D.weights D.weights_pos D.weights_lt_one p q hp hq a b H U hc
    S hS (absorb _ (activeDefect_support_subset a b p q L.denom L.apex)) (ih _ L.fewer)
  exact h.weaken (pairDef_subset_active p q a b L.denom L.apex)

end Release007.Harmonic
#print axioms Release007.Harmonic.all_exterior_directions
