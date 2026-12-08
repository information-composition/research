import Release007.HarmonicLocalDirection
import Release007.HarmonicPaddedSeed
import Release007.InductionFirstPadding
/-! # Local §7.1 conclusion from the original quantum sectors via one common Newton padding -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I R J r X Y:Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype J] [DecidableEq J]
  [DecidableEq (J→ℝ)] [DecidableEq (r→ℤ)] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem ExteriorLayout.fewer (L:ExteriorLayout I R J) : Fintype.card R < Fintype.card I := by
  have e:=Fintype.card_congr L.order
  rw [Fintype.card_sum,Fintype.card_option] at e
  omega

theorem activeDefect_support_subset (a:X → r → ℤ) (b:Y → r → ℤ) (p:Table I X) (q:Table I Y) (row:Option J→I) (ap:I) :
    (activeDefect a b p q row ap).support⊆Graded.flagSupport a∪Graded.flagSupport b := by
  classical
  intro t ht
  by_contra hn
  have ha (x:X):a x≠t:=fun h=>hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h⟩))
  have hb (y:Y):b y≠t:=fun h=>hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,h⟩))
  apply Finsupp.mem_support_iff.mp ht
  change Induction.likelihoodPoly (activeRows p row ap) a (activeAnchor J) t-
    Induction.likelihoodPoly (activeRows q row ap) b (activeAnchor J) t=0
  simp [Induction.likelihoodPoly,Induction.gradeAtoms,Induction.gradePoly_coeff,ha,hb]

/-- Simultaneous for *every* physical row/likelihood support, hence independent of the continuous direction.
The same original uniform pad already has all row-mass and two-row entropy signatures. -/
theorem exists_common_primary_pad (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X → r → ℤ) (b:Y → r → ℤ) (H:Graded.Flags I (r→ℤ)) (U:Set (r→ℤ))
    (hc:∀t∈U,Graded.quantumSector p q a b H t) :
    ∃(S:Finset (r→ℤ)) (hS:S.Nonempty),Graded.Signatures p q a b (Graded.uniformPad H S hS) (Induction.erosion U S) ∧
      ∀A⊆Graded.flagSupport a∪Graded.flagSupport b,
        (A+Graded.flagSupport H.grade)+S⊆Induction.latticeVertices (A+Graded.flagSupport H.grade)+S := by
  classical
  let family:=(Graded.flagSupport a∪Graded.flagSupport b).powerset
  obtain ⟨S,hS,hg,ha⟩:=Graded.exists_first_padding p q hp hq a b H U hc (fun k:{k//k∈family}=>k.val)
  exact ⟨S,hS,hg,fun A hA=>ha ⟨A,Finset.mem_powerset.mpr hA⟩⟩

namespace ExteriorLayout
set_option maxHeartbeats 1700000

/-- The mathematical fixed-direction step in §7.1, not just an abstract gluing criterion.
The only recursion assumption is the original selected-grade theorem on strictly fewer rows.
No assumed exterior comparison, entropy equality, scalar diagnostic, or artificial height gap. -/
theorem direction_from_valid_grades (L:ExteriorLayout I R J) (u:J→ℝ) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (a:X → r → ℤ) (b:Y → r → ℤ)
    (H:Graded.Flags I (r→ℤ)) (U:Set (r→ℤ)) (hc:∀t∈U,Graded.quantumSector p q a b H t)
    (S:Finset (r→ℤ)) (hS:S.Nonempty)
    (absorbs:let A:=(activeDefect a b p q L.denom L.apex).support
      (A+Graded.flagSupport H.grade)+S⊆Induction.latticeVertices (A+Graded.flagSupport H.grade)+S)
    (ih:Graded.SelectedGradeStatement (Fintype.card R)) :
    LocalDirection p q a b (Graded.flagSupport H.grade+S) (Induction.erosion U S)
      (activeDefect a b p q L.denom L.apex).support (L.beta u) := by
  classical
  let d:=dimensionBudget H
  have hd:0<d:=Nat.succ_pos _
  let C:=choosePrefixes H L.denom L.apex d u hu hs
  let aa:=augmentedPhysical a p L.denom L.apex u
  let bb:=augmentedPhysical b q L.denom L.apex u
  let A:=(activeDefect a b p q L.denom L.apex).support
  let i:=L.keep L.anchor
  have seed:PrimarySeed p q aa bb i U C.augFlags:=
    C.primary_seed hd hu hs (dimension_le_budget H) p q hp hq a b U hc
  let w:=Graded.uniformDummy I S
  have hw:Positive w:=Graded.uniformDummy_pos S hS
  have hN:Normalized w:=Graded.uniformDummy_norm S hS
  let s:({z//z∈S})→Aug (r→ℤ) (J→ℝ):=fun f=>dummyUp f.val
  let K:=Graded.padFlags C.augFlags s w hw hN
  have se:Graded.flagSupport (extGrade ∘ s)=S:=Graded.carrier_support S
  have sv:(Graded.flagSupport s).image extGrade=S:=(Graded.flagSupport_comp s extGrade).symm.trans se
  have hK:Graded.flagSupport (extGrade ∘ K.grade)=Graded.flagSupport H.grade+S:=by
    rw [external_support_sum C.augFlags.grade K.grade _ (Graded.padFlags_support C.augFlags s w hw hN),
      C.coarse_support,sv]
  have seed':PrimarySeed p q aa bb i (Induction.erosion U S) K:=by
    have out:=seed.pad s w hw hN
    rwa [se] at out
  have detect (t:r→ℤ) (ht:t∈Induction.erosion U S) (occ:t∈A+(Graded.flagSupport H.grade+S)):
      rawLaw K aa bb p q i t≠0:=by
    have o:t∈(A+Graded.flagSupport H.grade)+S:=by rw [add_assoc];exact occ
    obtain ⟨v,hv,huv,z,hz,he⟩:=Induction.valid_vertex_after_padding absorbs ht o
    apply seed.padded_nonzero s w hw hN t (fun f=>ht f.val f.property)
    refine ⟨⟨z,hz⟩,?_⟩
    change rawLaw C.augFlags aa bb p q i (t-z)≠0
    rw [←(eq_sub_iff_add_eq.mpr he:v=t-z)]
    have e:rawLaw C.augFlags aa bb p q i v=C.logDelta p q a b v:=C.raw_height_law a b p q hp hq v
    rw [e]
    exact C.vertex_detects hd hu hs (dimension_le_budget H) a b p q hp hq v (hc v huv) hv
  exact L.local_after_induction u p q hp hq a b (Induction.erosion U S) A K _ hK seed' detect
    (seed'.lower hp hq L.keep ih)

end ExteriorLayout
end Release007.Harmonic
#print axioms Release007.Harmonic.ExteriorLayout.direction_from_valid_grades
#print axioms Release007.Harmonic.exists_common_primary_pad
