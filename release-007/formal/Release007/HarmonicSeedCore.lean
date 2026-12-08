import Release007.HarmonicShiftSpectrum
import Release007.HarmonicFullDiagnostic
/-! # A canonical exterior seed, with all original external grades and detection at every Newton vertex -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I J G X Y:Type} [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

lemma PrefixPool.flag_over {J C:Type} (P:PrefixPool J C) (c:C) : ∃v:P.Flag,v.1=c := by
  classical
  have hi:Nonempty (P.cover c).idx:=by
    by_contra h
    haveI:IsEmpty (P.cover c).idx:=not_nonempty_iff.mp h
    let i:Fin (P.dim c):=⟨0,P.positive c⟩
    have hz:=congrFun (congrFun (P.cover c).resolve i) i
    simpa using hz
  obtain ⟨k⟩:=hi
  let t:P.LocalTag c:=⟨P.atomTag c k,⟨k,rfl⟩⟩
  exact ⟨⟨c,t,⟨0,P.family.positive t.val.1.out⟩⟩,rfl⟩

lemma PrefixTree.has_cell {n A M m} (t:PrefixTree d u n A M m) : ∃k:Fin t.cells.length,True := by
  cases t <;>exact ⟨⟨0,Nat.zero_lt_succ _⟩,trivial⟩

theorem PrefixChoice.coarse_support (S:PrefixChoice H row ap d u) :
    Graded.flagSupport (extGrade ∘ S.augFlags.grade)=Graded.flagSupport H.grade := by
  classical
  ext g
  constructor
  · intro hg
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hg
    let f:=rawMetricZ S.prefixGraded (row none) (fun j=>row (some j)) S.augGrade k
    exact Finset.mem_image.mpr ⟨(S.decode f.1).1,Finset.mem_univ _,rfl⟩
  · intro hg
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hg
    obtain ⟨k,_⟩:=(S.tree c).has_cell
    let z:S.Cell:=⟨c,k⟩
    let pc:=Fintype.equivFin S.Cell z
    obtain ⟨m,hm⟩:=(metricPool S.prefixGraded (row none) (fun j=>row (some j))).flag_over pc
    let f:=normalizedIdx S.prefixGraded (row none) (fun j=>row (some j)) S.augGrade m
    refine Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩
    change (S.augFlags.grade f).1.1=_
    have h :=charge_normalized_grade S.prefixGraded (row none) (fun j=>row (some j)) m
    have e:(S.augFlags.grade f).1=S.prefixGraded.grade m.1:=congrArg (fun w:(G×ℝ)×(J→ℝ)=>w.1) h
    rw [e,hm,S.pre_grade_idx z]

theorem PrefixChoice.projected_anchor_poly [DecidableEq (J→ℝ)] (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X)
    (hp:Positive p) (t:G) (h:ℝ) :
    (Induction.gradePoly (prefixPhysical a p row ap u) (p (row none))*
      Induction.gradePoly (fun f=>(S.augFlags.grade f).1) (Graded.traceTable S.augFlags (row none))) (t,h)=
    anchorAtom (S.sectorMemory a t) (sectorP H p a t) (Real.exp h) := by
  rw [←S.prefix_anchor_atom a p hp t h,quantumPoly,←Induction.gradePoly_mul,←Induction.gradePoly_mul,
    Induction.gradePoly_coeff,Induction.gradePoly_coeff]
  simpa only [Fintype.sum_prod_type,Graded.traceTable,ite_mul,zero_mul] using
    S.anchor_grade_height (prefixPhysical a p row ap u) (p (row none)) (t,h)

theorem PrefixChoice.raw_height_law [DecidableEq (J→ℝ)] (S:PrefixChoice H row ap d u) (a:X→G) (b:Y→G)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (T:G) :
    (fun h=>heightPoly (augmentedPhysical a p row ap u) (augmentedPhysical b q row ap u) (p (row none)) (q (row none))
      S.augFlags.grade (Graded.traceTable S.augFlags (row none)) (T,h))=
    S.logDelta p q a b T := by
  funext h
  unfold heightPoly
  rw [sub_mul]
  change ((_ - _):AddMonoidAlgebra ℝ (G×ℝ)) (T,h)=_
  rw [Finsupp.sub_apply]
  exact congrArg₂ (·-·) (S.projected_anchor_poly a p hp T h) (S.projected_anchor_poly b q hq T h)

section Lattice
variable {r:Type} [DecidableEq (r → ℤ)] [DecidableEq (J→ℝ)] {H':Graded.Flags I (r → ℤ)}

def activeDefect (a:X → (r → ℤ)) (b:Y → (r → ℤ)) (p:Table I X) (q:Table I Y) (row:Option J→I) (ap:I) :=
  Induction.likelihoodPoly (activeRows p row ap) a (activeAnchor J)-
    Induction.likelihoodPoly (activeRows q row ap) b (activeAnchor J)

theorem PrefixChoice.vertex_detects (S:PrefixChoice H' row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdi:∀c,H'.dim c≤d)
    (a:X → (r → ℤ)) (b:Y → (r → ℤ)) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (t : r → ℤ)
    (hc:Graded.quantumSector p q a b H' t)
    (hv:t∈Induction.latticeVertices ((activeDefect a b p q row ap).support+Graded.flagSupport H'.grade)) :
    S.logDelta p q a b t≠0 := by
  have ht:t∈Induction.latticeVertices ((activeDefect a b p q row ap).support+
      Graded.flagSupport (extGrade ∘ S.augFlags.grade)):=by rw [S.coarse_support];exact hv
  have non:=Induction.vertex_likelihood_measure (activeRows p row ap) (activeRows q row ap) a b
    S.diagRows (extGrade ∘ S.augFlags.grade) (activeAnchor J) (activeRows_pos p hp row ap)
    (activeRows_pos q hq row ap) S.diagRows_pos ht
  intro hz
  have eq:=(S.full_active_diagnostic_iff hd hu hs hdi a b p q hp hq t hc).mpr hz
  exact non (sub_eq_zero.mpr eq)

end Lattice
end Release007.Harmonic
