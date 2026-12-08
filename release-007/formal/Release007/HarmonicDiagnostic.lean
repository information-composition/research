import Release007.HarmonicAtomAlgebra
/-! # (27)–(29): exact diagnostic projection and vanishing iff the height law vanishes -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X Y:Type} [Fintype J] [DecidableEq J] [DecidableEq (J→ℝ)] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

def PrefixChoice.chargeSupport (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) : Finset (J→ℝ) :=
  Finset.univ.image (fun z:X×Fin S.augFlags.count=>(augmentedPhysical a p row ap u z.1+S.augFlags.grade z.2).2)

def PrefixChoice.fineAtom (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (t:G) (h:ℝ) (η:J→ℝ) :=
  quantumPoly S.augFlags (augmentedPhysical a p row ap u) p (row none) ((t,h),η)

def PrefixChoice.jointDiagnostic (S:PrefixChoice H row ap d u) (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y)
    (t:G) (h:ℝ) (η:J→ℝ) := S.fineAtom a p t h η-S.fineAtom b q t h η

theorem PrefixChoice.height_sum_fine (S:PrefixChoice H row ap d u) (p:Table I X) (hp:Positive p) (a:X→G)
    (t:G) (h:ℝ) (D:Finset (J→ℝ)) (hd:S.chargeSupport a p⊆D) :
    anchorAtom (S.sectorMemory a t) (sectorP H p a t) (Real.exp h)=∑η∈D,S.fineAtom a p t h η := by
  let c:=fun z:X×Fin S.augFlags.count=>augmentedPhysical a p row ap u z.1+S.augFlags.grade z.2
  let w:=fun z:X×Fin S.augFlags.count=>p (row none) z.1*(S.augFlags.block (row none) z.2).trace.re
  have hg:∀z,(c z).2∈D:=fun z=>hd (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)
  have e: ∀η,S.fineAtom a p t h η=Induction.gradePoly c w ((t,h),η):=by
    intro η
    unfold PrefixChoice.fineAtom quantumPoly
    rw [←Induction.gradePoly_mul];rfl
  simp_rw [e,←S.prefix_anchor_atom a p hp t h]
  rw [←sum_coordinates c w D hg (t,h)]
  rw [quantumPoly,←Induction.gradePoly_mul,Induction.gradePoly_coeff,Induction.gradePoly_coeff]
  simp only [Fintype.sum_prod_type,Graded.traceTable]
  have eq:=S.anchor_grade_height (prefixPhysical a p row ap u) (p (row none)) (t,h)
  simpa only [ite_mul,zero_mul,c,w,augmentedPhysical,chargedPhysical,Prod.fst_add] using eq.symm

theorem PrefixChoice.diagnostic_projects (S:PrefixChoice H row ap d u) (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (t:G) (h:ℝ) (D:Finset (J→ℝ))
    (hs:S.chargeSupport a p⊆D) (ht:S.chargeSupport b q⊆D) :
    S.logDelta p q a b t h=∑η∈D,S.jointDiagnostic a b p q t h η := by
  rw [PrefixChoice.logDelta,anchorDelta,S.height_sum_fine p hp a t h D hs,S.height_sum_fine q hq b t h D ht,←Finset.sum_sub_distrib]
  rfl

theorem PrefixChoice.diagnostic_nonnegative (S:PrefixChoice H row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdim:∀c,H.dim c≤d) (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (t:G) (hc:Graded.quantumSector p q a b H t) (h:ℝ)
    (hv:Induction.heightBelow (S.logDelta p q a b t) h) (η:J→ℝ) :
    0≤S.jointDiagnostic a b p q t h η :=
  sectorPoly_deficit S.augFlags _ _ p q hp ((t,h),η) (S.augmented_sector hd hu hs hdim p q hp hq a b t hc h hv η) (row none)

theorem PrefixChoice.diagnostic_zero_iff (S:PrefixChoice H row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdim:∀c,H.dim c≤d) (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (t:G) (hc:Graded.quantumSector p q a b H t) :
    (∀h η,S.jointDiagnostic a b p q t h η=0) ↔ S.logDelta p q a b t=0 := by
  classical
  let D:=S.chargeSupport a p ∪ S.chargeSupport b q
  have hm:=S.diagnostic_projects a b p q hp hq t
  constructor
  · intro hf;funext h
    rw [hm h D Finset.subset_union_left Finset.subset_union_right]
    exact Finset.sum_eq_zero (fun η _=>hf h η)
  · intro hz h η
    let E:=insert η D
    have e:=hm h E (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      (Finset.subset_union_right.trans (Finset.subset_insert _ _))
    have high : Induction.heightBelow (S.logDelta p q a b t) h:=by rw [hz];intro _ _;rfl
    have nonneg (k):=S.diagnostic_nonnegative hd hu hs hdim a b p q hp hq t hc h high k
    have total:(∑k∈E,S.jointDiagnostic a b p q t h k)=0:=e.symm.trans (congrFun hz h)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>nonneg k)).mp total η (Finset.mem_insert_self ..)

theorem PrefixChoice.log_positive_top (S:PrefixChoice H row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdim:∀c,H.dim c≤d) (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (t:G) (hc:Graded.quantumSector p q a b H t) :
    Induction.positiveTopLaw (S.logDelta p q a b t) := by
  let A:=heightDomain (S.sectorMemory a t) (sectorP H p a t)
  let B:=heightDomain (S.sectorMemory b t) (sectorP H q b t)
  apply top_law_of_finite_support _ ((A∪B).image Real.log)
  · intro h hh
    have hno:Real.exp h∉A∪B:=fun hi=>hh (Finset.mem_image.mpr ⟨_,hi,Real.log_exp h⟩)
    have e:=anchor_off (S.sectorMemory a t) (sectorP H p a t) (fun i z=>hp i z.val.1) (Real.exp h)
      (fun hi=>hno (Finset.mem_union_left _ hi))
    have f:=anchor_off (S.sectorMemory b t) (sectorP H q b t) (fun i z=>hq i z.val.1) (Real.exp h)
      (fun hi=>hno (Finset.mem_union_right _ hi))
    exact sub_eq_zero.mpr (e.trans f.symm)
  · intro h hv
    obtain ⟨r,K⟩:=S.acquire_sector hd hu hs hdim p q hp hq a b t hc h hv
    exact realized_nonnegative (S.sectorMemory a t) (S.sectorMemory b t) (sectorP H p a t) (sectorP H q b t)
      (fun i z=>hp i z.val.1) (Real.exp h) K

end Release007.Harmonic
