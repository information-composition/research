import Release007.HarmonicActiveCoordinates
/-! # The scalar diagnostic is on the actual full vector of active log likelihoods, not a height-only surrogate -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X Y:Type} [Fintype J] [DecidableEq J] [DecidableEq (J→ℝ)] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

def PrefixChoice.activeProduct (S:PrefixChoice H row ap d u) (p:Table I X) := product (activeRows p row ap) S.diagRows
def PrefixChoice.activePoly (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) :=
  Induction.likelihoodPoly (S.activeProduct p) (fun z=>a z.1+(S.augFlags.grade z.2).1.1) (activeAnchor J)

lemma activeRows_pos (p:Table I X) (hp:Positive p) (row:Option J→I) (ap:I) : Positive (activeRows p row ap) := by
  rintro (_|j) x <;> exact hp _ _

lemma PrefixChoice.product_vector (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p)
    (z:X×Fin S.augFlags.count) :
    Induction.logLik (S.activeProduct p) (activeAnchor J) z=
      activeVector u ((augmentedPhysical a p row ap u z.1+S.augFlags.grade z.2).1.2,
        (augmentedPhysical a p row ap u z.1+S.augFlags.grade z.2).2) := by
  have h:=Induction.logLik_tensor (activeRows p row ap) S.diagRows (activeRows_pos p hp row ap)
    S.diagRows_pos (activeAnchor J) z.1 z.2
  change Induction.logLik (S.activeProduct p) (activeAnchor J) z=_
  rw [show Induction.logLik (S.activeProduct p) (activeAnchor J) z=
    Induction.logLik (activeRows p row ap) (activeAnchor J) z.1+Induction.logLik S.diagRows (activeAnchor J) z.2 from h]
  rw [physical_active_vector a p hp row ap u,S.diag_vector,←activeVector_add]
  rfl

theorem PrefixChoice.activePoly_coeff (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p)
    (t:G) (h:ℝ) (η:J→ℝ) :
    (S.activePoly a p t) (activeVector u (h,η))=S.fineAtom a p t h η := by
  classical
  rw [PrefixChoice.activePoly,Induction.likelihoodPoly,Induction.gradeAtoms_coeff,
    PrefixChoice.fineAtom,quantumPoly,←Induction.gradePoly_mul,Induction.gradePoly_coeff]
  apply Finset.sum_congr rfl
  intro z _
  rw [S.product_vector a p hp z]
  let v:=augmentedPhysical a p row ap u z.1+S.augFlags.grade z.2
  have he : (a z.1+(S.augFlags.grade z.2).1.1=t ∧ activeVector u (v.1.2,v.2)=activeVector u (h,η)) ↔ v=((t,h),η) := by
    constructor
    · rintro ⟨he,hr⟩
      have e:=activeVector_injective u hr
      exact Prod.ext (Prod.ext he (congrArg (fun w:ℝ×(J→ℝ)=>w.1) e)) (congrArg (fun w:ℝ×(J→ℝ)=>w.2) e)
    · intro e
      exact ⟨congrArg (fun w:(G×ℝ)×(J→ℝ)=>w.1.1) e,congrArg (fun w:(G×ℝ)×(J→ℝ)=>activeVector u (w.1.2,w.2)) e⟩
  rw [if_congr he]
  · simp only [PrefixChoice.activeProduct,product,activeRows,activeAnchor,S.diag_anchor,Graded.traceTable]
  · rfl

theorem PrefixChoice.activePoly_off (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p)
    (t:G) (x:ActiveIndex J→ℝ) (hx:x (activeAnchor J)≠0) : (S.activePoly a p t) x=0 := by
  classical
  rw [PrefixChoice.activePoly,Induction.likelihoodPoly,Induction.gradeAtoms_coeff]
  apply Finset.sum_eq_zero
  intro y _
  apply if_neg
  rintro ⟨_,e⟩
  rw [S.product_vector a p hp y] at e
  exact hx (congrFun e.symm (activeAnchor J))

theorem PrefixChoice.full_active_diagnostic_iff (S:PrefixChoice H row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdi:∀c,H.dim c≤d)
    (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (t:G) (hc:Graded.quantumSector p q a b H t) :
    (S.activePoly a p t)=(S.activePoly b q t) ↔ S.logDelta p q a b t=0 := by
  rw [←S.diagnostic_zero_iff hd hu hs hdi a b p q hp hq t hc]
  constructor
  · intro he h η
    exact sub_eq_zero.mpr ((S.activePoly_coeff a p hp t h η).symm.trans
      ((congrArg (fun v:AddMonoidAlgebra ℝ (ActiveIndex J→ℝ)=>v (activeVector u (h,η))) he).trans (S.activePoly_coeff b q hq t h η)))
  · intro hf
    apply Finsupp.ext
    intro v
    by_cases z:v (activeAnchor J)=0
    · obtain ⟨⟨h,η⟩,rfl⟩:=activeVector_surjects_anchor_zero u v z
      rw [S.activePoly_coeff a p hp,S.activePoly_coeff b q hq]
      exact sub_eq_zero.mp (hf h η)
    · rw [S.activePoly_off a p hp t v z,S.activePoly_off b q hq t v z]

end Release007.Harmonic
