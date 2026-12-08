import Release007.HarmonicAugmentedSector
import Release007.HarmonicAnchorLaw
import Release007.InductionEmbedding
/-! # Exact finite grade algebra and comparison of original-height and refined charge atoms -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G X Y A E:Type} [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]

theorem sum_fiber_mask {X M:Type*} [Fintype X] [AddCommMonoid M] (s:X→Prop) [DecidablePred s] (w:X→M) :
    (∑z:{x//s x},w z.val)=∑x,if s x then w x else 0 := by
  have h:=sum_supported_subtype s (fun x=>if s x then w x else 0) (fun x hx=>if_neg hx)
  simpa only [Subtype.property,if_true] using h

def quantumPoly (H:Graded.Flags I G) (a:X→G) (p:Table I X) (i:I) : AddMonoidAlgebra ℝ G :=
  Induction.gradePoly a (p i)*Induction.gradePoly H.grade (Graded.traceTable H i)

theorem quantumPoly_eq_sum (H:Graded.Flags I G) (a:X→G) (p:Table I X) (i:I) (t:G) :
    quantumPoly H a p i t=∑z:Graded.Occ a H.grade t,p i z.val.1*(H.block i z.val.2).trace.re := by
  rw [quantumPoly,←Induction.gradePoly_mul,Induction.gradePoly_coeff]
  exact (sum_fiber_mask (fun z:X×Fin H.count=>a z.1+H.grade z.2=t) (fun z=>p i z.1*(H.block i z.2).trace.re)).symm

theorem sectorPoly_deficit (H:Graded.Flags I G) (a:X→G) (b:Y→G) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (t:G) (hc:Graded.quantumSector p q a b H t) (i:I) :
    0≤quantumPoly H a p i t-quantumPoly H b q i t := by
  obtain ⟨r,K,ht,he⟩:=hc
  rw [quantumPoly_eq_sum,quantumPoly_eq_sum]
  have d:=Graded.heterogeneous_deficit H (oldIndex H a t) (oldIndex H b t) (oldTable H a p t) (oldTable H b q t) K he i
  exact d ▸ Finset.sum_nonneg (fun x _=>mul_nonneg (hp i x.val.1).le
    (Complex.nonneg_iff.mp (traceProduct_nonneg (H.faithful i x.val.2).posSemidef (ht x))).1)

theorem sum_coordinates {G E X:Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup E] [DecidableEq E] [Fintype X]
    (s:X→G×E) (w:X→ℝ) (D:Finset E) (hD:∀x,(s x).2∈D) (g:G) :
    Induction.gradePoly (fun x=>(s x).1) w g=∑e∈D,Induction.gradePoly s w (g,e) := by
  simp only [Induction.gradePoly_coeff]
  rw [Finset.sum_comm (f:=fun e x=>if s x=(g,e) then w x else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have h:(s x)=( (s x).1,(s x).2):=rfl
  by_cases h₁:(s x).1=g
  · simp only [h₁,if_true]
    have eq : ∀e,(s x=(g,e)) ↔ (s x).2=e:=fun _=>⟨fun he=>congrArg Prod.snd he,fun he=>Prod.ext h₁ he⟩
    simp only [eq,Finset.sum_ite_eq,Finset.mem_coe,hD,if_true]
  · simp only [if_neg h₁]
    symm;apply Finset.sum_eq_zero
    intro e _
    exact if_neg (fun he=>h₁ (congrArg Prod.fst he))

variable [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

theorem PrefixChoice.label_trace (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ)
    (z:S.LabelledLevel src p v) (i:I) :
    (S.prefixGraded.block i (S.localFlag src z.val)).trace=
    (levelCell (S.localMemory src) p z.val.1 v).amount ((S.localMemory src z.val.1).block i) := by
  obtain ⟨e,he⟩:=S.labelCoordinate src p v z
  rw [he i]
  exact e.sum_comp (fun k=>onCell (S.localMemory src) (fun x=>levelCell (S.localMemory src) p x v) i z.val.1 k k)

theorem PrefixChoice.prefix_anchor_atom (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p)
    (t:G) (h:ℝ) :
    quantumPoly S.prefixGraded (prefixPhysical a p row ap u) p (row none) (t,h)=
      anchorAtom (S.sectorMemory a t) (sectorP H p a t) (Real.exp h) := by
  rw [quantumPoly_eq_sum]
  let src:=outerFlag a H t
  let pp:=sectorP H p a t
  let v:=Real.exp h
  let F:=fun z:Graded.Occ a H.grade t=>pp (row none) z*((levelCell (S.localMemory src) pp z v).amount ((S.localMemory src z).block (row none))).re
  let V:=fun w:S.FlatHeight a p t h=>p (row none) w.val.1*(S.prefixGraded.block (row none) w.val.2).trace.re
  change ∑w,V w=∑z,F z
  rw [←(S.heightEquiv a p hp t h).symm.sum_comp V]
  change (∑z:S.NestedHeight a p t h,pp (row none) z.val.1*(S.prefixGraded.block (row none) (S.localFlag src z.val)).trace.re)=_
  simp_rw [S.label_trace src pp v]
  apply S.sum_labels src pp v F
  intro z hz
  have hzero: (levelCell (S.localMemory src) pp z v).frame=0:=matrix_zero_empty_dom _ hz
  simp only [F,PrefixCell.amount,hzero,Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re,mul_zero]

end Release007.Harmonic
