import Release007.HarmonicLevelIncidence
import Release007.HarmonicAcquireSector
/-! # Flatten a selected external occurrence and its canonical prefix label to exactly its logarithmic height fiber -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X:Type} [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]
  {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

def prefixPhysical (a:X→G) (p:Table I X) (row:Option J→I) (ap:I) (u:J→ℝ) (x:X) : G×ℝ :=
  (a x,Real.log (gradeFactor p row ap u x))

theorem log_height_iff (f m v:ℝ) (hf:0<f) (hm:0<m) : Real.log f+Real.log m=v ↔ m=Real.exp v/f := by
  rw [←Real.log_mul hf.ne' hm.ne',eq_div_iff hf.ne']
  constructor
  · intro h
    rw [←h,Real.exp_log (mul_pos hf hm),mul_comm]
  · intro h
    rw [mul_comm,h,Real.log_exp]

abbrev PrefixChoice.decode (S:PrefixChoice H row ap d u) (k:Fin S.prefixGraded.count) : S.Cell :=
  (Fintype.equivFin S.Cell).symm k
abbrev outerFlag (a:X→G) (H:Graded.Flags I G) (t:G) (z:Graded.Occ a H.grade t) : Fin H.count:=z.val.2

abbrev PrefixChoice.NestedHeight (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (t:G) (v:ℝ) :=
  S.LabelledLevel (outerFlag a H t) (sectorP H p a t) (Real.exp v)
abbrev PrefixChoice.FlatHeight (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (t:G) (v:ℝ) :=
  Graded.Occ (prefixPhysical a p row ap u) S.prefixGraded.grade (t,v)

theorem PrefixChoice.pre_grade_idx (S:PrefixChoice H row ap d u) (c:S.Cell) :
    S.prefixGraded.grade (Fintype.equivFin S.Cell c)=(H.grade c.1,Real.log (S.cell c).height) :=
  congrArg (fun q:S.Cell=>(H.grade q.1,Real.log (S.cell q).height)) ((Fintype.equivFin _).symm_apply_apply _)

def PrefixChoice.upperLabel (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p) (t:G) (v:ℝ)
    (z:S.NestedHeight a p t v) : S.FlatHeight a p t v :=
  ⟨(z.val.1.val.1,S.localFlag (outerFlag a H t) z.val),by
    rw [show S.prefixGraded.grade (S.localFlag (outerFlag a H t) z.val)=_ from S.pre_grade_idx _]
    refine Prod.ext z.val.1.property ?_
    exact (log_height_iff _ _ v (gradeFactor_pos p hp row ap u _) (S.cell_good _).2.1).mpr z.property⟩

def PrefixChoice.lowerLabel (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p) (t:G) (v:ℝ)
    (w:S.FlatHeight a p t v) : S.NestedHeight a p t v := by
  let c:=S.decode w.val.2
  let z:Graded.Occ a H.grade t:=⟨(w.val.1,c.1),congrArg Prod.fst w.property⟩
  refine ⟨⟨z,c.2⟩,?_⟩
  exact (log_height_iff _ _ v (gradeFactor_pos p hp row ap u _) (S.cell_good c).2.1).mp (congrArg Prod.snd w.property)

theorem PrefixChoice.upper_lower (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p) (t:G) (v:ℝ)
    (w:S.FlatHeight a p t v) : S.upperLabel a p hp t v (S.lowerLabel a p hp t v w)=w := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact (Fintype.equivFin S.Cell).apply_symm_apply w.val.2

theorem PrefixChoice.upper_injective (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p) (t:G) (v:ℝ) :
    Function.Injective (S.upperLabel a p hp t v) := by
  rintro ⟨⟨⟨⟨x,c⟩,hc⟩,k⟩,hk⟩ ⟨⟨⟨⟨y,f⟩,hf⟩,l⟩,hl⟩ he
  have hx:x=y:=congrArg (fun w:S.FlatHeight a p t v=>w.val.1) he
  have heq:(Fintype.equivFin S.Cell ⟨c,k⟩)=(Fintype.equivFin S.Cell ⟨f,l⟩):=congrArg (fun w:S.FlatHeight a p t v=>w.val.2) he
  have e: (⟨c,k⟩:S.Cell)=⟨f,l⟩:=(Fintype.equivFin S.Cell).injective heq
  have ec:c=f:=congrArg Sigma.fst e
  subst y;subst f
  have ek:k=l:=eq_of_heq (Sigma.mk.inj e).2
  subst l;rfl

def PrefixChoice.heightEquiv (S:PrefixChoice H row ap d u) (a:X→G) (p:Table I X) (hp:Positive p) (t:G) (v:ℝ) :
    S.FlatHeight a p t v ≃ S.NestedHeight a p t v where
  toFun:=S.lowerLabel a p hp t v
  invFun:=S.upperLabel a p hp t v
  left_inv:=S.upper_lower a p hp t v
  right_inv z:=(S.upper_injective a p hp t v) (S.upper_lower a p hp t v _)

end Release007.Harmonic
