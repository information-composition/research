import Release007.HarmonicRawPeel
import Release007.InductionStrictGate
/-! # Real disjoint bulk/rare flag tables, with the physical partial maps copied slice by slice -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.Peel
variable {I X Y A B:Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
def pullExact {p:Table I X} {q:Table I Y} (D:Peel p q) (e:A≃X) (f:B≃Y) (P:Table I A) (Q:Table I B)
    (ep:∀i x,P i x=p i (e x)) (eq:∀i y,Q i y=q i (f y)):Peel P Q where
  frac x:=D.frac (e x)
  frac_nonneg x:=D.frac_nonneg _
  frac_le_one x:=D.frac_le_one _
  filled y:=D.filled (f y)
  K x y:=D.K (e x) (f y)
  nonneg x y:=D.nonneg _ _
  budget x:=(f.sum_comp _).le.trans (D.budget _)
  exact_col i y:=by simp_rw [ep i,eq i];exact (e.sum_comp _).trans (D.exact_col i (f y))

def leaveAll (p:Table I X) (q:Table I Y):Peel p q where
  frac _:=0
  frac_nonneg _:=le_rfl
  frac_le_one _:=zero_le_one
  filled _:=false
  K _ _:=0
  nonneg _ _:=le_rfl
  budget _:=by simp
  exact_col _ _:=by simp
end Release007.Graded.Peel

namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C X Y G S:Type} [Fintype C] [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S] [Nonempty S]
  [AddCommGroup G] [DecidableEq G]
def mix (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w):RawFlagTable I C where
  label c:=(s:S)×(R s).label c
  finiteLabel := fun c => inferInstanceAs (Fintype ((s:S)×(R s).label c))
  inhabitedLabel := fun c => let s:S:=Classical.choice ‹Nonempty S›; ⟨⟨s,Classical.choice ((R s).inhabitedLabel c)⟩⟩
  row c i z:=w i z.1*(R z.1).row c i z.2
  pos c i z:=mul_pos (hw i z.1) ((R z.1).pos c i z.2)
theorem mix_mass (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w) (c:C) (i:I):
    ∑z,(mix R w hw).row c i z=∑s,w i s*∑v,(R s).row c i v:=by
  change (∑z:(s:S)×(R s).label c,w i z.1*(R z.1).row c i z.2)=_
  rw [Fintype.sum_sigma];simp only [Finset.mul_sum]

def mixOcc (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w) (a:X→G) (d:C→G) (t:G):
    Occ a (flagGrades d (mix R w hw).label) t ≃ ((s:S)×Occ a (flagGrades d (R s).label) t) where
  toFun z:=⟨z.val.2.2.1,⟨(z.val.1,⟨z.val.2.1,z.val.2.2.2⟩),z.property⟩⟩
  invFun z:=⟨(z.2.val.1,⟨z.2.val.2.1,⟨z.1,z.2.val.2.2⟩⟩),z.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

abbrev sector (R:RawFlagTable I C) (p:Table I X) (a:X→G) (d:C→G) (t:G):=
  sectorTable p a (flagGrades d R.label) (flagRows R.row) t

lemma mix_sector_row (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w) (d:C→G)
    (p:Table I X) (a:X→G) (t:G) (i:I) (z:Occ a (flagGrades d (mix R w hw).label) t):
    (mix R w hw).sector p a d t i z=sliceTable (fun s=>(R s).sector p a d t) w i (mixOcc R w hw a d t z):=by
  change p i z.val.1*(w i z.val.2.2.1*(R z.val.2.2.1).row z.val.2.1 i z.val.2.2.2)=
    w i z.val.2.2.1*(p i z.val.1*(R z.val.2.2.1).row z.val.2.1 i z.val.2.2.2)
  ring

variable (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w) (d:C→G) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (t:G)
variable (D:(s:S)→Peel ((R s).sector p a d t) ((R s).sector q b d t))
def mixPeel : Peel ((mix R w hw).sector p a d t) ((mix R w hw).sector q b d t) :=
  (unionPeel _ _ w D).pullExact (mixOcc R w hw a d t) (mixOcc R w hw b d t) _ _
    (mix_sector_row R w hw d p a t) (mix_sector_row R w hw d q b t)
abbrev AllP:=mixPeel R w hw d p q a b t D

def unusedEquiv: (AllP R w hw d p q a b t D).Unused≃((s:S)×(D s).Unused) where
  toFun x:=let z:=mixOcc R w hw a d t x.val;⟨z.1,⟨z.2,x.property⟩⟩
  invFun z:=⟨(mixOcc R w hw a d t).symm ⟨z.1,z.2.val⟩,z.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
def unfilledEquiv: (AllP R w hw d p q a b t D).Unfilled≃((s:S)×(D s).Unfilled) where
  toFun x:=let z:=mixOcc R w hw b d t x.val;⟨z.1,⟨z.2,x.property⟩⟩
  invFun z:=⟨(mixOcc R w hw b d t).symm ⟨z.1,z.2.val⟩,z.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem residual_input_row (i:I) (z:(AllP R w hw d p q a b t D).Unused):
    (AllP R w hw d p q a b t D).leftoverSource i z=
      sliceTable (fun s=>(D s).leftoverSource) w i (unusedEquiv R w hw d p q a b t D z):=by
  rw [Peel.leftoverSource,mix_sector_row]
  let u:=mixOcc R w hw a d t z.val
  change (1-(D u.1).frac u.2)*(w i u.1*(R u.1).sector p a d t i u.2)=w i u.1*((1-(D u.1).frac u.2)*(R u.1).sector p a d t i u.2)
  ring
theorem residual_output_row (i:I) (z:(AllP R w hw d p q a b t D).Unfilled):
    (AllP R w hw d p q a b t D).leftoverTarget i z=
      sliceTable (fun s=>(D s).leftoverTarget) w i (unfilledEquiv R w hw d p q a b t D z):=
  mix_sector_row R w hw d q b t i z.val

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.residual_input_row


