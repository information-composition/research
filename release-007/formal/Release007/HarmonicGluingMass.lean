import Release007.HarmonicGluingResidual
/-! # Remove free discard from any genuine peel without losing a strict direction
This matters because a substochastic kernel by itself only supplies a row budget
inequality. After tightening, the subsequent finite residual mass deficit is
*exactly* the original physical mass deficit for the complete mixed table. -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.Peel
open StrictRaw
variable {I X Y:Type} [Fintype X] [Fintype Y] {p:Table I X} {q:Table I Y}
def Conserves (D:Peel p q):Prop:=∀x,(∑y,D.K x y)=D.frac x
def tighten (D:Peel p q):Peel p q where
  frac x:=∑y,D.K x y
  frac_nonneg x:=Finset.sum_nonneg (fun y _=>D.nonneg x y)
  frac_le_one x:=(D.budget x).trans (D.frac_le_one x)
  filled:=D.filled
  K:=D.K
  nonneg:=D.nonneg
  budget _:=le_rfl
  exact_col:=D.exact_col
theorem tighten_conserves (D:Peel p q):D.tighten.Conserves:=fun _=>rfl
theorem tighten_strict [Fintype I] (D:Peel p q) (β:I→ℝ) (h:D.Strict β): D.tighten.Strict β:=by
  obtain ⟨⟨x,hx⟩,h⟩:=h
  exact ⟨⟨x,(D.budget _).trans_lt hx⟩,fun y hy=>by obtain ⟨z,hz,eq⟩:=h y hy;exact ⟨z,(D.budget _).trans_lt hz,eq⟩⟩
theorem leaveAll_conserves (p:Table I X) (q:Table I Y):(leaveAll p q).Conserves:=by intro x;simp [leaveAll]

theorem source_mass (D:Peel p q) (i:I):mass D.leftoverSource i=mass p i-∑x,p i x*D.frac x:=by
  classical
  have h(x:X)(hn:¬D.frac x<1):(1-D.frac x)*p i x=0:=by rw [le_antisymm (D.frac_le_one x) (le_of_not_gt hn)];ring
  rw [show mass D.leftoverSource i=∑x:X,(1-D.frac x)*p i x from Harmonic.sum_supported_subtype _ _ h]
  simp only [mass,sub_mul,one_mul,Finset.sum_sub_distrib];congr 1;exact Finset.sum_congr rfl (fun x _=>mul_comm ..)
theorem target_mass (D:Peel p q) (i:I):mass D.leftoverTarget i=mass q i-∑y,if D.filled y then q i y else 0:=by
  classical
  have ht:(∑y:D.Unfilled,q i y.val)=∑y:Y,if D.filled y=false then q i y else 0:=by
    convert Harmonic.sum_supported_subtype (fun y=>D.filled y=false) (fun y=>if D.filled y=false then q i y else 0) (fun _ h=>if_neg h) using 1
    apply Finset.sum_congr rfl;intro y _;simp only [y.property,if_pos]
  rw [show mass D.leftoverTarget i=_ from ht]
  unfold mass
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro y _
  cases e:D.filled y <;> simp [e]
theorem spent_mass (D:Peel p q) (h:D.Conserves) (i:I):
    (∑x,p i x*D.frac x)=∑y,if D.filled y then q i y else 0:=by
  change ∀x,(∑y,D.K x y)=D.frac x at h
  simp_rw [←h,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _=>D.exact_col i y)
theorem residual_mass_gap (D:Peel p q) (h:D.Conserves) (i:I):
    mass D.leftoverSource i-mass D.leftoverTarget i=mass p i-mass q i:=by
  rw [D.source_mass,D.target_mass,D.spent_mass h i];ring
end Release007.Graded.Peel

namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C X Y G S:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
  [Nonempty S] [AddCommGroup G] [DecidableEq G]
variable (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w) (d:C→G) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (t:G)
variable (D:(s:S)→Peel ((R s).sector p a d t) ((R s).sector q b d t))
theorem mixed_residual_exact_gap (h:∀s,(D s).Conserves) (i:I):
    mass (AllP R w hw d p q a b t D).leftoverSource i-mass (AllP R w hw d p q a b t D).leftoverTarget i=
      mass ((mix R w hw).sector p a d t) i-mass ((mix R w hw).sector q b d t) i:=by
  rw [residual_masses R w hw d p q a b t D]
  simp_rw [Peel.residual_mass_gap _ (h _)]
  rw [mass_equiv _ _ _ (mix_sector_row R w hw d p a t),mass_equiv _ _ _ (mix_sector_row R w hw d q b t),mass_slices,mass_slices]
  simp only [mul_sub,Finset.sum_sub_distrib]
theorem sector_mass_from_flag (H:Flags I G) (B:RawFlagTable I (Fin H.count)) (p:Table I X) (a:X→G) (t:G)
    (h:∀c i,∑v,B.row c i v=traceTable H i c) (i:I):mass (B.sector p a H.grade t) i=occMass p a H i t:=by
  classical
  change (∑z:Occ a (flagGrades H.grade B.label) t,p i z.val.1*flagRows B.row i z.val.2) =
    ∑z:Occ a H.grade t,p i z.val.1*traceTable H i z.val.2
  rw [occ_mass,occ_mass]
  apply Finset.sum_congr rfl;intro x _
  rw [←gradePoly_fiberMass,←gradePoly_fiberMass,B.grade_mass H.grade (traceTable H) h i]

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.Peel.residual_mass_gap
#print axioms Release007.Graded.RawFlagTable.sector_mass_from_flag

