import Release007.InductionFactorTuple

/-! Exact partial maps with common positive spectators on either side
of the physical/helper grouping, at every selected total grade.  The same
actual map remains valid throughout the neighborhood of a center. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 800000
variable {I X Y F G S:Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype F]
    [Fintype S] [DecidableEq S] [AddCommGroup G] [DecidableEq G]

theorem score_scale (c:ℝ) (β:I→ℝ) (p:Table I X) (x:X):
    score (fun i=>c*β i) p x=c*score β p x := by
  simp only [score,Finset.mul_sum,mul_assoc]

theorem Peel.strict_scale {p:Table I X} {q:Table I Y} (D:Peel p q) (c:ℝ) (hc:0<c) (β:I→ℝ) (h:D.Strict β):
    D.Strict (fun i=>c*β i) := by
  refine ⟨h.1,?_⟩
  intro y hy
  obtain ⟨x,hx,hh⟩:=h.2 y hy
  exact ⟨x,hx,by rw [score_scale,score_scale];exact mul_lt_mul_of_pos_left hh hc⟩

section
variable {A B:Type*} [Fintype A] [Fintype B]
theorem peelPull {p:Table I X} {q:Table I Y} (D:Peel p q) (e:A≃X) (f:B≃Y)
    (p':Table I A) (q':Table I B) (hp:∀i z,p' i z=p i (e z)) (hq:∀i z,q' i z=q i (f z)):
    ∃E:Peel p' q',(D.Full→E.Full) ∧ ∀β,D.Strict β→E.Strict β := by
  have ep:p'=fun i=>p i ∘ e:=funext fun i=>funext (hp i)
  have eq:q'=fun i=>q i ∘ f:=funext fun i=>funext (hq i)
  subst p';subst q'
  exact ⟨D.reindex e f,D.full_reindex e f, D.strict_reindex e f⟩
end

def helperOcc (a:X→G) (g:F→G) (d:S→G) (t:G): Occ a (extGrade g d) t≃(Σs,Occ a g (t-d s)) where
  toFun z:=⟨z.1.2.2,⟨(z.1.1,z.1.2.1),eq_sub_iff_add_eq.mpr (by simpa only [extGrade,add_assoc] using z.2)⟩⟩
  invFun z:=⟨(z.2.1.1,(z.2.1.2,z.1)),by simpa only [extGrade,←add_assoc] using eq_sub_iff_add_eq.mp z.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

def sectorPos (p:Table I X) (a:X→G) (g:F→G) (R:Table I F) (hp:Positive p) (hr:Positive R) (t:G) :
    Positive (sectorTable p a g R t) := fun i z=>mul_pos (hp i _) (hr i _)

section
variable {A B:S→Type*} [∀s,Fintype (A s)] [∀s,Fintype (B s)]
theorem lift_slices (p:(s:S)→Table I (A s)) (q:(s:S)→Table I (B s)) (w:Table I S)
    (hp:∀s,Positive (p s)) (hq:∀s,Positive (q s)) (hw:Positive w) (D:(s:S)→Peel (p s) (q s))
    (U:Table I X) (V:Table I Y) (e:X≃Sigma A) (f:Y≃Sigma B)
    (he:∀i z,U i z=sliceTable p w i (e z)) (hf:∀i z,V i z=sliceTable q w i (f z)):
    ∃E:Peel U V,((∀s,(D s).Full)→E.Full) ∧ ∀β,(∀s,(D s).Full ∨ (D s).Strict β)→(∃s,(D s).Strict β)→E.Strict β := by
  obtain ⟨E,eh,es⟩:=peelPull (unionPeel p q w D) e f U V he hf
  exact ⟨E,fun h=>eh (unionPeel_full p q w D h),fun β ha hs=>es β (unionPeel_strict p q w hw hp hq D β ha hs)⟩
end

theorem sector_helper_slices (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F)
    (d:S→G) (W:Table I S) (hp:Positive P) (hq:Positive Q) (hr:Positive R) (hw:Positive W) (t:G)
    (D:(s:S)→SectorPeel P Q a b g R (t-d s)) :
    ∃E:SectorPeel P Q a b (extGrade g d) (product R W) t,
      ((∀s,(D s).Full)→E.Full) ∧ ∀β,(∀s,(D s).Full ∨ (D s).Strict β)→(∃s,(D s).Strict β)→E.Strict β := by
  apply lift_slices (fun s=>sectorTable P a g R (t-d s)) (fun s=>sectorTable Q b g R (t-d s)) W
    (fun s=>sectorPos _ _ _ _ hp hr _) (fun s=>sectorPos _ _ _ _ hq hr _) hw D _ _ (helperOcc a g d t) (helperOcc b g d t)
  · intro i z;change P i z.1.1*(R i z.1.2.1*W i z.1.2.2)=W i z.1.2.2*(P i z.1.1*R i z.1.2.1);ring
  · intro i z;change Q i z.1.1*(R i z.1.2.1*W i z.1.2.2)=W i z.1.2.2*(Q i z.1.1*R i z.1.2.1);ring

theorem sector_physical_slices (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F)
    (d:S→G) (W:Table I S) (hp:Positive P) (hq:Positive Q) (hr:Positive R) (hw:Positive W) (t:G)
    (D:(s:S)→SectorPeel P Q a b g R (t-d s)) :
    ∃E:SectorPeel (product P W) (product Q W) (extGrade a d) (extGrade b d) g R t,
      ((∀s,(D s).Full)→E.Full) ∧ ∀β,(∀s,(D s).Full ∨ (D s).Strict β)→(∃s,(D s).Strict β)→E.Strict β := by
  apply lift_slices (fun s=>sectorTable P a g R (t-d s)) (fun s=>sectorTable Q b g R (t-d s)) W
    (fun s=>sectorPos _ _ _ _ hp hr _) (fun s=>sectorPos _ _ _ _ hq hr _) hw D _ _ (spectatorOcc a g d t) (spectatorOcc b g d t)
  · intro i z;change P i z.1.1.1*W i z.1.1.2*R i z.1.2=W i z.1.1.2*(P i z.1.1.1*R i z.1.2);ring
  · intro i z;change Q i z.1.1.1*W i z.1.1.2*R i z.1.2=W i z.1.1.2*(Q i z.1.1.1*R i z.1.2);ring

end Release007.Graded
#print axioms Release007.Graded.sector_helper_slices
#print axioms Release007.Graded.sector_physical_slices