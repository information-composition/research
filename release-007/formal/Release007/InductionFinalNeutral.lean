import Release007.InductionFactorTuple
import Release007.InductionNeutralPair

/-! For any one neutral pair, carve its factor out of the tuple. The same
classical map can fill the whole final sector independently of the future
factor W, whose weights need not be normalized or prescribed. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 800000
variable {I X Y G J L:Type*} [Fintype X] [Fintype Y] [Fintype L] [Fintype J] [DecidableEq J]
    [AddCommGroup G] [DecidableEq G] {F:J→Type*} [∀j,Fintype (F j)]

def slide (X A B L:Type*) : X×((A×B)×L) ≃ (X×(B×L))×A where
  toFun z:=((z.1,(z.2.1.2,z.2.2)),z.2.1.1)
  invFun z:=(z.1.1,((z.2,z.1.2.1),z.1.2.2))
  left_inv _:=rfl
  right_inv _:=rfl

def carve (k:J) (X L:Type*) : (X×(((j:J)→F j)×L))≃(X×(outside (F:=F) k×L))×F k :=
  (Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr (Equiv.piSplitAt k F) (Equiv.refl L))).trans (slide ..)

theorem focus_factor (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:(j:J)→F j→G) (R:(j:J)→Table I (F j))
    (d:L→G) (W:Table I L) (k:J) (t:G) (h:∀s:outside (F:=F) k,∀v:L,
      classicalSector P Q a b (g k) (R k) (t-(otherGrade g k s+d v))) :
    classicalSector P Q a b (extGrade (factorGrade g) d) (product (factorTable R) W) t := by
  classical
  let G0:=extGrade (otherGrade g k) d
  let V:=product (otherTable R k) W
  have old:=classical_spectator P Q a b (g k) (R k) G0 V t (fun s=>h s.1 s.2)
  apply classical_exchange P Q _ a b _ _ _ _ _ _ _ (carve k X L) (carve k Y L) _ _ _ _ t old
  · intro z
    change a z.1+(otherGrade g k (fun j=>z.2.1 j.1)+d z.2.2)+g k (z.2.1 k)=a z.1+(factorGrade g z.2.1+d z.2.2)
    rw [grade_split g k];abel
  · intro z
    change b z.1+(otherGrade g k (fun j=>z.2.1 j.1)+d z.2.2)+g k (z.2.1 k)=b z.1+(factorGrade g z.2.1+d z.2.2)
    rw [grade_split g k];abel
  · intro i z
    change P i z.1*(otherTable R k i (fun j=>z.2.1 j.1)*W i z.2.2)*R k i (z.2.1 k)=P i z.1*(factorTable R i z.2.1*W i z.2.2)
    rw [weight_split R k];ring
  · intro i z
    change Q i z.1*(otherTable R k i (fun j=>z.2.1 j.1)*W i z.2.2)*R k i (z.2.1 k)=Q i z.1*(factorTable R i z.2.1*W i z.2.2)
    rw [weight_split R k];ring

theorem final_neutral (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:(j:J)→F j→G) (R:(j:J)→Table I (F j))
    (k:J) (A B C:Finset G) (U:Set G) (hsp:flagSupport (g k)=C+B)
    (r:∀v∈erosion {v:G|v∈U ∧ v∉A+C} B,classicalSector P Q a b (g k) (R k) v)
    (d:L→G) (W:Table I L) (hW:∀w,d w∈C) (t:G) (ht:t∈erosion U (flagSupport (factorGrade g)))
    (hN:t∉A+(C+flagSupport (factorGrade g))) :
    classicalSector P Q a b (extGrade (factorGrade g) d) (product (factorTable R) W) t := by
  classical
  apply focus_factor
  intro s v
  apply r
  intro b' hb
  have incl:(otherGrade g k s+d v)+b'∈flagSupport (factorGrade g) := by
    rw [support_split g k,hsp]
    exact Finset.mem_add.mpr ⟨d v+b',Finset.mem_add.mpr ⟨_,hW v,_,hb,rfl⟩,otherGrade g k s,
      Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,by abel⟩
  rw [sub_sub]
  exact ⟨ht _ incl,slice_neutral_after_padding hN incl⟩

theorem join_helper {E:Type*} [Fintype E] (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G)
    (g:E→G) (R:Table I E) (d:L→G) (W:Table I L) (t:G)
    (h:classicalSector (product P R) (product Q R) (extGrade a g) (extGrade b g) d W t) :
    classicalSector P Q a b (extGrade g d) (product R W) t := by
  apply classical_exchange P Q _ a b _ _ _ _ _ _ _ (Equiv.prodAssoc X E L).symm (Equiv.prodAssoc Y E L).symm _ _ _ _ t h
  · intro z;change a z.1+g z.2.1+d z.2.2=a z.1+(g z.2.1+d z.2.2);abel
  · intro z;change b z.1+g z.2.1+d z.2.2=b z.1+(g z.2.1+d z.2.2);abel
  · intro i z;change P i z.1*R i z.2.1*W i z.2.2=P i z.1*(R i z.2.1*W i z.2.2);ring
  · intro i z;change Q i z.1*R i z.2.1*W i z.2.2=Q i z.1*(R i z.2.1*W i z.2.2);ring

end Release007.Graded
#print axioms Release007.Graded.final_neutral
#print axioms Release007.Graded.join_helper