import Release007.HarmonicRawPeel
import Release007.InductionFactorTuple
import Release007.InductionStrictGate
/-! # Turn independent sectorwise catalysts into a single grade-zero factor on every original flag -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
variable {I X Y F T:Type} [Fintype X] [Fintype Y] [Fintype F]

def Feasible (p:Table I X) (q:Table I Y):Prop:=∃K:X→Y→ℝ,Substochastic K ∧ Converts p q K
theorem Feasible.pull {p:Table I X} {q:Table I Y} (h:Feasible p q)
    {X' Y':Type} [Fintype X'] [Fintype Y'] (p':Table I X') (q':Table I Y') (e:X'≃X) (f:Y'≃Y)
    (hp:∀i x,p' i x=p i (e x)) (hq:∀i y,q' i y=q i (f y)):Feasible p' q':=by
  obtain ⟨K,hK,hE⟩:=h
  refine ⟨fun x y=>K (e x) (f y),⟨fun x y=>hK.1 _ _,fun x=>(f.sum_comp _).le.trans (hK.2 _)⟩,?_⟩
  intro i y
  simp_rw [hp i,hq i]
  exact (e.sum_comp (fun x=>p i x*K x (f y))).trans (hE i _)

theorem Feasible.carry {p:Table I X} {q:Table I Y} (h:Feasible p q) (R:Table I F):
    Feasible (product p R) (product q R):=by
  classical
  obtain ⟨K,hk,he⟩:=h
  let L (x:X×F) (y:Y×F):ℝ:=if x.2=y.2 then K x.1 y.1 else 0
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro x y;unfold L;split <;> first | apply hk.1 | exact le_rfl
  · intro x;simpa [L,Fintype.sum_prod_type] using hk.2 x.1
  · intro i y
    rw [Fintype.sum_prod_type]
    simp only [L,product,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_right_comm (p i _)]
    calc _ = ∑x,(p i x*K x y.1)*R i y.2 := Finset.sum_congr rfl (fun x _=>by ring)
         _ = _ := by rw [←Finset.sum_mul,he i]

section Bank
variable [Fintype T] [DecidableEq T] {Z:T→Type} [∀t,Fintype (Z t)]
def splitFirst (k:T) (Z:T→Type) (X:Type): (X×((i:T)→Z i))≃((X×Z k)×Graded.outside (F:=Z) k) :=
  ((Equiv.refl X).prodCongr (Equiv.piSplitAt k Z)).trans (Equiv.prodAssoc _ _ _).symm
theorem Feasible.factor {p:Table I X} {q:Table I Y} (R:(j:T)→Table I (Z j)) (k:T)
    (h:Feasible (product p (R k)) (product q (R k))):Feasible (product p (Graded.factorTable R)) (product q (Graded.factorTable R)):=by
  apply (h.carry (Graded.otherTable R k)).pull _ _ (splitFirst k Z X) (splitFirst k Z Y)
  · intro i z
    change p i z.1*Graded.factorTable R i z.2=(p i z.1*R k i (z.2 k))*Graded.otherTable R k i (fun j=>z.2 j.val)
    rw [Graded.weight_split R k i z.2];ring
  · intro i z
    change q i z.1*Graded.factorTable R i z.2=(q i z.1*R k i (z.2 k))*Graded.otherTable R k i (fun j=>z.2 j.val)
    rw [Graded.weight_split R k i z.2];ring

theorem finite_common_factor {A B:T→Type} [∀t,Fintype (A t)] [∀t,Fintype (B t)]
    (p:(t:T)→Table I (A t)) (q:(t:T)→Table I (B t)) (h:∀t,FaithfulReplacement (p t) (q t)):
    ∃(F:Type) (_:Fintype F) (_:Nonempty F) (M:Table I F),Positive M ∧ Normalized M ∧
       ∀t,Feasible (product (p t) M) (product (q t) M):=by
  classical
  choose n hn R K hw hp hb using h
  let F:=(t:T)→Fin (n t)
  have ne:Nonempty F:=⟨fun t=>⟨0,hn t⟩⟩
  refine ⟨F,inferInstance,ne,Graded.factorTable R,Graded.factorTable_pos R hp,
    Graded.factorTable_norm R (fun t=>(hw t).normalized),?_⟩
  exact fun t=>Feasible.factor R t ⟨K t,(hw t).capacity,(hw t).exactReturn⟩
end Bank
end Release007.StrictRaw

namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C X Y G F:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype X] [Fintype Y] [Fintype F] [Nonempty F] [AddCommGroup G] [DecidableEq G]
def attach (R:RawFlagTable I C) (M:Table I F) (hf:Positive M):RawFlagTable I C where
  label c:=R.label c×F
  row c:=product (R.row c) M
  pos c i u:=mul_pos (R.pos c i u.1) (hf _ _)
theorem attach_mass (R:RawFlagTable I C) (M:Table I F) (hf:Positive M) (hn:Normalized M) (c:C) (i:I):
    ∑z,(R.attach M hf).row c i z=∑v,R.row c i v := by
  change mass (product (R.row c) M) i=mass (R.row c) i
  rw [StrictRaw.mass_product,show mass M i=1 from hn i,mul_one]
def attachOcc (R:RawFlagTable I C) (M:Table I F) (hf:Positive M) (a:X→G) (d:C→G) (t:G):
    Occ a (flagGrades d (R.attach M hf).label) t≃(Occ a (flagGrades d R.label) t)×F where
  toFun z:=(⟨(z.val.1,⟨z.val.2.1,z.val.2.2.1⟩),z.property⟩,z.val.2.2.2)
  invFun z:=⟨(z.1.val.1,⟨z.1.val.2.1,z.1.val.2.2,z.2⟩),z.1.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem actual_common_on_flags (R:RawFlagTable I C) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (d:C→G) (V:Finset G)
    (h:∀t∈V,FaithfulReplacement (sectorTable p a (flagGrades d R.label) (flagRows R.row) t)
       (sectorTable q b (flagGrades d R.label) (flagRows R.row) t)):
    ∃W:RawFlagTable I C,(∀c i,∑v,W.row c i v=∑v,R.row c i v) ∧
      ∀t∈V,classicalSector p q a b (flagGrades d W.label) (flagRows W.row) t:=by
  classical
  let P:=fun t:{t//t∈V}=>sectorTable p a (flagGrades d R.label) (flagRows R.row) t.val
  let Q:=fun t:{t//t∈V}=>sectorTable q b (flagGrades d R.label) (flagRows R.row) t.val
  obtain ⟨S,fin,ne,M,hM,hN,hs⟩:=finite_common_factor P Q (fun t=>h t.val t.property)
  let W:=R.attach M hM
  refine ⟨W,R.attach_mass M hM hN,?_⟩
  intro t ht
  let e:=R.attachOcc M hM a d t
  let f:=R.attachOcc M hM b d t
  have h₀:=hs ⟨t,ht⟩
  apply h₀.pull (sectorTable p a (flagGrades d W.label) (flagRows W.row) t)
    (sectorTable q b (flagGrades d W.label) (flagRows W.row) t) e f
  · intro i z;change p i z.val.1*(R.row z.val.2.1 i z.val.2.2.1*M i z.val.2.2.2)=(p i z.val.1*R.row z.val.2.1 i z.val.2.2.1)*M i z.val.2.2.2;ring
  · intro i z;change q i z.val.1*(R.row z.val.2.1 i z.val.2.2.1*M i z.val.2.2.2)=(q i z.val.1*R.row z.val.2.1 i z.val.2.2.1)*M i z.val.2.2.2;ring

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.actual_common_on_flags

