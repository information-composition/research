import Release007.InductionFinalSignatures
import Release007.InductionPartialSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod

/-! Actual finite products of heterogeneous classical factors. A chosen
factor can always be exposed while *all* labels and weights on its complement
are retained. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 700000
variable {I G J:Type*} [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]
variable {F:J→Type*} [∀j,Fintype (F j)]

def factorGrade (g:(j:J)→F j→G) (z:(j:J)→F j):G:=∑j,g j (z j)
def factorTable (R:(j:J)→Table I (F j)):Table I ((j:J)→F j):=fun i z=>∏j,R j i (z j)
def otherGrade (g:(j:J)→F j→G) (k:J) (v:(j:{j:J//j≠k})→F j.1):G:=∑j,g j.1 (v j)
def otherTable (R:(j:J)→Table I (F j)) (k:J):Table I ((j:{j:J//j≠k})→F j.1):=fun i v=>∏j,R j.1 i (v j)

theorem factorTable_pos (R:(j:J)→Table I (F j)) (h:∀j,Positive (R j)):Positive (factorTable R):=
  fun i z=>Finset.prod_pos (fun j _=>h j i (z j))
theorem factorTable_norm (R:(j:J)→Table I (F j)) (h:∀j,Normalized (R j)):Normalized (factorTable R):=by
  intro i;unfold factorTable;rw [←Fintype.prod_sum]
  have e(j:J):(∑x,R j i x)=1:=h j i
  simp only [e,Finset.prod_const_one]

theorem grade_split (g:(j:J)→F j→G) (k:J) (z:(j:J)→F j):
    factorGrade g z=g k (z k)+otherGrade g k (fun j=>z j.1) := Fintype.sum_eq_add_sum_subtype_ne _ k
theorem weight_split (R:(j:J)→Table I (F j)) (k:J) (i:I) (z:(j:J)→F j):
    factorTable R i z=R k i (z k)*otherTable R k i (fun j=>z j.1) := Fintype.prod_eq_mul_prod_subtype_ne _ k

abbrev outside (k:J):= (j:{j:J//j≠k})→F j.1

theorem support_split (g:(j:J)→F j→G) (k:J):flagSupport (factorGrade g)=flagSupport (g k)+flagSupport (otherGrade g k) := by
  classical
  ext t
  constructor
  · intro ht;obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp ht
    exact Finset.mem_add.mpr ⟨_,Finset.mem_image.mpr ⟨z k,Finset.mem_univ _,rfl⟩,
      _,Finset.mem_image.mpr ⟨(fun j:{h:J//h≠k}=>z j.1),Finset.mem_univ _,rfl⟩,(grade_split g k z).symm⟩
  · intro ht
    obtain ⟨_,hu,_,hv,rfl⟩:=Finset.mem_add.mp ht
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hu;obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hv
    let e:=Equiv.piSplitAt k F
    let z:=e.symm (u,v)
    have hz:e z=(u,v):=e.apply_symm_apply _
    have h1:z k=u:=congrArg Prod.fst hz
    have h2:(fun j:{h:J//h≠k}=>z j.1)=v:=congrArg Prod.snd hz
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,by rw [grade_split g k,h1,h2]⟩

theorem support_pair {A B:Type*} [Fintype A] [Fintype B] (a:A→G) (b:B→G):
    flagSupport (extGrade a b)=flagSupport a+flagSupport b := by
  classical
  ext t
  constructor
  · rintro h;obtain ⟨⟨x,y⟩,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_add.mpr ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,_,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,rfl⟩
  · intro h;obtain ⟨_,hx,_,hy,rfl⟩:=Finset.mem_add.mp h;obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hx;obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩

def gradeFiberEquiv {X Y:Type*} (e:X≃Y) (a:X→G) (b:Y→G) (h:∀z,b (e z)=a z) (t:G):
    {z:X//a z=t}≃{w:Y//b w=t} where
  toFun z:=⟨e z.1,(h z.1).trans z.2⟩
  invFun w:=⟨e.symm w.1,(h _).symm.trans (by simpa only [e.apply_symm_apply] using w.2)⟩
  left_inv z:=Subtype.ext (e.symm_apply_apply _)
  right_inv w:=Subtype.ext (e.apply_symm_apply _)

theorem classical_exchange {X Y L X' Y' L':Type*} [Fintype X] [Fintype Y] [Fintype L] [Fintype X'] [Fintype Y'] [Fintype L']
    (P:Table I X) (Q:Table I Y) (R:Table I L) (a:X→G) (b:Y→G) (g:L→G)
    (P':Table I X') (Q':Table I Y') (R':Table I L') (a':X'→G) (b':Y'→G) (g':L'→G)
    (e:X×L≃X'×L') (f:Y×L≃Y'×L')
    (ex:∀z,a' (e z).1+g' (e z).2=a z.1+g z.2) (ey:∀z,b' (f z).1+g' (f z).2=b z.1+g z.2)
    (px:∀i z,P' i (e z).1*R' i (e z).2=P i z.1*R i z.2) (qy:∀i z,Q' i (f z).1*R' i (f z).2=Q i z.1*R i z.2)
    (t:G) (h:classicalSector P' Q' a' b' g' R' t) : classicalSector P Q a b g R t := by
  classical
  let E:=gradeFiberEquiv e (fun z=>a z.1+g z.2) (fun z=>a' z.1+g' z.2) ex t
  let H:=gradeFiberEquiv f (fun z=>b z.1+g z.2) (fun z=>b' z.1+g' z.2) ey t
  obtain ⟨K,hK,hE⟩:=h
  refine ⟨fun z w=>K (E z) (H w),⟨fun _ _=>hK.1 _ _,fun z=>(H.sum_comp (K (E z))).le.trans (hK.2 _)⟩,?_⟩
  intro i w
  let m:=fun z:Occ a' g' t=>(P' i z.1.1*R' i z.1.2)*K z (H w)
  calc _ = ∑z,m (E z) := by
          apply Finset.sum_congr rfl;intro z _;change _=(P' i (e z.1).1*R' i (e z.1).2)*_;rw [px]
       _ = ∑z,m z:=E.sum_comp m
       _ = Q' i (f w.1).1*R' i (f w.1).2:=hE i (H w)
       _=_:=qy i _

end Release007.Graded
#print axioms Release007.Graded.classical_exchange