import Release007.HarmonicAtomAlgebra
import Release007.HarmonicPartialFibers
/-! # Physical external-sector occurrences carry exactly the complete (height,charge) subfibers -/
noncomputable section
open scoped BigOperators
namespace Release007.Harmonic
variable {I G E X Y F:Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup E] [DecidableEq E]
  [Fintype X] [Fintype Y] [Fintype F]
abbrev Aug (G E:Type):=(G×ℝ)×E
def extGrade (z:Aug G E):G:=z.1.1
def heightCharge (z:Aug G E):ℝ×E:=(z.1.2,z.2)
def regroup (g:G) (v:ℝ×E):Aug G E:=((g,v.1),v.2)

abbrev ExternalOcc (a:X→Aug G E) (g:F→Aug G E) (T:G):=
  Graded.Occ (extGrade ∘ a) (extGrade ∘ g) T

def hcTotal (a:X→Aug G E) (g:F→Aug G E) (T:G) (z:ExternalOcc a g T):ℝ×E :=
  heightCharge (a z.val.1+g z.val.2)

def hcEquiv (a:X→Aug G E) (g:F→Aug G E) (T:G) (v:ℝ×E) :
    GradeFiber (hcTotal a g T) v ≃ Graded.Occ a g (regroup T v) where
  toFun z:=⟨z.val.val,Prod.ext (Prod.ext z.val.property (congrArg (fun c:ℝ×E=>c.1) z.property))
    (congrArg (fun c:ℝ×E=>c.2) z.property)⟩
  invFun w:=⟨⟨w.val,congrArg (fun z:Aug G E=>z.1.1) w.property⟩,congrArg heightCharge w.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem classical_pull_kernel {Z W X Y:Type*} [Fintype Z] [Fintype W] [Fintype X] [Fintype Y]
    (e:Z≃X) (f:W≃Y) (p:Table I X) (q:Table I Y) (K:X→Y→ℝ) (hk:Substochastic K) (he:Converts p q K) :
    Substochastic (fun z w=>K (e z) (f w)) ∧ Converts (fun i z=>p i (e z)) (fun i w=>q i (f w)) (fun z w=>K (e z) (f w)) := by
  refine ⟨⟨fun z w=>hk.1 _ _,fun z=>(f.sum_comp (K (e z))).le.trans (hk.2 _)⟩,?_⟩
  intro i w
  exact (e.sum_comp (fun x=>p i x*K x (f w))).trans (he i (f w))

theorem local_fiber_kernel (p:Table I X) (q:Table I Y) (a:X→Aug G E) (b:Y→Aug G E) (g:F→Aug G E)
    (D:Table I F) (T:G) (v:ℝ×E) (h:Graded.classicalSector p q a b g D (regroup T v)) :
    ∃K,Substochastic K ∧ Converts
      (baseAt (Graded.sectorTable p (extGrade ∘ a) (extGrade ∘ g) D T) (hcTotal a g T) v)
      (baseAt (Graded.sectorTable q (extGrade ∘ b) (extGrade ∘ g) D T) (hcTotal b g T) v) K := by
  obtain ⟨K,hc,he⟩:=h
  let e:=hcEquiv a g T v
  let f:=hcEquiv b g T v
  exact ⟨_,classical_pull_kernel e f (fun i (z:Graded.Occ a g (regroup T v))=>p i z.val.1*D i z.val.2)
    (fun i (z:Graded.Occ b g (regroup T v))=>q i z.val.1*D i z.val.2) K hc he⟩

theorem external_height_mass (a:X→Aug G E) (g:F→Aug G E) (p:Table I X) (D:Table I F) (i:I) (T:G) (h:ℝ) :
    (∑z:ExternalOcc a g T,if (hcTotal a g T z).1=h then Graded.sectorTable p (extGrade ∘ a) (extGrade ∘ g) D T i z else 0)=
      (Induction.gradePoly (fun x=>(a x).1) (p i)*Induction.gradePoly (fun f=>(g f).1) (D i)) (T,h) := by
  rw [←Induction.gradePoly_mul,Induction.gradePoly_coeff]
  let test:=fun z:X×F=>if (a z.1+g z.2).1.2=h then p i z.1*D i z.2 else 0
  have e:=sum_fiber_mask (fun z:X×F=>extGrade (a z.1)+extGrade (g z.2)=T) test
  refine e.trans (Finset.sum_congr rfl (fun z _=>?_))
  let v:=(a z.1+g z.2).1
  change (if v.1=T then if v.2=h then _ else 0 else 0)=(if v=(T,h) then _ else 0)
  by_cases h₁:v.1=T <;> by_cases h₂:v.2=h
  · rw [if_pos h₁,if_pos h₂,if_pos (Prod.ext h₁ h₂)]
  · rw [if_pos h₁,if_neg h₂,if_neg (fun e=>h₂ (congrArg Prod.snd e))]
  · rw [if_neg h₁,if_neg (fun e=>h₁ (congrArg Prod.fst e))]
  · rw [if_neg h₁,if_neg (fun e=>h₁ (congrArg Prod.fst e))]

end Release007.Harmonic
