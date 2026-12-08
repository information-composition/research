import Release007.InductionPeelClones
/-! Convert per-grade local tables to genuine per-quantum-flag local tables.
This is necessary whenever the quantum dummy produces several flags at the
same external grade. Actual maps go to actual maps at each selected total. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators
set_option maxHeartbeats 700000
variable {I X Y G F C:Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype F] [Fintype C]
  [AddCommGroup G] [DecidableEq G]

abbrev gradeCopies (h:C→G) (u:G):={c:C//h c=u}
abbrev localLabels (h:C→G) (g:F→G) (c:C):={l:F//g l=h c}
abbrev clonedLabels (h:C→G) (g:F→G):=Sigma (localLabels h g)
def clonedGrade (h:C→G) (g:F→G): clonedLabels h g→G:=fun z=>h z.1
def copyWeight (h:C→G) (u:G) (_:gradeCopies h u):ℝ := 1/(Fintype.card (gradeCopies h u):ℝ)
def clonedRows (h:C→G) (g:F→G) (R:Table I F):Table I (clonedLabels h g):=
  fun i z=>R i z.2.1*copyWeight h (g z.2.1) ⟨z.1,z.2.2.symm⟩

theorem nonempty_clone (h:C→G) (g:F→G) (hs:flagSupport g=flagSupport h) (l:F):Nonempty (gradeCopies h (g l)) := by
  have h₁:g l∈flagSupport h:=hs ▸ Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  obtain ⟨c,_,e⟩:=Finset.mem_image.mp h₁
  exact ⟨⟨c,e⟩⟩
theorem nonempty_local (h:C→G) (g:F→G) (hs:flagSupport g=flagSupport h) (c:C):Nonempty (localLabels h g c) :=
  nonempty_clone g h hs.symm c

theorem copyWeight_pos (h:C→G) (u:G) (c:gradeCopies h u):0<copyWeight h u c:=by
  letI:Nonempty (gradeCopies h u):=⟨c⟩
  apply one_div_pos.mpr;exact_mod_cast (Fintype.card_pos:0<Fintype.card (gradeCopies h u))
theorem copyWeight_sum (h:C→G) (u:G) [Nonempty (gradeCopies h u)] : (∑c,copyWeight h u c)=1 := by
  have hne:(Fintype.card (gradeCopies h u):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos:0<Fintype.card (gradeCopies h u)).ne'
  simp [copyWeight,Fintype.card_ne_zero,hne]
theorem clonedRows_pos (h:C→G) (g:F→G) (R:Table I F) (hr:Positive R):Positive (clonedRows h g R):=
  fun i z=>mul_pos (hr i z.2.1) (copyWeight_pos h _ _)

def labelCloneEquiv (h:C→G) (g:F→G) : clonedLabels h g≃(Σl:F,gradeCopies h (g l)) where
  toFun z:=⟨z.2.1,⟨z.1,z.2.2.symm⟩⟩
  invFun z:=⟨z.2.1,⟨z.1,z.2.2.symm⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem clonedRows_norm (h:C→G) (g:F→G) (R:Table I F) (hr:Normalized R) (hs:flagSupport g=flagSupport h):
    Normalized (clonedRows h g R) := by
  letI (l:F):Nonempty (gradeCopies h (g l)):=nonempty_clone h g hs l
  intro i
  let m : (Σl:F,gradeCopies h (g l))→ℝ:=fun z=>R i z.1*copyWeight h _ z.2
  calc _=∑z,m z:=(labelCloneEquiv h g).sum_comp m
       _=1:=by rw [Fintype.sum_sigma];simp only [m,←Finset.mul_sum,copyWeight_sum,mul_one,hr i]

def occCloneEquiv (a:X→G) (g:F→G) (h:C→G) (t:G) :
    Occ a (clonedGrade h g) t ≃ (Σz:Occ a g t,gradeCopies h (g z.1.2)) where
  toFun z:=⟨⟨(z.1.1,z.1.2.2.1),by simpa only [z.1.2.2.2] using z.2⟩,⟨z.1.2.1,z.1.2.2.2.symm⟩⟩
  invFun z:=⟨(z.1.1.1,⟨z.2.1,⟨z.1.1.2,z.2.2.symm⟩⟩),by simpa only [clonedGrade,z.2.2] using z.1.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem per_flag_peel (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F)
    (hp:Positive P) (hq:Positive Q) (hr:Positive R) (h:C→G) (hs:flagSupport g=flagSupport h)
    (t:G) (D:SectorPeel P Q a b g R t):
    ∃E:SectorPeel P Q a b (clonedGrade h g) (clonedRows h g R) t,
      (D.Full→E.Full) ∧ ∀β:I→ℝ,(∑i,β i)=0→D.Strict β→E.Strict β := by
  classical
  letI (l:F):Nonempty (gradeCopies h (g l)):=nonempty_clone h g hs l
  letI (x:Occ a g t):Nonempty (gradeCopies h (g x.1.2)):=nonempty_clone h g hs x.1.2
  let u:=fun x:Occ a g t=>copyWeight h (g x.1.2)
  let v:=fun y:Occ b g t=>copyWeight h (g y.1.2)
  have un(x:Occ a g t):(∑c,u x c)=1:=copyWeight_sum h _
  have vn(y:Occ b g t):(∑c,v y c)=1:=copyWeight_sum h _
  have vp(y:Occ b g t)(c):0≤v y c:=(copyWeight_pos h _ c).le
  let D':=D.clone u v un vn vp
  obtain ⟨E,ef,es⟩:=peelPull D' (occCloneEquiv a g h t) (occCloneEquiv b g h t)
    (sectorTable P a (clonedGrade h g) (clonedRows h g R) t)
    (sectorTable Q b (clonedGrade h g) (clonedRows h g R) t)
    (fun i z=>by change _=P i z.1.1*R i z.1.2.2.1*copyWeight h _ _;exact (mul_assoc ..).symm)
    (fun i z=>by change _=Q i z.1.1*R i z.1.2.2.1*copyWeight h _ _;exact (mul_assoc ..).symm)
  exact ⟨E,fun H=>ef (D.clone_full u v un vn vp H),fun β hβ hh=>es β (D.clone_strict u v un vn
    (fun x c=>copyWeight_pos h _ _) (fun y c=>copyWeight_pos h _ _) (sectorPos _ _ _ _ hp hr _) (sectorPos _ _ _ _ hq hr _) β hβ hh)⟩

end Release007.Graded
#print axioms Release007.Graded.per_flag_peel