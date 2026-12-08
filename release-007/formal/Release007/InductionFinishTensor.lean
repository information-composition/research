import Release007.InductionFinalNeutral

/-! Convert finite probability products, including colliding grades, to the
literal selected-grade support and per-row probability convolution of Theorem 3.
The final shifts can be the preparation shifts times the entire tuple of
secondary factors; no independence of their grade locations is assumed. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 750000
variable {I G X Y:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

theorem gradePoly_equiv {S T:Type*} [Fintype S] [Fintype T] (e:S≃T) (d:T→G) (r:T→ℝ):
    gradePoly (d ∘ e) (r ∘ e)=gradePoly d r := e.sum_comp (fun t=>AddMonoidAlgebra.single (d t) (r t))

theorem support_equiv {S T:Type*} [Fintype S] [Fintype T] (e:S≃T) (d:T→G):
    flagSupport (d ∘ e)=flagSupport d := by
  ext t;constructor
  · intro h;obtain ⟨s,_,hs⟩:=Finset.mem_image.mp h;exact Finset.mem_image.mpr ⟨e s,Finset.mem_univ _,hs⟩
  · intro h;obtain ⟨s,_,hs⟩:=Finset.mem_image.mp h;exact Finset.mem_image.mpr ⟨e.symm s,Finset.mem_univ _,by simpa only [Function.comp_apply,e.apply_symm_apply] using hs⟩

theorem product_pos {S T:Type*} (R:Table I S) (V:Table I T) (hr:Positive R) (hv:Positive V):Positive (product R V) :=
  fun i z=>mul_pos (hr i z.1) (hv i z.2)
theorem product_norm {S T:Type*} [Fintype S] [Fintype T] (R:Table I S) (V:Table I T)
    (hr:Normalized R) (hv:Normalized V):Normalized (product R V) := by
  intro i
  simp only [product,Fintype.sum_prod_type,←Finset.mul_sum,hv i,mul_one,hr i]

/-- An explicit construction from *any* finite normalized shift array and
any finite labels with the right true grade polynomial and actual converters. -/
theorem pack_selected {S L:Type*} [Fintype S] [Fintype L] [Nonempty S] [Nonempty L] (P:Table I X) (Q:Table I Y)
    (a:X→G) (b:Y→G) (H:Flags I G) (U:Set G) (d:S→G) (u:Table I S) (hu:Positive u) (hun:Normalized u)
    (g:L→G) (R:Table I L) (hr:Positive R) (hrn:Normalized R) (hs:flagSupport g=flagSupport H.grade+flagSupport d)
    (hm:∀i,gradePoly g (R i)=gradePoly H.grade (traceTable H i)*gradePoly d (u i))
    (hc:∀t∈erosion U (flagSupport d),classicalSector P Q a b g R t) : SelectedReplacement P Q a b H U := by
  classical
  let B:=flagSupport d
  let v:Table I {s:G//s∈B}:=fun i=>imageWeight d (u i)
  let e:Fin (Fintype.card L)≃L := (Fintype.equivFin _).symm
  have hB:B.Nonempty:=⟨_,Finset.mem_image.mpr ⟨Classical.choice (inferInstance:Nonempty S),Finset.mem_univ _,rfl⟩⟩
  refine ⟨B,hB,v,fun i=>imageWeight_pos d _ (hu i),fun i=>(imageWeight_sum d _).trans (hun i),Fintype.card L,Fintype.card_pos,
    g ∘ e,fun i=>R i ∘ e,fun i x=>hr i (e x),fun i=>(e.sum_comp _).trans (hrn i),?_,?_,?_⟩
  · rw [support_equiv,hs]
  · intro i
    apply (mass_convolution_iff H B v _ _ i).mpr
    change gradePoly (g ∘ e) (R i ∘ e)=gradePoly H.grade (traceTable H i)*gradePoly Subtype.val (imageWeight d (u i))
    rw [gradePoly_equiv,imageWeight_poly,hm]
  · intro t ht
    have cc:=hc t ht
    apply classical_exchange P Q _ a b _ P Q R a b g (Equiv.prodCongr (Equiv.refl X) e) (Equiv.prodCongr (Equiv.refl Y) e)
      (fun _=>rfl) (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) t cc

theorem finish_tensor {S J L:Type*} [Fintype S] [Fintype J] [Fintype L] [Nonempty S] [Nonempty J] [Nonempty L]
    (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H H':Flags I G) (U:Set G)
    (d:S→G) (u:Table I S) (hu:Positive u) (hun:Normalized u)
    (hs:flagSupport H'.grade=flagSupport H.grade+flagSupport d) (hh:∀i,gradePoly H'.grade (traceTable H' i)=gradePoly H.grade (traceTable H i)*gradePoly d (u i))
    (g:J→G) (R:Table I J) (hr:Positive R) (hrn:Normalized R) (l:L→G) (W:Table I L) (hw:Positive W) (hwn:Normalized W)
    (hW:flagSupport l=flagSupport H'.grade) (hM:∀i,gradePoly l (W i)=gradePoly H'.grade (traceTable H' i))
    (hc:∀t∈erosion (erosion U (flagSupport d)) (flagSupport g),classicalSector P Q a b (extGrade g l) (product R W) t) :
    SelectedReplacement P Q a b H U := by
  apply pack_selected P Q a b H U (extGrade d g) (product u R) (product_pos u R hu hr) (product_norm u R hun hrn)
      (extGrade g l) (product R W) (product_pos R W hr hw) (product_norm R W hrn hwn)
  · rw [support_pair,support_pair,hW,hs]
    abel
  · intro i
    have h₁:=gradePoly_mul g l (R i) (W i)
    have h₂:=gradePoly_mul d g (u i) (R i)
    change gradePoly _ _=gradePoly H.grade (traceTable H i)*gradePoly _ _
    rw [show gradePoly (extGrade g l) (product R W i)=_ from h₁,show gradePoly (extGrade d g) (product u R i)=_ from h₂,hM,hh]
    ring
  · simpa only [support_pair,erosion_add] using hc

end Release007.Graded
#print axioms Release007.Graded.finish_tensor