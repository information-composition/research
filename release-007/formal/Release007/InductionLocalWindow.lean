import Release007.InductionLocalCover

/-! The SAME concrete maps work everywhere on each center's neighborhood.
Arbitrary further positive spectators can be put in the helper or the physical
experiment.  Every point of the enlarged active-support Minkowski sum retains
a strictly nonempty residual component. -/
noncomputable section
namespace Release007.Graded
open Induction Set
open scoped BigOperators Pointwise
set_option maxHeartbeats 850000
variable {I X Y G F S:Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype F] [Fintype S] [DecidableEq S]
  [AddCommGroup G] [DecidableEq G]

structure LocalWindow (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F)
    (U:Set G) (A C:Finset G) (O:Set (I→ℝ)) where
  maps:(t:G)→(ht:t∈U)→SectorPeel P Q a b g R t
  weak:∀t (ht:t∈U),∀θ∈O,(maps t ht).Full ∨ (maps t ht).Strict θ
  strong:∀t (ht:t∈U),t∈A+C→∀θ∈O,(maps t ht).Strict θ

theorem start_window (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F)
    (U:Set G) (A C:Finset G) (β:I→ℝ) (D:(t:G)→(h:t∈U)→SectorPeel P Q a b g R t)
    (hw:∀t (ht:t∈U),(D t ht).Full ∨ (D t ht).Strict β)
    (hs:∀t (ht:t∈U),t∈A+C→(D t ht).Strict β):
    ∃O:Set (I→ℝ),IsOpen O ∧ β∈O ∧ Nonempty (LocalWindow P Q a b g R U A C O) := by
  obtain ⟨O,ho,hm,hO⟩:=simultaneous_peel_neighborhood P Q a b g R U D β
  exact ⟨O,ho,hm,⟨D,fun t ht θ hθ=>(hw t ht).imp_right (hO θ hθ t ht),fun t ht hh θ hθ=>hO θ hθ t ht (hs t ht hh)⟩⟩

private theorem lifts_alternatives {F₁:Type*} {p:Prop} {f s:F₁→Prop} (h:∀v,f v∨s v) (hs:(∃v,s v)→p):
    (∀v,f v)∨p := by
  classical
  by_cases a:∃v,s v
  · exact Or.inr (hs a)
  · exact Or.inl (fun v=>(h v).resolve_right (fun hv=>a ⟨v,hv⟩))

theorem LocalWindow.helper {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {g:F→G} {R:Table I F}
    {U:Set G} {A C:Finset G} {O:Set (I→ℝ)} (L:LocalWindow P Q a b g R U A C O)
    (d:S→G) (W:Table I S) (hp:Positive P) (hq:Positive Q) (hr:Positive R) (hw:Positive W):
    Nonempty (LocalWindow P Q a b (extGrade g d) (product R W) (erosion U (flagSupport d)) A (C+flagSupport d) O) := by
  classical
  have old(t:G)(ht:t∈erosion U (flagSupport d))(s:S):t-d s∈U:=ht _ (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)
  let D (t:G) (ht:t∈erosion U (flagSupport d)) (s:S):=L.maps _ (old t ht s)
  choose E Ef Es using fun (t:G) (ht:t∈erosion U (flagSupport d))=>sector_helper_slices P Q a b g R d W hp hq hr hw t (D t ht)
  refine ⟨E,?_,?_⟩
  · intro t ht θ hθ
    have h(s:S):=(L.weak _ (old t ht s) θ hθ)
    exact (lifts_alternatives h (Es t ht θ h)).imp_left (Ef t ht)
  · intro t ht ha θ hθ
    apply Es t ht θ (fun s=>L.weak _ (old t ht s) _ hθ)
    obtain ⟨s,h⟩:=(participating_slice A C d t).1 ha
    exact ⟨s,L.strong _ (old t ht s) h θ hθ⟩

theorem LocalWindow.physical {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {g:F→G} {R:Table I F}
    {U:Set G} {A C:Finset G} {O:Set (I→ℝ)} (L:LocalWindow P Q a b g R U A C O)
    (d:S→G) (W:Table I S) (hp:Positive P) (hq:Positive Q) (hr:Positive R) (hw:Positive W):
    Nonempty (LocalWindow (product P W) (product Q W) (extGrade a d) (extGrade b d) g R
      (erosion U (flagSupport d)) A (C+flagSupport d) O) := by
  classical
  have old(t:G)(ht:t∈erosion U (flagSupport d))(s:S):t-d s∈U:=ht _ (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)
  let D (t:G) (ht:t∈erosion U (flagSupport d)) (s:S):=L.maps _ (old t ht s)
  choose E Ef Es using fun (t:G) (ht:t∈erosion U (flagSupport d))=>sector_physical_slices P Q a b g R d W hp hq hr hw t (D t ht)
  refine ⟨E,?_,?_⟩
  · intro t ht θ hθ
    have h(s:S):=(L.weak _ (old t ht s) θ hθ)
    exact (lifts_alternatives h (Es t ht θ h)).imp_left (Ef t ht)
  · intro t ht ha θ hθ
    apply Es t ht θ (fun s=>L.weak _ (old t ht s) _ hθ)
    obtain ⟨s,h⟩:=(participating_slice A C d t).1 ha
    exact ⟨s,L.strong _ (old t ht s) h θ hθ⟩

end Release007.Graded
#print axioms Release007.Graded.LocalWindow.helper
#print axioms Release007.Graded.LocalWindow.physical