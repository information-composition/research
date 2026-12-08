import Release007.AnalyticRealizeBands
/-! # Gluing arbitrary sign-band decompositions into one finite classical flag
No identification of the individual pieces on *different* sign bands is
required. The final positive columns encode their common piecewise union. -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary

inductive BandRegion
  | left (u : ℝ) | middle (l u : ℝ) | right (l : ℝ) | all

namespace BandRegion
def carrier : BandRegion→Set ℝ
  | .left u => Iic u | .middle l u => Icc l u | .right l => Ici l | .all => univ
def ends : BandRegion→Finset ℝ
  | .left u => {u} | .middle l u => {l,u} | .right l => {l} | .all => ∅
def ordered : BandRegion→Prop
  | .middle l u => l≤u | _ => True

theorem mem_of_end {R : BandRegion} (hr : R.ordered) {x : ℝ} (hx : x∈R.ends) : x∈R.carrier := by
  cases R <;> simp_all [ends,carrier,ordered]
  rcases hx with rfl|rfl <;> simp [hr]

/-- When an open interval has no sign-band endpoint, its midpoint's sign band
contains the entire closed interval (including both endpoints). -/
theorem covers_cell (R : BandRegion) {a b : ℝ} (hab : a<b)
    (h : (a+b)/2∈R.carrier) (hno : ∀c∈R.ends,c≤a ∨ b≤c) : Icc a b ⊆ R.carrier := by
  intro t ht
  cases R with
  | left u =>
    change (a+b)/2≤u at h
    have hu := hno u (by simp [ends])
    rcases hu with hu|hu <;> change t≤u <;> linarith [ht.2]
  | middle l u =>
    change (a+b)/2∈Icc l u at h
    have hl := hno l (by simp [ends])
    have hu := hno u (by simp [ends])
    change t∈Icc l u
    constructor
    · rcases hl with hl|hl <;> linarith [ht.1,h.1]
    · rcases hu with hu|hu <;> linarith [ht.2,h.2]
  | right l =>
    change l≤(a+b)/2 at h
    have hl := hno l (by simp [ends])
    rcases hl with hl|hl <;> change l≤t <;> linarith [ht.1]
  | all => trivial
end BandRegion

/-- Input: arbitrary positive-width sign regions, overlapping consistently only
where their participating formulas coincide. Output: one pair of finite positive
rows encoding *each* requested formula on its entire positive region, with the
exact raw traces. Distinct regions' functions can use different knot sets. -/
theorem assemble_flag_rows {J : Type*} [Fintype J] (R : J→BandRegion) (g : J→ℝ→ℝ) (f : ℝ→ℝ)
    (hr : ∀j,(R j).ordered) (cover : ∀x,∃j,x∈(R j).carrier)
    (agree : ∀i j x,x∈(R i).carrier→x∈(R j).carrier→g i x=g j x)
    (htrue : ConvexOn ℝ univ f) (hconv : ∀j,ConvexOn ℝ univ (g j))
    (hmaj : ∀j x,x∈(R j).carrier→f x≤g j x)
    (hedge : ∀j x,x∈(R j).ends→g j x=f x)
    (hPL : ∀j,∃C : Finset ℝ,AffineOff C (g j))
    {L U h₁ h₂ : ℝ} (hL : 0<L)
    (hleft : ∀x,0<x→x<L→∃j,x∈(R j).carrier ∧ g j x=h₁-x*h₂)
    (hright : ∀x≥U,∃j,x∈(R j).carrier ∧ g j x=0) :
    ∃(n : ℕ)(P Q : Fin n→ℝ), (∀i,0<P i) ∧ (∀i,0<Q i) ∧ (∑i,P i)=h₁ ∧ (∑i,Q i)=h₂ ∧
      ∀j t,0<t→t∈(R j).carrier→plusTest P Q t=g j t := by
  classical
  choose i hi using cover
  let G (x : ℝ) := g (i x) x
  have heq (j x) (hx : x∈(R j).carrier) : G x=g j x := agree _ j x (hi x) hx
  let C := Finset.univ.biUnion (fun j => (R j).ends)
  have endSubset (j) : (R j).ends⊆C := fun _ h => Finset.mem_biUnion.2 ⟨j,Finset.mem_univ _,h⟩
  have hregion (a b : ℝ) (hab : a<b) (hn : ∀c∈C,c≤a ∨ b≤c) :
      ∃j,Icc a b ⊆ (R j).carrier :=
    ⟨i ((a+b)/2),(R _).covers_cell hab (hi _) (fun c hc => hn c (endSubset _ hc))⟩
  have hGconv : ConvexOn ℝ univ G := by
    apply glue_convex C f G htrue (fun x => hmaj _ _ (hi x))
    · intro x hx
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.1 hx
      exact (heq j x (BandRegion.mem_of_end (hr j) hj)).trans (hedge _ _ hj)
    · intro a b hab hn
      obtain ⟨j,hj⟩ := hregion a b hab hn
      exact ((hconv j).subset (subset_univ _) (convex_Icc a b)).congr (fun _ hx => heq _ _ (hj hx) |>.symm)
  choose K hK using hPL
  let knots := C ∪ (Finset.univ.biUnion K)
  have hpiece : AffineOff knots G := by
    intro a b hab hn
    obtain ⟨j,hj⟩ := hregion a b hab (fun c hc => hn c (Finset.mem_union_left _ hc))
    obtain ⟨p,q,h⟩ := hK j a b hab (fun c hc => hn _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
       ⟨j,Finset.mem_univ _,hc⟩)))
    exact ⟨p,q,fun x hx => (heq _ _ (hj hx)).trans (h x hx)⟩
  have hlow (x) (hx : 0<x) (h : x<L) : G x=h₁-x*h₂ := by
    obtain ⟨j,hj,hj'⟩ := hleft x hx h
    exact (heq j x hj).trans hj'
  have hhigh (x) (hx : U≤x) : G x=0 := by
    obtain ⟨j,hj,hj'⟩ := hright x hx
    exact (heq j x hj).trans hj'
  obtain ⟨n,P,Q,hP,hQ,hm1,hm2,hg⟩ := finite_affine_realization hGconv knots hpiece hL hlow hhigh
  exact ⟨n,P,Q,hP,hQ,hm1,hm2,fun j t ht hx => (hg t ht).trans (heq j t hx)⟩

#print axioms assemble_flag_rows
end Release007.Analytic.Binary
