import Release007.AnalyticConvexGlue
import Release007.AnalyticHingeRealization
/-! # Final flag realization from convex PL band pieces
The curve need not be supplied as a sum of hinges. Local affine cells, convexity
and its two raw tails suffice; Lean constructs the finite positive rows and both
exact mass equalities. -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary

def AffineOff (C : Finset ℝ) (f : ℝ→ℝ) : Prop :=
  ∀l u : ℝ,l<u→(∀c∈C,c≤l ∨ u≤c)→∃a b : ℝ,∀x∈Icc l u,f x=a+b*x

theorem affine_convex (a b : ℝ) : ConvexOn ℝ univ (fun x => a+b*x) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ c d _ _ h
  simp only [smul_eq_mul]; apply le_of_eq
  linear_combination -a*h

theorem Generated.convex {g : ℝ→ℝ} (h : Generated g) : ConvexOn ℝ univ g := by
  induction h with
  | affine a b => exact affine_convex _ _
  | step hg k d hd ih =>
    have H : ConvexOn ℝ univ (fun x : ℝ => x-k) := by
      simpa [sub_eq_add_neg,add_comm] using affine_convex (-k) 1
    exact ih.add ((H.sup (convexOn_const (0:ℝ) convex_univ)).smul hd)

theorem secant_eq_affine {f : ℝ→ℝ} {l u x a b : ℝ} (hlu : l<u) (hx : x∈Icc l u)
    (hf : ∀y∈Icc l u,f y=a+b*y) : secant f l u x=f x := by
  rw [secant,hf l ⟨le_rfl,hlu.le⟩,hf u ⟨hlu.le,le_rfl⟩,hf x hx]
  linear_combination b*(weighted_time hlu x)

theorem finite_affine_realization {f : ℝ→ℝ} (hf : ConvexOn ℝ univ f)
    (C : Finset ℝ) (hcell : AffineOff C f) {L R h₁ h₂ : ℝ} (hL : 0<L)
    (hleft : ∀t,0<t→t<L→f t=h₁-t*h₂) (hright : ∀t≥R,f t=0) :
    ∃(n : ℕ)(P Q : Fin n→ℝ), (∀i,0<P i) ∧ (∀i,0<Q i) ∧
      (∑i,P i)=h₁ ∧ (∑i,Q i)=h₂ ∧ ∀t>0,plusTest P Q t=f t := by
  classical
  let b := max (max 0 R) L+1
  have hRb : R<b := by dsimp [b];linarith [le_max_right 0 R,le_max_left (max 0 R) L]
  have hLb : L<b := by dsimp [b];linarith [le_max_right (max 0 R) L]
  have hb : 0<b := hL.trans hLb
  let U := b+1
  have hbU : b<U := by dsimp [U];linarith
  let S := insert 0 (insert b (insert U (C.filter (·∈Icc 0 U))))
  have h0S : (0:ℝ)∈S := Finset.mem_insert_self ..
  have hbS : b∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hUS : U∈S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have hbounds (x) (hx : x∈S) : x∈Icc 0 U := by
    rcases Finset.mem_insert.1 hx with hh|hx
    · rw [hh];exact ⟨le_rfl,hb.le.trans hbU.le⟩
    rcases Finset.mem_insert.1 hx with hh|hx
    · rw [hh];exact ⟨hb.le,hbU.le⟩
    rcases Finset.mem_insert.1 hx with hh|hx
    · rw [hh];exact ⟨hb.le.trans hbU.le,le_rfl⟩
    exact (Finset.mem_filter.1 hx).2
  obtain ⟨g,a,d,hG,hfit,hR⟩ := interpolant_supported f hf S ⟨0,h0S⟩
  have exact' (x : ℝ) (hx : x∈Icc 0 U) : g x=f x := by
    by_cases hxS : x∈S
    · exact hfit x hxS
    obtain ⟨l,hl,u,hu,hlx,hxu,hgap⟩ := adjacent_bracket S h0S hUS hx hxS
    have hno (k) (hk : k∈C) : k≤l ∨ u≤k := by
      by_cases hh : k∈Icc 0 U
      · exact hgap _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
           (Finset.mem_filter.2 ⟨hk,hh⟩))))
      · by_contra! bad
        exact hh ⟨(hbounds _ hl).1.trans bad.1.le,bad.2.le.trans (hbounds _ hu).2⟩
    have hlu := hlx.trans hxu
    obtain ⟨a',b',h⟩ := hcell l u hlu hno
    exact (exact_cell hG hfit hl hu hlu ⟨hlx.le,hxu.le⟩ hgap).trans
       (secant_eq_affine hlu ⟨hlx.le,hxu.le⟩ h)
  have gb : g b=0 := (hfit _ hbS).trans (hright _ hRb.le)
  have gU : g U=0 := (hfit _ hUS).trans (hright _ (hRb.trans hbU).le)
  have outside (t) (ht : U≤t) : g t=0 := by
    have hh := (hR t (fun x hx => (hbounds x hx).2.trans ht)).2
    rw [hright t ((hRb.trans hbU).le.trans ht)] at hh
    have hg := chord_below hG.forget.convex hbU ht (a:=0) (b:=0)
       (by simpa using gb.symm) (by simpa using gU.symm)
    exact le_antisymm hh (by simpa using hg)
  have low (t) (ht : 0<t) (h : t<L) : g t=h₁-t*h₂ :=
    (exact' t ⟨ht.le,(h.trans (hLb.trans hbU)).le⟩).trans (hleft t ht h)
  obtain ⟨n,P,Q,hP,hQ,hm₁,hm₂,he⟩ := realize_hinge hG.forget hL low outside
  refine ⟨n,P,Q,hP,hQ,hm₁,hm₂,?_⟩
  intro t ht
  rw [he t ht]
  rcases le_total t U with h|h
  · exact exact' t ⟨ht.le,h⟩
  · rw [outside t h,hright t ((hRb.trans hbU).le.trans h)]

/-- Directly usable even if different decompositions supply the per-band
convexity on either side of each seam. -/
theorem glued_hinge_rows (cuts knots : Finset ℝ) (f g : ℝ→ℝ) (hf : ConvexOn ℝ univ f)
    (hmajor : ∀x,f x≤g x) (hseams : ∀x∈cuts,g x=f x)
    (hband : ∀a b : ℝ,a<b→(∀c∈cuts,c≤a ∨ b≤c)→ConvexOn ℝ (Icc a b) g)
    (hPL : AffineOff knots g) {L R h₁ h₂ : ℝ} (hL : 0<L)
    (hleft : ∀t,0<t→t<L→g t=h₁-t*h₂) (hright : ∀t≥R,g t=0) :
    ∃(n : ℕ)(P Q : Fin n→ℝ), (∀i,0<P i) ∧ (∀i,0<Q i) ∧
      (∑i,P i)=h₁ ∧ (∑i,Q i)=h₂ ∧ ∀t>0,plusTest P Q t=g t :=
  finite_affine_realization (glue_convex cuts f g hf hmajor hseams hband) knots hPL hL hleft hright

#print axioms finite_affine_realization
#print axioms glued_hinge_rows
end Release007.Analytic.Binary
