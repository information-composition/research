import Release007.AnalyticProtectedMesh
/-! # Genuine convex approximants on synchronized protected grids
A coarse modulus is chosen before selecting protected cells. After those cells
are fixed, freely refine to an arbitrarily small second tolerance everywhere
else. The protected secants remain exact. -/
noncomputable section
open Set
namespace Release007.Analytic.Binary
variable {F J : Type*} [Fintype F] [Fintype J]

theorem two_tolerance_grid (f : F→ℝ→ℝ) (hf : ∀i,ConvexOn ℝ univ (f i))
    (L U C : ℝ) (hC : 0<C) (hc : ∀i,ContinuousOn (f i) (Icc L U)) :
    ∃dC>0,∀(l u : J→ℝ) (A : Finset ℝ), L∈A→U∈A→
      (∀x∈A,x∈Icc L U) → (∀j,l j∈A ∧ u j∈A) →
      (∀x∈A,∀j,x∉Ioo (l j) (u j)) →
      (∀j,l j<u j ∧ u j-l j<dC) →
      ∀D>0,∃(S : Finset ℝ)(g : F→ℝ→ℝ), A⊆S ∧
      (∀i,GeneratedOn (S:Set ℝ) (g i)) ∧ (∀i x,x∈S→g i x=f i x) ∧
      (∀i j x,x∈Icc (l j) (u j) → g i x=secant (f i) (l j) (u j) x) ∧
      (∀i x,x∈Icc L U→|g i x-f i x|≤C) ∧
      (∀i x,x∈Icc L U→(∀j,x∉Ioo (l j) (u j))→|g i x-f i x|≤D) := by
  classical
  obtain ⟨dC,hdC,hmodC⟩ := common_secant_modulus f L U C hc hC
  refine ⟨dC,hdC,?_⟩
  intro l u A hL hU hbound hend hguard hwidth D hD
  obtain ⟨d,hd,hmod⟩ := common_secant_modulus f L U (min C D) hc (lt_min hC hD)
  obtain ⟨S,hAS,hSbound,hSguard,hsmall⟩ :=
    protected_mesh A l u hd hbound hend hguard
  have hS : S.Nonempty := ⟨L,hAS hL⟩
  choose g aa bb hG hfit htail using fun i => interpolant_supported (f i) (hf i) S hS
  have hprotected (i j x) (hx : x∈Icc (l j) (u j)) :
      g i x=secant (f i) (l j) (u j) x := by
    apply exact_cell (hG i) (hfit i) (hAS (hend j).1) (hAS (hend j).2) (hwidth j).1 hx
    intro k hk
    by_contra! h
    exact hSguard k hk j ⟨h.1,h.2⟩
  have happrox (i x) (hx : x∈Icc L U) :
      |g i x-f i x|≤C ∧ ((∀j,x∉Ioo (l j) (u j))→|g i x-f i x|≤D) := by
    by_cases h : x∈S
    · simp only [hfit i x h,sub_self,abs_zero]
      exact ⟨hC.le,fun _ => hD.le⟩
    obtain ⟨a,ha,b,hb,hax,hxb,hgap⟩ := adjacent_bracket S (hAS hL) (hAS hU) hx h
    have hab := hax.trans hxb
    have hxx : x∈Icc a b := ⟨hax.le,hxb.le⟩
    rw [exact_cell (hG i) (hfit i) ha hb hab hxx hgap]
    rcases hsmall a ha b hb hab hgap with hh|⟨j,rfl,rfl⟩
    · have H := hmod i a b x (hSbound a ha) (hSbound b hb) hab hxx hh
      exact ⟨H.trans (min_le_left ..), fun _ => H.trans (min_le_right ..)⟩
    · exact ⟨hmodC i _ _ x (hSbound _ ha) (hSbound _ hb) hab hxx (hwidth j).2,
             fun he => (he j ⟨hax,hxb⟩).elim⟩
  exact ⟨S,g,hAS,hG,hfit,hprotected,fun i x hx => (happrox i x hx).1,
             fun i x hx => (happrox i x hx).2⟩

#print axioms two_tolerance_grid
end Release007.Analytic.Binary
