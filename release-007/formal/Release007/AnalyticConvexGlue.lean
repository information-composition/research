import Release007.AnalyticProtectedMesh
import Mathlib.Analysis.Convex.Slope
/-! # Global convexity across band boundaries, without matching derivatives
A piecewise convex majorant of a globally convex function which agrees with it
at every seam is globally convex. This is the exact glue needed when adjacent
bands use unrelated decompositions, scales and knots. -/
noncomputable section
open Set
namespace Release007.Analytic.Binary

theorem convex_below_line {S : Set ℝ} {f : ℝ→ℝ} (hf : ConvexOn ℝ S f)
    {x z y a b : ℝ} (hx : x∈S) (hz : z∈S) (hxz : x<z) (hy : y∈Icc x z)
    (h₁ : f x≤a+b*x) (h₂ : f z≤a+b*z) : f y≤a+b*y := by
  obtain ⟨hp,hq⟩ := theta_in_interval hxz hy
  let q := theta x z y
  have h1q : 0≤1-q := sub_nonneg.2 hq
  have ht : (1-q)*x+q*z=y := weighted_time hxz y
  have h := hf.2 hx hz h1q hp (show 1-q+q=1 by ring)
  simp only [smul_eq_mul] at h
  rw [ht] at h
  apply h.trans
  calc
    _ ≤ (1-q)*(a+b*x)+q*(a+b*z) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ h1q) (mul_le_mul_of_nonneg_left h₂ hp)
    _ = _ := by linear_combination b*ht

theorem convex_below_secant {S : Set ℝ} {f : ℝ→ℝ} (hf : ConvexOn ℝ S f)
    {x z y : ℝ} (hx : x∈S) (hz : z∈S) (hxz : x<z) (hy : y∈Icc x z) :
    f y≤secant f x z y := by
  obtain ⟨hp,hq⟩ := theta_in_interval hxz hy
  have h := hf.2 hx hz (sub_nonneg.2 hq) hp (show 1-theta x z y+theta x z y=1 by ring)
  simpa only [smul_eq_mul,weighted_time hxz y,secant] using h

/-- Majorization by the actual cell secants, even when the interpolants were
built using a normalized common grid shared with unrelated functions. -/
theorem interpolant_majorizes (S : Finset ℝ) {f g : ℝ→ℝ} (hg : GeneratedOn (S:Set ℝ) g)
    (hf : ConvexOn ℝ univ f) (hfit : ∀x∈S,g x=f x) {L U : ℝ} (hL : L∈S) (hU : U∈S) :
    ∀x∈Icc L U,f x≤g x := by
  classical
  intro x hx
  by_cases hn : x∈S
  · exact (hfit x hn).symm.le
  obtain ⟨l,hl,u,hu,hlx,hxu,hgap⟩ := adjacent_bracket S hL hU hx hn
  have h := exact_cell hg hfit hl hu (hlx.trans hxu) ⟨hlx.le,hxu.le⟩ hgap
  rw [h]
  exact convex_below_secant hf (mem_univ _) (mem_univ _) (hlx.trans hxu) ⟨hlx.le,hxu.le⟩

/-- No derivative across a seam is assumed. Agreement with the lower true
convex function there forces the correct slope ordering. -/
theorem glue_convex (C : Finset ℝ) (f g : ℝ→ℝ) (hf : ConvexOn ℝ univ f)
    (hmajor : ∀x,f x≤g x) (hseams : ∀x∈C,g x=f x)
    (hcell : ∀a b : ℝ,a<b→(∀c∈C,c≤a ∨ b≤c)→ConvexOn ℝ (Icc a b) g) :
    ConvexOn ℝ univ g := by
  classical
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ hxy hyz
  have hxz := hxy.trans hyz
  let b := (g z-g x)/(z-x)
  let a := g x-b*x
  have hx : a+b*x=g x := by dsimp [a];ring
  have hz : a+b*z=g z := by
    dsimp [a,b];field_simp [(sub_pos.2 hxz).ne'];ring
  have hcomp (t) (ht : t∈Icc x z) : f t≤a+b*t :=
    convex_below_line hf (mem_univ _) (mem_univ _) hxz ht ((hmajor x).trans hx.symm.le) ((hmajor z).trans hz.symm.le)
  let S := insert x (insert z (C.filter (·∈Icc x z)))
  have hxs : x∈S := Finset.mem_insert_self ..
  have hzs : z∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hsb (t) (ht : t∈S) : t∈Icc x z := by
    rcases Finset.mem_insert.1 ht with rfl|h
    · exact ⟨le_rfl,hxz.le⟩
    rcases Finset.mem_insert.1 h with rfl|h
    · exact ⟨hxz.le,le_rfl⟩
    exact (Finset.mem_filter.1 h).2
  have hnodes (t) (ht : t∈S) : g t≤a+b*t := by
    rcases Finset.mem_insert.1 ht with rfl|h
    · exact hx.symm.le
    rcases Finset.mem_insert.1 h with rfl|h
    · exact hz.symm.le
    obtain ⟨hc,ht'⟩ := Finset.mem_filter.1 h
    rw [hseams _ hc];exact hcomp _ ht'
  have hy : g y≤a+b*y := by
    by_cases hys : y∈S
    · exact hnodes _ hys
    obtain ⟨l,hl,u,hu,hly,hyu,hgap⟩ := adjacent_bracket S hxs hzs ⟨hxy.le,hyz.le⟩ hys
    have hn (c) (hc : c∈C) : c≤l ∨ u≤c := by
      by_cases hn' : c∈Icc x z
      · exact hgap c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hc,hn'⟩)))
      · by_contra! hh
        exact hn' ⟨(hsb l hl).1.trans hh.1.le,hh.2.le.trans (hsb u hu).2⟩
    have hlu := hly.trans hyu
    exact convex_below_line (hcell l u hlu hn) ⟨le_rfl,hlu.le⟩ ⟨hlu.le,le_rfl⟩ hlu
       ⟨hly.le,hyu.le⟩ (hnodes _ hl) (hnodes _ hu)
  apply (div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)).2
  have h₁ : g y-g x≤b*(y-x) := by linarith [hx,hy, mul_sub b y x]
  have h₂ : b*(z-y)≤g z-g y := by linarith [hz,hy,mul_sub b z y]
  calc
    (g y-g x)*(z-y) ≤ (b*(y-x))*(z-y) := mul_le_mul_of_nonneg_right h₁ (sub_pos.2 hyz).le
    _ = (b*(z-y))*(y-x) := by ring
    _ ≤ (g z-g y)*(y-x) := mul_le_mul_of_nonneg_right h₂ (sub_pos.2 hxy).le

#print axioms interpolant_majorizes
#print axioms glue_convex
end Release007.Analytic.Binary
