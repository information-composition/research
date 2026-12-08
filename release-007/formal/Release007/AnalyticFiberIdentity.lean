import Release007.AnalyticApproxMesh

/-! # Classwise equality on a binary sign band (§3.2)
When each effective-scale fiber has its own affine identity, any one common
grid containing the band's endpoints in every participating normalized variable
preserves the entire shifted signed test, even if grids split it differently
at different scales. This is stronger than synchronizing one guard half. -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary
variable {M : Type*} [Fintype M]

omit [Fintype M] in
theorem sum_affine_grid (S : Finset ℝ) (D : Finset M) (c : M→ℝ) (f g : M→ℝ→ℝ)
    (hg : ∀m,GeneratedOn (S:Set ℝ) (g m)) (hfit : ∀m x,x∈S→g m x=f m x)
    {L U : ℝ} (hL : L∈S) (hU : U∈S) {a b : ℝ}
    (haff : ∀x∈Icc L U,(∑m∈D,c m*f m x)=a+b*x) (x : ℝ) (hx : x∈Icc L U) :
    (∑m∈D,c m*g m x)=(∑m∈D,c m*f m x) := by
  classical
  by_cases hn : x∈S
  · simp_rw [fun m => hfit m x hn]
  obtain ⟨l,hl,u,hu,hlx,hxu,hgap⟩ := adjacent_bracket S hL hU hx hn
  have hlu := hlx.trans hxu
  have hL' : L≤l := (hgap L hL).resolve_right (by linarith [hx.1])
  have hU' : u≤U := (hgap U hU).resolve_left (by linarith [hx.2])
  have h₁ := haff l ⟨hL',hlu.le.trans hU'⟩
  have h₂ := haff u ⟨hL'.trans hlu.le,hU'⟩
  simp_rw [fun m => exact_cell (hg m) (hfit m) hl hu hlu ⟨hlx.le,hxu.le⟩ hgap,secant]
  let q := theta l u x
  change (∑m∈D, c m*((1-q)*f m l+q*f m u))=_
  have hsum : (∑m∈D,c m*((1-q)*f m l+q*f m u))=
      (1-q)*(∑m∈D,c m*f m l)+q*(∑m∈D,c m*f m u) := by
    simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hsum,h₁,h₂,haff x hx]
  linear_combination b*(weighted_time hlu x)

def AffineFibers (c r : M→ℝ) (f : M→ℝ→ℝ) (L U : ℝ) : Prop := by
  classical
  exact ∀s∈Finset.univ.image r,∃a b : ℝ,∀x∈Icc (L/s) (U/s),
      (∑m∈Finset.univ.filter (r ·=s), c m*f m x)=a+b*x

theorem scale_fibers_preserved (S : Finset ℝ) (c r : M→ℝ) (hr : ∀m,0<r m) (f g : M→ℝ→ℝ)
    (hg : ∀m,GeneratedOn (S:Set ℝ) (g m)) (hfit : ∀m x,x∈S→g m x=f m x)
    (L U : ℝ) (hend : ∀m,L/r m∈S ∧ U/r m∈S) (hFib : AffineFibers c r f L U)
    (a b x : ℝ) (hx : x∈Icc L U) :
    signedTest c r g a b x=signedTest c r f a b x := by
  classical
  let R := Finset.univ.image r
  have hmaps (m : M) (_ : m∈(Finset.univ:Finset M)) : r m∈R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sumfiber (h : M→ℝ→ℝ) : (∑s∈R,∑m∈Finset.univ.filter (r ·=s),c m*h m (x/s)) =
      ∑m,c m*h m (x/r m) := by
    have heq : (∑s∈R,∑m∈Finset.univ.filter (r ·=s),c m*h m (x/s)) =
       (∑s∈R,∑m∈Finset.univ.filter (r ·=s),c m*h m (x/r m)) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro m hm
      rw [(Finset.mem_filter.1 hm).2]
    rw [heq]
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  unfold signedTest
  rw [←sumfiber f,←sumfiber g]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨a',b',h⟩ := hFib s hs
  obtain ⟨m,_,e⟩ := Finset.mem_image.1 hs
  subst s
  exact sum_affine_grid S _ c f g hg hfit (hend m).1 (hend m).2 h (x/r m)
     ⟨(div_le_div_iff_of_pos_right (hr m)).2 hx.1,(div_le_div_iff_of_pos_right (hr m)).2 hx.2⟩

#print axioms sum_affine_grid
#print axioms scale_fibers_preserved
end Release007.Analytic.Binary
