import Release007.InductionRareRay
import Release007.HarmonicGluingMass
/-! Preparation package for strict comparison gluing, including exact spent
mass and both the quantitative arbitrary absolute-bulk and relative-target
bounds. All predicates concern the identical finite flag tables and maps. -/
noncomputable section
namespace Release007.Graded
open Harmonic StrictRaw
open scoped BigOperators
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
theorem rare_preparation (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G)
    (hp:Positive P) (hq:Positive Q)
    (h:∀β∈exterior I,∃L:RawFlagTable I (Fin H.count),∀t∈V,∃k:SectorPeel P Q a b (flagGrades H.grade L.label) (flagRows L.row) t,k.Strict (coords β)):
    ∃R:RareAtlas P Q a b H V,(∀j z,(R.k j z).Conserves) ∧ ∀M:ℝ,
      ∃L:ℝ,0<L ∧ ∃g:ℝ,0<g ∧ ∃c:ℝ,0<c ∧ ∃T:ℝ,1≤T ∧
      (∀(D:ExteriorData I) (z:RareAtlas.Z (V:=V)),∃u:R.allSrc z,M<score (dir D) (R.shiftedSource L z) u ∧
        ∀y:R.allTgt z,g+score (dir D) (R.shiftedTarget L z) y≤score (dir D) (R.shiftedSource L z) u) ∧
      ∀(D:ExteriorData I) (z:RareAtlas.Z (V:=V)) t,t≥T→c*Real.exp (t*M)≤R.rareGap L z (ray D t):=by
  obtain ⟨R,he⟩:=make_rare_atlas_with P Q a b H V (fun _ _ k=>k.Conserves) (by
    intro β hb;obtain ⟨T,w⟩:=h β hb
    exact ⟨T,fun t ht=>by obtain ⟨k,hk⟩:=w t ht;exact ⟨k.tighten,k.tighten_strict _ hk,k.tighten_conserves⟩⟩)
  exact ⟨R,he,R.surplus hp hq⟩
end Release007.Graded
#print axioms Release007.Graded.rare_preparation
