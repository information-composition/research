import Release007.InductionRareScalarWindow
import Release007.HarmonicGluingFormal
/-! An exact, pointwise coordinate adapter. The finite compact theorem and
the outer-tail theorem manipulate the very same physical scalar. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

theorem formal_match {L ε:ℝ} (rem:Positive (R.reserve L ε)) (U:Profile I (Fin H.count))
    (M:Fin H.count→(I→ℝ)→ℝ) (z:Z (V:=V)) (D:ExteriorData I) (t:ℝ) (eq:∀c,M c (ray D t)=U D t c):
    R.formal L ε M z (ray D t)=R.formalGap U L ε z D t:=by
  have hrem:Positive (R.remaining L ε):=(R.remaining_reserve L ε).symm ▸ rem
  rw [formalGap,bulk_by_flag,bulk_by_flag,←Finset.sum_sub_distrib]
  unfold formal
  congr 1
  apply Finset.sum_congr rfl;intro c _
  rw [←sub_mul,←R.remaining_reserve,R.baseline_tilt hrem,idealRatio,eq]
  dsimp only [corrected]
  field_simp [(Real.exp_pos (score (ray D t) (traceTable H) c)).ne']

theorem formal_match_test {L ε:ℝ} (rem:Positive (R.reserve L ε)) {U:Profile I (Fin H.count)}
    (T:ℝ) (h:∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T→0<R.formalGap U L ε z D t)
    (D:ExteriorData I) (z:Z (V:=V)) (t:ℝ) (ht:t≥T)
    (M:Fin H.count→(I→ℝ)→ℝ) (point:∀c,M c (ray D t)=U D t c):
    0<R.formal L ε M z (ray D t):=(R.formal_match rem U M z D t point).symm ▸ h D z t ht
end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.formal_match