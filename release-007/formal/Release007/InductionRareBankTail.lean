import Release007.InductionRareSampler
import Release007.HarmonicGluingSelection
/-! Degree-free cutoff expressed in exactly the SampleBank used by the final
published-theorem statements. No new atlas, rare shift, or witness is chosen
when joining the compact and two unbounded comparisons. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
theorem physical_eq_effective (hp:Positive p) (hq:Positive q) {L ε:ℝ} (ep:0<ε) (rem:Positive (R.remaining L ε))
    (Z:SampleBank I (Fin H.count)) (z:RareAtlas.Z (V:=V)) (α:I→ℝ) (unit:∑i,α i=1):
    R.physicalSignal rem Z.den (samples Z.den Z.sample) (samples_pos _ _ Z.positive Z.sample_pos) z α=
      R.effectiveProfile L ε Z z α:=by
  unfold physicalSignal RawFlagTable.bulkSignal effectiveProfile
  rw [R.scaled_gap L ep z hp hq α unit]
  simp only [RawFlagTable.single_moment,R.remaining_reserve]
  rfl

theorem bank_outer {U:Profile I (Fin H.count)} {K M J L ε c T:ℝ}
    (hp:Positive p) (hq:Positive q) (bounds:BulkBound p q a b H.grade (traceTable H) U K)
    (sur:∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T→c*Real.exp (t*M)≤R.rareGap L z (ray D t))
    (hc:0<c) (hm:K+6+2*J<M) (jb:0≤J) (ep:0<ε) (rem:Positive (R.remaining L ε))
    (tilt:∀i c,|R.tilt L ε c i|≤1):
    ∃B₀:ℝ,1≤B₀ ∧ ∀B≥B₀,∀Z:SampleBank I (Fin H.count),Z.small→
    (∀c f,Z.sample c f≤Real.exp (J*(1+B)))→
    ∀(D:ExteriorData I) (z:RareAtlas.Z (V:=V)) t,t≥B→0<R.effectiveProfile L ε Z z (ray D t):=by
  obtain ⟨B₀,b1,win⟩:=R.realized_tail bounds sur hc hm jb ep tilt
  refine ⟨B₀,b1,?_⟩;intro B big Z sh bounded D z t ht
  rw [←R.physical_eq_effective hp hq ep rem Z z _ (ray_sum D t),R.physical_ray hp hq ep]
  let T:=samples Z.den Z.sample
  let r:=rawRatios Z.den T (ray D t)
  have rn(c:Fin H.count):0≤r c:=(div_pos (Analytic.moment_pos _ _) (Analytic.moment_pos _ _)).le
  have cap(c:Fin H.count):r c≤Real.exp (J*(1+B)):=samples_range _ _ Z.positive Z.sample_pos _ (ray_sum D t) c (bounded c)
  have beat:=win B big D z t ht (shiftRows Z.den T) sh r rn cap
  have g(c:Fin H.count):0≤R.realized L ε D t (shiftRows Z.den T) r c:=by
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (rn c))
  have src:=bulk_nn p a H.grade z.1 _ g (ray D t)
  change 0<RareBounds.bulk p a H.grade z.1 _ (ray D t)-RareBounds.bulk q b H.grade z.1 _ (ray D t)+ε*R.rareGap L z (ray D t)
  linarith only [beat,src]

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.bank_outer