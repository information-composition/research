import Release007.InductionRareCutoffs
import Release007.HarmonicGluingAtlas
/-! The signal known to be positive is precisely the quotient of the finite
leftover moments, after actual per-row denominator and numerator corrections. -/
noncomputable section
namespace Release007.Graded.RareBounds
open StrictRaw Harmonic
open scoped BigOperators
variable {I X C G:Type} [Fintype I] [Fintype X] [Fintype C] [AddCommGroup G] [DecidableEq G]
theorem bulk_by_flag (p:Table I X) (a:X→G) (d:C→G) (z:G) (f:C→ℝ) (α:I→ℝ):
    bulk p a d z f α=∑c,RawFlagTable.gradeMoment p a (z-d c) α*f c:=by
  classical
  unfold bulk
  rw [occ_sum_flag (V:=fun x c=>Real.exp (score α p x)*f c)]
  apply Finset.sum_congr rfl;intro c _
  rw [RawFlagTable.gradeMoment,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro x _
  by_cases h:a x=z-d c <;> simp [h]
end Release007.Graded.RareBounds

namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {I X Y G F:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y]
    [AddCommGroup G] [DecidableEq G] [Fintype F] [DecidableEq F] [Nonempty F]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
theorem remaining_reserve (L ε:ℝ):R.remaining L ε=R.reserve L ε:=by
  funext i c;unfold remaining budget reserve rareRates
  rw [Finset.mul_sum];congr 1
  apply Finset.sum_congr rfl;intro j _
  unfold mass;ring

theorem baseline_tilt {L ε:ℝ} (pos:Positive (R.remaining L ε)) (α:I→ℝ) (c:Fin H.count):
    Real.exp (score α (R.remaining L ε) c)=Real.exp (score α (traceTable H) c)*Real.exp (dot α (R.tilt L ε c)):=by
  rw [←Real.exp_add];apply congrArg Real.exp
  unfold score dot tilt
  simp only [Real.log_div (pos _ _).ne' (traceTable_pos _ _ _).ne',mul_sub,Finset.sum_sub_distrib]
  ring

/-- The actual mass-corrected output of the sampler, same grid for every physical
flag. The label type can be any finite common set; Bernstein is one realization. -/
def correctedSamples (S:Table I F) (T:Fin H.count→Table I F) (tpos:∀c,Positive (T c)):RawFlagTable I (Fin H.count) where
  label _:=F
  row c:=Analytic.corrected S (T c)
  pos c:=Analytic.corrected_pos S (T c) (tpos c)

theorem correctedSamples_mass (S:Table I F) (spos:Positive S) (T:Fin H.count→Table I F) (tpos:∀c,Positive (T c)) (c:Fin H.count) (i:I):
    mass ((correctedSamples S T tpos).row c) i=mass S i:=Analytic.mass_corrected S (T c) spos (tpos c) i

def shiftRows (S:Table I F) (T:Fin H.count→Table I F) (c:Fin H.count):I→ℝ:=Analytic.shift S (T c)
def rawRatios (S:Table I F) (T:Fin H.count→Table I F) (α:I→ℝ) (c:Fin H.count):ℝ:=Analytic.moment (T c) α/Analytic.moment S α

def physicalSignal {L ε:ℝ} (rem:Positive (R.remaining L ε)) (S:Table I F) (T:Fin H.count→Table I F) (tp:∀c,Positive (T c))
    (z:Z (V:=V)) (α:I→ℝ):ℝ:=
  RawFlagTable.bulkSignal (RawFlagTable.single _ rem) R.table (R.rareRates L ε) H.grade P Q a b z.1 (fun m=>R.k m z) (correctedSamples S T tp) S α

theorem physical_ray (hp:Positive P) (hq:Positive Q) {L ε:ℝ} (ep:0<ε) (rem:Positive (R.remaining L ε)) (S:Table I F)
    (T:Fin H.count→Table I F) (tp:∀c,Positive (T c)) (z:Z (V:=V)) (D:ExteriorData I) (t:ℝ):
    let α:=ray D t
    let h:=R.realized L ε D t (shiftRows S T) (rawRatios S T α)
    R.physicalSignal rem S T tp z α=bulk P a H.grade z.1 h α-bulk Q b H.grade z.1 h α+ε*R.rareGap L z α:=by
  dsimp only [physicalSignal,RawFlagTable.bulkSignal]
  rw [R.scaled_gap L ep z hp hq _ (ray_sum D t),bulk_by_flag,bulk_by_flag,←Finset.sum_sub_distrib]
  congr 1;apply Finset.sum_congr rfl;intro c _
  rw [RawFlagTable.single_moment]
  change (_-_) * (Real.exp (score (ray D t) (R.remaining L ε) c)*
    (Analytic.moment (Analytic.corrected S (T c)) (ray D t)/Analytic.moment S (ray D t)))=_
  rw [R.baseline_tilt rem,Analytic.corrected_ratio _ _ (tp c)]
  dsimp [realized,shiftRows,rawRatios,baseline,dot];ring

theorem physical_outer {U:Profile I (Fin H.count)} {J:ℝ} (A:TailPlan R U J) (hp:Positive P) (hq:Positive Q)
    {ε:ℝ} (ep:0<ε) (es:ε≤A.ε₀):
    ∃B₀:ℝ,A.T₀≤B₀ ∧ ∀B≥B₀,∀(F:Type) [Fintype F] [DecidableEq F] [Nonempty F],
    ∀(S:Table I F) (T:Fin H.count→Table I F) (tp:∀c,Positive (T c)),
    (∀c i,|shiftRows S T c i|≤1)→
    (∀(D:ExteriorData I) t,t≥B→∀c,rawRatios S T (ray D t) c≤Real.exp (J*(1+B)))→
    ∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥B→
      0<R.physicalSignal (fun i c=>((A.reserve ε ep.le es).2 i c).1) S T tp z (ray D t):=by
  obtain ⟨B₀,hB,win⟩:=A.realized ε ep es
  refine ⟨B₀,hB,?_⟩;intro B big F _ _ _ S T tp shifts cap D z t ht
  rw [R.physical_ray hp hq ep]
  let r:=rawRatios S T (ray D t)
  have rn(c:Fin H.count):0≤r c:=(div_pos (Analytic.moment_pos _ _) (Analytic.moment_pos _ _)).le
  have beat:=win B big D z t ht (shiftRows S T) shifts r rn (cap D t ht)
  have g(c:Fin H.count):0≤R.realized A.L ε D t (shiftRows S T) r c:=by
    unfold realized baseline
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (rn c))
  have src:=bulk_nn P a H.grade z.1 _ g (ray D t)
  change 0<bulk P a H.grade z.1 _ (ray D t)-bulk Q b H.grade z.1 _ (ray D t)+ε*R.rareGap A.L z (ray D t)
  linarith only [beat,src]

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.physical_ray
#print axioms Release007.Graded.RareAtlas.physical_outer