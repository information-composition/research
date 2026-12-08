import Release007.HarmonicGluingSignal
import Release007.InductionRarePreparation
/-! # The rare atlas returned by compactness feeds the actual finite probability tables
Keeping ε outside is valid precisely on the entire sum-one exponent hyperplane,
including negative exponents. Original trace budgets survive uniformly for small ε. -/
noncomputable section
open scoped BigOperators Topology
namespace Release007.Graded.RareAtlas
open StrictRaw RawFlagTable Filter
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
def rareRates (L ε:ℝ):Table I R.J:=fun i m=>ε*R.rate L m i
theorem rareRates_pos (L:ℝ) {ε:ℝ} (he:0<ε):Positive (R.rareRates L ε):=fun _ _=>mul_pos he (Real.exp_pos _)
def reserve (L ε:ℝ):Table I (Fin H.count):=fun i c=>traceTable H i c-∑m,R.rareRates L ε i m*mass ((R.table m).row c) i
theorem reserve_at_zero (L:ℝ):R.reserve L 0=traceTable H:=by funext i c;simp [reserve,rareRates]
theorem reserve_continuous (L:ℝ) (i:I) (c:Fin H.count):Continuous (fun ε=>R.reserve L ε i c):=by unfold reserve rareRates;fun_prop
theorem reserve_positive_near_zero (L:ℝ):∀ᶠ ε:ℝ in 𝓝 0,Positive (R.reserve L ε):=by
  have hi(i:I)(c:Fin H.count):∀ᶠ ε:ℝ in 𝓝 0,0<R.reserve L ε i c:=by
    apply ((R.reserve_continuous L i c).continuousAt (x:=0)).eventually_const_lt
    change 0<R.reserve L 0 i c
    rw [R.reserve_at_zero]
    exact traceTable_pos H i c
  exact Filter.eventually_all.2 (fun i:I=>Filter.eventually_all.2 (hi i))
theorem rareRates_log (L:ℝ) {ε:ℝ} (he:0<ε) (α:I→ℝ) (j:R.J):
    score α (R.rareRates L ε) j=(∑i,α i)*Real.log ε+score α (fun i m=>R.rate L m i) j:=by
  have hh(i:I):R.rate L j i≠0 := (Real.exp_pos _).ne'
  simp only [score,rareRates,Real.log_mul he.ne' (hh _),mul_add,Finset.sum_add_distrib,Finset.sum_mul]
theorem unscaled_gap (L:ℝ) (z:Z (V:=V)) (hp:Positive p) (hq:Positive q) (α:I→ℝ):
    RawFlagTable.rareGap R.table (fun i m=>R.rate L m i) H.grade p q a b z.1 (fun m=>R.k m z) α=R.rareGap L z α:=by
  unfold RawFlagTable.rareGap RareAtlas.rareGap
  have he:=moment_slices (fun j=>R.srcRows j z) (fun i m=>R.rate L m i) (fun j=>R.src_pos hp j z) (fun i j=>Real.exp_pos _) α
  have hf:=moment_slices (fun j=>R.tgtRows j z) (fun i m=>R.rate L m i) (fun j=>R.tgt_pos hq j z) (fun i j=>Real.exp_pos _) α
  change Analytic.moment (R.shiftedSource L z) α=_ at he
  change Analytic.moment (R.shiftedTarget L z) α=_ at hf
  rw [he,hf,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro j _
  rw [mul_sub];rfl

theorem scaled_gap (L:ℝ) {ε:ℝ} (he:0<ε) (z:Z (V:=V)) (hp:Positive p) (hq:Positive q) (α:I→ℝ) (hα:∑i,α i=1):
    RawFlagTable.rareGap R.table (R.rareRates L ε) H.grade p q a b z.1 (fun m=>R.k m z) α=ε*R.rareGap L z α:=by
  rw [←R.unscaled_gap L z hp hq]
  unfold RawFlagTable.rareGap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [R.rareRates_log L he,hα,one_mul,Real.exp_add,Real.exp_log he];ring

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.scaled_gap
