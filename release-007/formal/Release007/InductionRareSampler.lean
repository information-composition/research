import Release007.InductionRarePhysicalTail
/-! Any samples multiplying a common grid by a positive scalar per atom
have degree-free global ratios. This is exactly the common Bernstein pair,
including after a bijection of the coordinate labels. -/
noncomputable section
namespace Release007.Graded.RareBounds
open StrictRaw Harmonic
open scoped BigOperators
variable {I F C:Type} [Fintype I] [DecidableEq I] [Fintype F] [Nonempty F]
def samples (S:Table I F) (w:C→F→ℝ) (c:C):Table I F:=fun i f=>w c f*S i f
theorem samples_pos (S:Table I F) (w:C→F→ℝ) (ps:Positive S) (pw:∀c f,0<w c f) (c:C):
    Positive (samples S w c):=fun i f=>mul_pos (pw c f) (ps i f)
theorem samples_ratio (S:Table I F) (w:C→F→ℝ) (ps:Positive S) (pw:∀c f,0<w c f)
    (α:I→ℝ) (unit:∑i,α i=1) (c:C):
    Analytic.moment (samples S w c) α/Analytic.moment S α=
      (∑f,w c f*Real.exp (score α S f))/(∑f,Real.exp (score α S f)):=by
  congr 1;apply Finset.sum_congr rfl;intro f _
  change Real.exp (∑i,α i*Real.log (w c f*S i f))=_
  simp only [Real.log_mul (pw c f).ne' (ps _ _).ne',mul_add,Finset.sum_add_distrib,←Finset.sum_mul,unit,one_mul,Real.exp_add,Real.exp_log (pw c f),score]
theorem samples_range (S:Table I F) (w:C→F→ℝ) (ps:Positive S) (pw:∀c f,0<w c f)
    (α:I→ℝ) (unit:∑i,α i=1) (c:C) {M:ℝ} (bound:∀f,w c f≤M):
    Analytic.moment (samples S w c) α/Analytic.moment S α≤M:=by
  rw [samples_ratio S w ps pw α unit]
  apply (div_le_iff₀ (Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty)).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right (bound f) (Real.exp_pos _).le)

theorem samples_bernstein {D:Type} [Fintype D] (e:I→Option D) (n:ℕ) (coef:C→Analytic.Grid D n→ℝ) (c:C):
    samples (fun i=>Analytic.denominatorTable n (e i)) coef c=(fun i=>Analytic.sampledTable n (coef c) (e i)):=by
  funext i f
  change coef c f*(Analytic.gridWeight n f*Real.exp (Analytic.gridExp n f (e i)))=
    (coef c f*Analytic.gridWeight n f)*Real.exp (Analytic.gridExp n f (e i));ring
end Release007.Graded.RareBounds
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
theorem sample_outer {U:Profile I (Fin H.count)} {J:ℝ} (A:TailPlan R U J) (hp:Positive P) (hq:Positive Q)
    {ε:ℝ} (ep:0<ε) (es:ε≤A.ε₀):
    ∃B₀:ℝ,A.T₀≤B₀ ∧ ∀B≥B₀,∀(F:Type) [Fintype F] [DecidableEq F] [Nonempty F],
    ∀(S:Table I F) (ps:Positive S) (w:Fin H.count→F→ℝ) (pw:∀c f,0<w c f),
    (∀c i,|shiftRows S (samples S w) c i|≤1)→ (∀c f,w c f≤Real.exp (J*(1+B)))→
    ∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥B→
      0<R.physicalSignal (fun i c=>((A.reserve ε ep.le es).2 i c).1) S (samples S w) (samples_pos S w ps pw) z (ray D t):=by
  obtain ⟨B₀,large,out⟩:=R.physical_outer A hp hq ep es
  refine ⟨B₀,large,?_⟩;intro B b₀ F _ _ _ S ps w pw sh bounded
  apply out B b₀ F S (samples S w) (samples_pos S w ps pw) sh
  intro D t ht c
  exact samples_range S w ps pw _ (ray_sum D t) c (bounded c)

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareBounds.samples_ratio
#print axioms Release007.Graded.RareAtlas.sample_outer