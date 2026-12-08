import Release007.InductionRarePreparation
import Release007.AnalyticBudget
/-! Actual rare mass reserved from each original flag separately. The
per-flag/per-row remaining bulk is positive and has uniformly O(ε)
logarithmic tilt even when the chosen shifts are very large. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators
open Harmonic StrictRaw
namespace RareBounds
theorem finite_upper {J:Type*} [Fintype J] (f:J→ℝ):∃C:ℝ,0≤C ∧ ∀j,|f j|≤C:=by
  classical
  exact ⟨∑j,|f j|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),fun j=>
    Finset.single_le_sum (f:=fun k=>|f k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)⟩

theorem ray_abs_sum {I:Type} [Fintype I] [DecidableEq I] (D:ExteriorData I) (t:ℝ) (ht:0≤t):
    ∑i,|ray D t i|=1+2*t:=by
  classical
  have eq(i:I):|ray D t i|=(Analytic.vertex D.apex i)*(1+t)+t*D.w i:=by
    change |Analytic.vertex D.apex i+t*dir D i|=_
    by_cases h:i=D.apex
    · subst i;simp [Analytic.vertex,dir_apex,D.zero_apex,abs_of_nonneg (by linarith:0≤1+t)]
    · have zm:Analytic.vertex D.apex i=0:=by simp [Analytic.vertex,h]
      have neg:dir D i= -D.w i:=by simp [dir,ExteriorLayout.spike,h]
      rw [zm,neg,zero_add,mul_neg,abs_neg,abs_of_nonneg (mul_nonneg ht (D.nonneg i)),zero_mul,zero_add]
  simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,D.sum_one,mul_one,Analytic.vertex,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true];ring

theorem ray_abs_dot {I:Type} [Fintype I] [DecidableEq I] (D:ExteriorData I) (t:ℝ) (ht:0≤t) (b:I→ℝ)
    {C:ℝ} (h:∀i,|b i|≤C):|dot (ray D t) b|≤(1+2*t)*C:=by
  simpa only [dot,ray_abs_sum D t ht] using Analytic.abs_dot_le (ray D t) b C h
end RareBounds

namespace RareAtlas
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
def budget (L:ℝ) (i:I) (c:Fin H.count):ℝ:=∑j:R.J,R.rate L j i*∑u,(R.table j).row c i u
def remaining (L ε:ℝ) (i:I) (c:Fin H.count):ℝ:=traceTable H i c-ε*R.budget L i c
def tilt (L ε:ℝ) (c:Fin H.count) (i:I):ℝ:=Real.log (R.remaining L ε i c/traceTable H i c)
theorem budget_nn (L:ℝ) (i:I) (c:Fin H.count):0≤R.budget L i c:=by
  apply Finset.sum_nonneg;intro j _
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun u _=>((R.table j).pos c i u).le))

theorem budget_uniform (L:ℝ):∃η:ℝ,0<η ∧ ∃ε₀:ℝ,0<ε₀ ∧
    ∀ε:ℝ,0≤ε→ε≤ε₀→η*ε≤1 ∧ ∀i c,0<R.remaining L ε i c ∧ |R.tilt L ε c i|≤η*ε:=by
  let f:=fun z:I×Fin H.count=>R.budget L z.1 z.2/traceTable H z.1 z.2
  obtain ⟨C,hC,bound⟩:=RareBounds.finite_upper f
  let η:=2*C+1
  have hη:0<η:=by dsimp [η];linarith only [hC]
  refine ⟨η,hη,η⁻¹,inv_pos.mpr hη,?_⟩
  intro ε ep es
  have ηε:η*ε≤1:=by simpa only [mul_inv_cancel₀ hη.ne'] using mul_le_mul_of_nonneg_left es hη.le
  refine ⟨ηε,?_⟩
  intro i c
  have hi:R.budget L i c/traceTable H i c≤C:=(le_abs_self (f (i,c))).trans (bound (i,c))
  have hc':ε*(R.budget L i c/traceTable H i c)≤1/2:=by
    have g:=mul_le_mul_of_nonneg_left hi ep
    dsimp [η] at ηε
    nlinarith only [g,ηε,ep]
  have fee:=Analytic.row_budget (traceTable_pos H i c) (R.budget_nn L i c) ep hc'
  refine ⟨fee.1,fee.2.trans ?_⟩
  have hh:=mul_le_mul_of_nonneg_left hi ep
  dsimp [η];nlinarith only [hh,ep]

/-- Multiplicative bulk moment error, uniform in the physical flag and all
t≥0, with exponent cost exactly 2 (regardless of the size of L/η). -/
theorem tilt_error {L ε η:ℝ} (ep:0≤ε) (en:0≤η) (e1:η*ε≤1)
    (h:∀i c,|R.tilt L ε c i|≤η*ε) (D:ExteriorData I) (t:ℝ) (ht:0≤t) (c:Fin H.count):
    |Real.exp (dot (ray D t) (R.tilt L ε c))-1|≤ε*(2*η*Real.exp 1)*(1+t)*Real.exp (2*t):=by
  let u:=dot (ray D t) (R.tilt L ε c)
  have h₁:|u|≤(1+2*t)*(η*ε):=RareBounds.ray_abs_dot D t ht _ (fun i=>h i c)
  have pt:0≤1+2*t:=by linarith
  have h₂:|u|≤1+2*t:=h₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left e1 pt)
  have ez:=Real.exp_le_exp.mpr h₂
  rw [Real.exp_add] at ez
  have r:=mul_le_mul h₁ ez (Real.exp_pos _).le (mul_nonneg pt (mul_nonneg en ep))
  have ee:1+2*t≤2*(1+t):=by linarith
  calc
    _ ≤ |u| * Real.exp |u|:=Analytic.exp_sub_one_abs u
    _ ≤ ((1+2*t)*(η*ε))*(Real.exp 1*Real.exp (2*t)):=r
    _ ≤ (2*(1+t)*(η*ε))*(Real.exp 1*Real.exp (2*t)):=by gcongr
    _ = _:=by ring

end RareAtlas
end Release007.Graded
#print axioms Release007.Graded.RareAtlas.budget_uniform
#print axioms Release007.Graded.RareAtlas.tilt_error