import Release007.InductionSpectator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Exact partial classical conversion at a separated log-score direction.
K is the effective nonnegative flow on the full input mass: its row budget
may use at most the peeled fraction (subnormalization/discard is allowed).
Residual source and target are actual columns, not auxiliary witnesses. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
set_option maxHeartbeats 650000
variable {I X Y F G:Type*} [Fintype X] [Fintype Y]

structure Peel (p:Table I X) (q:Table I Y) where
  frac:X→ℝ
  frac_nonneg:∀x,0≤frac x
  frac_le_one:∀x,frac x≤1
  filled:Y→Bool
  K:X→Y→ℝ
  nonneg:∀x y,0≤K x y
  budget:∀x,(∑y,K x y)≤frac x
  exact_col:∀i y,(∑x,p i x*K x y)=if filled y then q i y else 0

def score [Fintype I] (β:I→ℝ) (p:Table I X) (x:X):ℝ:=∑i,β i*Real.log (p i x)

namespace Peel
variable {p:Table I X} {q:Table I Y}
def Full (D:Peel p q):Prop:=(∀x,D.frac x=1) ∧ ∀y,D.filled y=true
def Strict [Fintype I] (D:Peel p q) (β:I→ℝ):Prop:=(∃x,D.frac x<1) ∧
  ∀y,D.filled y=false→∃x,D.frac x<1 ∧ score β q y < score β p x

theorem full_of_kernel (K:X→Y→ℝ) (hc:Substochastic K) (he:Converts p q K):
    ∃D:Peel p q,D.Full := by
  refine ⟨⟨fun _=>1,fun _=>zero_le_one,fun _=>le_rfl,fun _=>true,K,hc.1,hc.2,?_⟩,fun _=>rfl,fun _=>rfl⟩
  exact he

/-- The finite strict residual condition survives on an open neighborhood,
with every peeled column, fraction and actual converter unchanged. -/
theorem isOpen_strict [Fintype I] (D:Peel p q):IsOpen {β:I→ℝ|D.Strict β} := by
  classical
  change IsOpen {β:I→ℝ|(∃x,D.frac x<1) ∧ ∀ y,D.filled y=false→∃x,D.frac x<1 ∧ score β q y<score β p x}
  apply IsOpen.and isOpen_const
  rw [Set.setOf_forall];apply isOpen_iInter_of_finite
  intro y
  by_cases h:D.filled y=false
  · simp only [h,true_implies]
    rw [Set.setOf_exists];apply isOpen_iUnion
    intro x
    apply IsOpen.and isOpen_const
    apply isOpen_lt <;> unfold score <;> fun_prop
  · simp [h]

end Peel
variable [Fintype F] [AddCommGroup G] [DecidableEq G]
def sectorTable (P:Table I X) (a:X→G) (g:F→G) (R:Table I F) (t:G):Table I (Occ a g t):=
  fun i z=>P i z.1.1*R i z.1.2
abbrev SectorPeel (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F) (t:G):=
  Peel (sectorTable P a g R t) (sectorTable Q b g R t)

end Release007.Graded
#print axioms Release007.Graded.Peel.isOpen_strict