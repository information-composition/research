import Release007.HarmonicPartialFibers
import Release007.InductionHeights
/-! # At the maximal nonzero height one true source column remains unused, above every unfilled target -/
noncomputable section
open scoped BigOperators
namespace Release007.Harmonic
variable {I X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq A] {p:Table I X} {q:Table I Y}
  {g:X→A} {k:Y→A} {sel:A→Prop}
def FiberPartial.out (D:FiberPartial p q g k sel) (x:X) := ∑y,D.K x y

theorem FiberPartial.spent_on (D:FiberPartial p q g k sel) (cut:A→Prop) [DecidablePred cut]
    (included:∀a,cut a→sel a) (i:I) :
    (∑x,(if cut (g x) then p i x else 0)*D.out x)=∑y,if cut (k y) then q i y else 0 := by
  simp only [FiberPartial.out,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy:cut (k y)
  · rw [if_pos hy,←D.filled i y (included _ hy)]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hk:D.K x y=0
    · simp [hk]
    · rw [if_pos ((D.agrees x y hk) ▸ hy)]
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hk:D.K x y=0
    · simp [hk]
    · rw [if_neg (fun hg=>hy ((D.agrees x y hk) ▸ hg)),zero_mul]

theorem FiberPartial.unused (D:FiberPartial p q g k sel) (cut:A→Prop) [DecidablePred cut]
    (included:∀a,cut a→sel a) (i:I)
    (h:(∑y,if cut (k y) then q i y else 0)<∑x,if cut (g x) then p i x else 0) :
    ∃x,cut (g x) ∧ D.out x<1 := by
  by_contra! hn
  have e:=D.spent_on cut included i
  have eq (x:X) : (if cut (g x) then p i x else 0)*D.out x = if cut (g x) then p i x else 0 := by
    by_cases hc:cut (g x)
    · have hv:D.out x=1:=le_antisymm (D.budget.2 x) (hn x hc)
      rw [if_pos hc,hv,mul_one]
    · rw [if_neg hc,zero_mul]
  simp_rw [eq] at e
  exact h.ne e.symm

def FiberPartial.peel (D:FiberPartial p q g k sel) [DecidablePred sel] : Graded.Peel p q where
  frac:=D.out
  frac_nonneg x:=Finset.sum_nonneg fun y _=>D.budget.1 x y
  frac_le_one:=D.budget.2
  filled y:=decide (sel (k y))
  K:=D.K
  nonneg:=D.budget.1
  budget _:=le_rfl
  exact_col i y:=by
    by_cases h:sel (k y)
    · simpa only [decide_eq_true h,ite_true] using D.filled i y h
    · simp only [decide_eq_false h,Bool.false_eq_true,if_false]
      exact Finset.sum_eq_zero (fun x _=>by rw [D.target_zero y h x,mul_zero])

theorem threshold_peel [Fintype I] (p:Table I X) (q:Table I Y) (s:X→A) (t:Y→A) (height:A→ℝ) (H:ℝ)
    (hr:∀a,H≤height a→∃K,Substochastic K ∧ Converts (baseAt p s a) (baseAt q t a) K)
    (β:I→ℝ) (B:ℝ) (hx:∀x,Graded.score β p x=height (s x)+B) (hy:∀y,Graded.score β q y=height (t y)+B)
    (i:I) (hs:(∑y,if height (t y)=H then q i y else 0)<∑x,if height (s x)=H then p i x else 0) :
    ∃D:Graded.Peel p q,D.Strict β := by
  classical
  let sel:=fun a=>H≤height a
  obtain ⟨D⟩:=fiber_partial_exists p q s t sel hr
  obtain ⟨x,hx',un⟩:=D.unused (fun a=>height a=H) (fun _ hc=>hc.ge) i hs
  refine ⟨D.peel,⟨x,un⟩,?_⟩
  intro y h
  have hno:¬sel (t y):=by
    intro hh
    have hf:D.peel.filled y=true:=decide_eq_true hh
    rw [hf] at h;cases h
  refine ⟨x,un,?_⟩
  rw [hx x,hy y,hx']
  have hl:height (t y)<H:=lt_of_not_ge hno
  linarith

theorem all_heights_full (p:Table I X) (q:Table I Y) (s:X→A) (t:Y→A)
    (hr:∀a,∃K,Substochastic K ∧ Converts (baseAt p s a) (baseAt q t a) K) : ∃D:Graded.Peel p q,D.Full := by
  obtain ⟨D⟩:=fiber_partial_exists p q s t (fun _=>True) (fun a _=>hr a)
  exact Graded.Peel.full_of_kernel D.K D.budget (fun i y=>D.filled i y trivial)

end Release007.Harmonic
