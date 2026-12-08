import Release007.InductionPartial
import Mathlib.Data.Fintype.BigOperators

/-! Actual partial matrices survive reindexing and direct sums, with arbitrary
positive row-dependent spectator factors. A strictly larger source in the same
slice dominates its target even after the log-score translation. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
set_option maxHeartbeats 720000
variable {I X Y A B S:Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace Peel
variable {p:Table I X} {q:Table I Y}
def reindex (D:Peel p q) (e:A≃X) (f:B≃Y) : Peel (fun i=>p i ∘ e) (fun i=>q i ∘ f) where
  frac x:=D.frac (e x)
  frac_nonneg x:=D.frac_nonneg _
  frac_le_one x:=D.frac_le_one _
  filled y:=D.filled (f y)
  K x y:=D.K (e x) (f y)
  nonneg x y:=D.nonneg _ _
  budget x:=(f.sum_comp _).le.trans (D.budget _)
  exact_col i y:=(e.sum_comp (fun x=>p i x*D.K x (f y))).trans (D.exact_col ..)

theorem full_reindex (D:Peel p q) (e:A≃X) (f:B≃Y) (h:D.Full):(D.reindex e f).Full:=
  ⟨fun _=>h.1 _,fun _=>h.2 _⟩

theorem strict_reindex [Fintype I] (D:Peel p q) (e:A≃X) (f:B≃Y) (β:I→ℝ) (h:D.Strict β):(D.reindex e f).Strict β := by
  obtain ⟨x,hx⟩:=h.1
  refine ⟨⟨e.symm x,by simpa only [reindex,e.apply_symm_apply] using hx⟩,?_⟩
  intro y hy
  obtain ⟨v,hv,hs⟩:=h.2 (f y) hy
  refine ⟨e.symm v,by simpa only [reindex,e.apply_symm_apply] using hv,?_⟩
  simpa only [score,Function.comp_apply,e.apply_symm_apply] using hs

end Peel

section Sums
variable {S:Type*} [Fintype S] [DecidableEq S] {X Y:S→Type*} [∀s,Fintype (X s)] [∀s,Fintype (Y s)]
variable (p:(s:S)→Table I (X s)) (q:(s:S)→Table I (Y s)) (w:Table I S)

def sliceTable (p:(s:S)→Table I (X s)) (w:Table I S) : Table I (Sigma X):=fun i z=>w i z.1*p z.1 i z.2

def unionPeel (D:(s:S)→Peel (p s) (q s)):Peel (sliceTable p w) (sliceTable q w) where
  frac x:=(D x.1).frac x.2
  frac_nonneg x:=(D x.1).frac_nonneg _
  frac_le_one x:=(D x.1).frac_le_one _
  filled y:=(D y.1).filled y.2
  K:=spectatorKernel (fun s=>(D s).K)
  nonneg:= by
    rintro ⟨s,x⟩ ⟨t,y⟩
    by_cases h:s=t
    · subst t;simpa only [spectatorKernel,dif_pos rfl] using (D s).nonneg x y
    · simp only [spectatorKernel,dif_neg h,le_refl]
  budget:= by
    rintro ⟨s,x⟩
    rw [Fintype.sum_sigma,Finset.sum_eq_single s]
    · simpa only [spectatorKernel,dif_pos rfl] using (D s).budget x
    · intro t _ h; simp [spectatorKernel,h.symm]
    · simp
  exact_col:=by
    intro i y;obtain ⟨s,y⟩:=y
    rw [Fintype.sum_sigma,Finset.sum_eq_single s]
    · simp only [spectatorKernel,dif_pos rfl,sliceTable,mul_assoc,←Finset.mul_sum,(D s).exact_col]
      by_cases h:(D s).filled y=true
      · simp [h,(show (∑x,p s i x*(D s).K x y)=q s i y from by simpa [h] using (D s).exact_col i y)]
      · simp [h,(show (∑x,p s i x*(D s).K x y)=0 from by simpa [h] using (D s).exact_col i y)]
    · intro t _ h;simp [spectatorKernel,h]
    · simp

theorem score_slice [Fintype I] (hw:Positive w) (hp:∀s,Positive (p s)) (β:I→ℝ) (z:Sigma X):
    score β (sliceTable p w) z=score β w z.1 + score β (p z.1) z.2 := by
  simp only [score,sliceTable,Real.log_mul (hw _ _).ne' (hp _ _ _).ne',mul_add,Finset.sum_add_distrib]

theorem unionPeel_full (D:(s:S)→Peel (p s) (q s)) (h:∀s,(D s).Full) : (unionPeel p q w D).Full := ⟨fun x=>(h x.1).1 x.2,fun y=>(h y.1).2 y.2⟩

theorem unionPeel_strict [Fintype I] (hw:Positive w) (hp:∀s,Positive (p s)) (hq:∀s,Positive (q s))
    (D:(s:S)→Peel (p s) (q s)) (β:I→ℝ) (h:∀s,(D s).Full ∨ (D s).Strict β)
    (hs:∃s,(D s).Strict β) : (unionPeel p q w D).Strict β := by
  obtain ⟨s,ss⟩:=hs;obtain ⟨x,hx⟩:=ss.1
  refine ⟨⟨⟨s,x⟩,hx⟩,?_⟩
  rintro ⟨t,y⟩ hy
  have h':(D t).filled y=false:=hy
  obtain hf|ht:=h t
  · rw [hf.2 y] at h';contradiction
  · obtain ⟨v,hv,hl⟩:=ht.2 y h'
    refine ⟨⟨t,v⟩,hv,?_⟩
    rw [score_slice q w hw hq,score_slice p w hw hp]
    exact add_lt_add_right hl _

end Sums
end Release007.Graded
#print axioms Release007.Graded.unionPeel_strict