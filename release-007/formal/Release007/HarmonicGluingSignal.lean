import Release007.HarmonicGluingRare
import Release007.HarmonicGluingPerFlag
/-! # One exact scalar equation for the actual final tables, with the spectator cancelled
It is an identity on the entire real exponent space, not just on a compact set. -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.Peel
open StrictRaw
variable {I X Y:Type} [Fintype X] [Fintype Y] (p:Table I X) (q:Table I Y)
def leaveSourceEquiv:(leaveAll p q).Unused≃X where
  toFun x:=x.val
  invFun x:=⟨x,zero_lt_one⟩
  left_inv _:=rfl
  right_inv _:=rfl
def leaveTargetEquiv:(leaveAll p q).Unfilled≃Y where
  toFun y:=y.val
  invFun y:=⟨y,rfl⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem leave_source_moment [Fintype I] [DecidableEq I] (α:I→ℝ):
    Analytic.moment (leaveAll p q).leftoverSource α=Analytic.moment p α:=by
  apply moment_equiv _ _ (leaveSourceEquiv p q) _ α
  intro i x;change (1-0)*p i x.val=p i x.val;ring
theorem leave_target_moment [Fintype I] [DecidableEq I] (α:I→ℝ):
    Analytic.moment (leaveAll p q).leftoverTarget α=Analytic.moment q α:=
  moment_equiv _ _ (leaveTargetEquiv p q) (fun _ _=>rfl) α
end Release007.Graded.Peel

namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C M F X Y G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype M] [DecidableEq M]
    [Fintype F] [DecidableEq F] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable (B:RawFlagTable I C) (R:M→RawFlagTable I C) (v:Table I M) (F₀:Table I F) (hv:Positive v) (hf:Positive F₀)
variable (d:C→G) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (t:G)
variable (D:(m:M)→Peel ((R m).sector p a d t) ((R m).sector q b d t))

def rareGap (α:I→ℝ):ℝ:=∑m,Real.exp (score α v m)*
  (Analytic.moment (D m).leftoverSource α-Analytic.moment (D m).leftoverTarget α)

theorem bulkRare_moment_gap (hp:Positive p) (hq:Positive q) (α:I→ℝ):
    Analytic.moment (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverSource α-
    Analytic.moment (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverTarget α=
    (Analytic.moment (B.sector p a d t) α-Analytic.moment (B.sector q b d t) α)+
      Analytic.moment F₀ α*rareGap R v d p q a b t D α:=by
  refine (residual_moments (rareComponent (F:=F) B R) (rareWeight v F₀) (rareWeight_pos hv hf)
         d p q a b t (rareParts B R d p q a b t D) hp hq α).trans ?_
  rw [Fintype.sum_option,Fintype.sum_prod_type,rare_coeff_none]
  change 1*(Analytic.moment (Peel.leaveAll (B.sector p a d t) (B.sector q b d t)).leftoverSource α-
      Analytic.moment (Peel.leaveAll (B.sector p a d t) (B.sector q b d t)).leftoverTarget α) + _=_
  rw [Peel.leave_source_moment,Peel.leave_target_moment,one_mul]
  congr 1
  unfold rareGap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro m _
  change (∑f,Real.exp (score α (rareWeight v F₀) (some (m,f)))*
    (Analytic.moment (D m).leftoverSource α-Analytic.moment (D m).leftoverTarget α))=_
  simp only [rare_coeff_some v F₀ hv hf]
  change _=(∑f,Real.exp (score α F₀ f))*_
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro f _;ring

/-- Effective scalar tested by the approximation argument. -/
def bulkSignal [Nonempty F] (N:RawFlagTable I C) (S:Table I F) (α:I→ℝ):ℝ:=
  (∑c,(gradeMoment p a (t-d c) α-gradeMoment q b (t-d c) α)*
    (Analytic.moment (B.row c) α*(Analytic.moment (N.row c) α/Analytic.moment S α)))+
    rareGap R v d p q a b t D α

theorem actual_ratio [Nonempty F] (N:RawFlagTable I C) (S:Table I F) (hs:Positive S)
    (hp:Positive p) (hq:Positive q) (α:I→ℝ):
    let B':=correctedBulk B N S hs
    let F':=commonSpectator S
    let K:=bulkRarePeel B' R v F' hv (common_pos S hs) d p q a b t D
    (Analytic.moment K.leftoverSource α-Analytic.moment K.leftoverTarget α)/Analytic.moment F' α=
      bulkSignal B R v d p q a b t D N S α:=by
  dsimp only
  rw [bulkRare_moment_gap _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq,add_div,sector_gap_ratio _ _ _ _ p q hp hq]
  dsimp only [bulkSignal]
  rw [mul_div_cancel_left₀ _ (Analytic.moment_pos _ _).ne']

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.actual_ratio

