import Release007.InductionFFHTTemplates
/-! A normalized fallback on *every* source and an upper bound on its wrong
mass at each target. Inside a typical class it is the truncated own target;
outside, the large-deviation construction supplied a fallback. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT.TypeReserve
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
variable {p:Table I X} {q:Table I Y} (R:TypeReserve p q)
local notation "τ" => tolerance I Y
def cond (k:I) (y:Y):ℝ:=if y∈R.target k then q k y/maskMass q R.target k else 0
def background (x:X) (y:Y):ℝ:=(R.cls x).elim (R.fallback x y) (fun k=>R.cond k y)
def outside (x:X) (y:Y):ℝ:=if R.cls x=none then R.fallback x y else 0

theorem cond_pos (hq:Positive q) (k:I) (y:Y):0≤R.cond k y:=by
  unfold cond;split_ifs
  · exact (div_pos (hq _ _) (by linarith only [R.target_typ k])).le
  · exact le_rfl
theorem cond_norm (k:I):∑y,R.cond k y=1:=by
  unfold cond
  rw [Finset.sum_ite_mem,Finset.univ_inter,←Finset.sum_div]
  exact div_self (ne_of_gt (show 0<maskMass q R.target k by linarith only [R.target_typ k]))
theorem cond_le (hq:Positive q) (k:I) (y:Y):R.cond k y≤2*q k y:=by
  unfold cond;split_ifs
  · have pm:=R.target_typ k
    apply (div_le_iff₀ (by linarith only [pm])).2
    nlinarith only [mul_nonneg (hq k y).le (show 0≤2*maskMass q R.target k-1 by linarith only [pm])]
  · positivity [le_of_lt (hq k y)]

theorem bg_pos (hq:Positive q) (x:X) (y:Y):0≤R.background x y:=by
  cases he:R.cls x with
  | none=>simpa [background,he] using R.stochastic.1 x y
  | some k=>simpa [background,he] using R.cond_pos hq k y
theorem bg_norm (x:X):(∑y,R.background x y)=1:=by
  cases he:R.cls x with
  | none=>simpa [background,he] using R.stochastic.2 x
  | some k=>simpa [background,he] using R.cond_norm k

theorem bg_split (x:X) (y:Y): R.background x y=R.outside x y+∑k,if R.cls x=some k then R.cond k y else 0:=by
  cases h:R.cls x with
  | none=>simp [background,outside,h]
  | some k=>simp [background,outside,h]
theorem outside_eq_load (i:I) (y:Y):(∑x,p i x*R.outside x y)=outsideLoad p R.cls R.fallback i y:=by
  simp [outside,outsideLoad,mul_ite]

theorem bg_mass (i:I) (y:Y):(∑x,p i x*R.background x y)=
    outsideLoad p R.cls R.fallback i y+∑k,classMass p R.cls i k*R.cond k y:=by
  simp_rw [R.bg_split,mul_add,Finset.sum_add_distrib,R.outside_eq_load,Finset.mul_sum]
  congr 1;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  simp only [classMass,Finset.sum_mul,mul_ite,mul_zero,ite_mul,zero_mul]

theorem bg_cap (hp:Positive p) (hq:Positive q) (np:Normalized p) (i:I) (y:Y):
    (∑x,p i x*R.background x y)≤3*q i y:=by
  have bound(k:I):classMass p R.cls i k*R.cond k y≤(if k=i then 2*q i y else 0)+(2*τ)*q i y:=by
    by_cases hk:k=i
    · subst k;rw [if_pos rfl]
      have h:=mul_le_mul (class_le_one hp np R.cls i i) (R.cond_le hq i y) (R.cond_pos hq _ _) zero_le_one
      simp only [one_mul] at h
      linarith only [h,mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤2) (tolerance_pos I Y).le) (hq i y).le]
    · rw [if_neg hk,zero_add]
      by_cases hy:y∈R.target k
      · rw [cond,if_pos hy,←mul_div_assoc];apply (div_le_iff₀ (by linarith only [R.target_typ k])).2
        have h:=R.cross i k (Ne.symm hk) y hy
        nlinarith only [h,mul_nonneg (mul_nonneg (tolerance_pos I Y).le (hq i y).le)
            (show 0≤2*maskMass q R.target k-1 by linarith only [R.target_typ k])]
      · rw [cond,if_neg hy,mul_zero];positivity [le_of_lt (tolerance_pos I Y),le_of_lt (hq i y)]
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>bound k)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
  rw [R.bg_mass]
  have h:=tolerance_bounds I Y
  nlinarith only [s,R.shed i y,mul_le_mul_of_nonneg_right h.1 (hq i y).le,
    mul_le_mul_of_nonneg_right h.2.1 (hq i y).le,(hq i y).le]
end Release007.StrictRaw.FFHT.TypeReserve
#print axioms Release007.StrictRaw.FFHT.TypeReserve.bg_cap