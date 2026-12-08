import Release007.InductionFFHTFallback
/-! Simultaneous rigorous finite error accounting for the deterministic
templates and their compensating row-budget subtraction. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT.TypeReserve
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
variable {p:Table I X} {q:Table I Y} (R:TypeReserve p q)
local notation "τ" => tolerance I Y
def alloc (w:I→Y→ℝ) (x:X) (y:Y):ℝ:=∑k,w k y*R.piece k y x
def spent (w:I→Y→ℝ) (x:X):ℝ:=∑k,∑y,w k y*R.rare k y x
def candidate (w:I→Y→ℝ) (x:X) (y:Y):ℝ:=R.alloc w x y+R.outside x y-R.spent w x*R.background x y

theorem spend_bound (hp:Positive p) (hq:Positive q) {w:I→Y→ℝ}
    (lo:∀i y,0≤w i y) (hi:∀i y,w i y≤2) (x:X):0≤R.spent w x ∧ R.spent w x≤1/64:=by
  refine ⟨Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun y _=>mul_nonneg (lo k y) (R.rare_nonneg hp hq _ _ _))),?_⟩
  have h(k:I)(y:Y):w k y*R.rare k y x≤2*τ:=
    mul_le_mul (hi _ _) (R.rare_le hp _ _ _) (R.rare_nonneg hp hq _ _ _) (by norm_num)
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>Finset.sum_le_sum (s:=Finset.univ) (fun y _=>h k y))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  change (∑k,∑y,w k y*R.rare k y x)≤_
  nlinarith only [z,(tolerance_bounds I Y).2.2]

theorem alloc_reorder (w:I→Y→ℝ) (i:I) (y:Y):
    (∑x,p i x*R.alloc w x y)=∑k,w k y*(∑x,p i x*R.piece k y x):=by
  simp only [alloc,Finset.mul_sum];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro x _;ring

theorem alloc_bounds (hp:Positive p) (hq:Positive q) {w:I→Y→ℝ}
    (lo:∀i y,0≤w i y) (hi:∀i y,w i y≤2) (i:I)(y:Y):
    w i y*q i y≤∑x,p i x*R.alloc w x y ∧ (∑x,p i x*R.alloc w x y)≤w i y*q i y+q i y/32:=by
  rw [R.alloc_reorder]
  have nn(k:I):0≤∑x,p i x*R.piece k y x:=Finset.sum_nonneg (fun x _=>mul_nonneg (hp i x).le (R.pos_piece hp hq _ _ _))
  have B(k:I):w k y*(∑x,p i x*R.piece k y x)≤(if k=i then w i y*q i y else 0)+(4*τ)*q i y:=by
    by_cases hk:k=i
    · subst k;rw [if_pos rfl,R.correct hp]
      linarith only [mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤4) (tolerance_pos I Y).le) (hq i y).le]
    · rw [if_neg hk,zero_add]
      have m:=mul_le_mul (hi k y) (R.wrong hp hq i k (Ne.symm hk) y) (nn k) (show (0:ℝ)≤2 by norm_num)
      linarith only [m]
  refine ⟨?_,?_⟩
  · rw [←R.correct hp i y];exact Finset.single_le_sum (f:=fun k=>w k y*∑x,p i x*R.piece k y x)
      (fun k _=>mul_nonneg (lo k y) (nn k)) (Finset.mem_univ i)
  · have z:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>B k)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
    nlinarith only [z,mul_le_mul_of_nonneg_right (tolerance_bounds I Y).2.1 (hq i y).le]

theorem subtract_bounds (hp:Positive p) (hq:Positive q) (np:Normalized p) {w:I→Y→ℝ}
    (lo:∀i y,0≤w i y) (hi:∀i y,w i y≤2) (i:I)(y:Y):
    0≤∑x,p i x*(R.spent w x*R.background x y) ∧ (∑x,p i x*(R.spent w x*R.background x y))≤3*q i y/64:=by
  have cap(x:X):p i x*(R.spent w x*R.background x y)≤(1/64)*(p i x*R.background x y):=by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (R.spend_bound hp hq lo hi x).2 (mul_nonneg (hp _ _).le (R.bg_pos hq _ _))
  refine ⟨Finset.sum_nonneg (fun x _=>mul_nonneg (hp _ _).le (mul_nonneg (R.spend_bound hp hq lo hi x).1 (R.bg_pos hq _ _))),?_⟩
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>cap x)
  rw [←Finset.mul_sum] at z
  linarith only [z,R.bg_cap hp hq np i y]

theorem candidate_bounds (hp:Positive p) (hq:Positive q) (np:Normalized p) {w:I→Y→ℝ}
    (lo:∀i y,0≤w i y) (hi:∀i y,w i y≤2) (i:I)(y:Y):
    w i y*q i y-q i y/4≤∑x,p i x*R.candidate w x y ∧
    (∑x,p i x*R.candidate w x y)≤w i y*q i y+q i y/4:=by
  simp only [candidate,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,R.outside_eq_load]
  have sh:=R.shed i y
  have sh0:0≤outsideLoad p R.cls R.fallback i y:=by
    apply Finset.sum_nonneg;intro x _;split_ifs<;>first | exact mul_nonneg (hp i x).le (R.stochastic.1 x y) | exact le_rfl
  obtain ⟨l,r⟩:=R.alloc_bounds hp hq lo hi i y
  obtain ⟨l',r'⟩:=R.subtract_bounds hp hq np lo hi i y
  constructor<;>linarith only [l,r,l',r',sh,sh0,mul_le_mul_of_nonneg_right (tolerance_bounds I Y).1 (hq i y).le,(hq i y).le]
end Release007.StrictRaw.FFHT.TypeReserve
#print axioms Release007.StrictRaw.FFHT.TypeReserve.candidate_bounds