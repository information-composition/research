import Release007.InductionFFHTLowLeak
import Release007.InductionFFHTCube
/-! Candidate is genuinely nonnegative. Outside rows have mass exactly one;
all rows in a given typical class have the same mass, before any limit. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT.TypeReserve
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
variable {p:Table I X} {q:Table I Y} (R:TypeReserve p q)
def column (k:I)(y:Y):ℝ:=if y∈R.target k then q k y/classMass p R.cls k k else 0
def coreMass (w:I→Y→ℝ) (k:I):ℝ:=∑y,w k y*R.column k y
theorem typ_rewrite (k:I)(y:Y)(x:X):R.typ k y x=if R.cls x=some k then R.column k y else 0:=by
  by_cases h:R.cls x=some k<;>by_cases a:y∈R.target k<;>simp [typ,column,h,a]
theorem col_nonneg (hq:Positive q) (k:I) (y:Y):0≤R.column k y:=by
  unfold column;split_ifs<;>first | exact (div_pos (hq _ _) (by linarith only [R.source_typ k])).le | exact le_rfl
theorem col_cap (hq:Positive q) (k:I) (y:Y):R.column k y≤2*q k y:=by
  unfold column;split_ifs
  · have m:=R.source_typ k
    apply (div_le_iff₀ (by linarith only [m])).2
    nlinarith only [mul_nonneg (hq k y).le (show 0≤2*classMass p R.cls k k-1 by linarith only [m])]
  · positivity [le_of_lt (hq k y)]
theorem core_cap (hq:Positive q) (nq:Normalized q) {w:I→Y→ℝ} (hi:∀i y,w i y≤2) (k:I):R.coreMass w k≤4:=by
  have h(y:Y):w k y*R.column k y≤4*q k y:=by
    have z:=mul_le_mul (hi k y) (R.col_cap hq k y) (R.col_nonneg hq k y) (show (0:ℝ)≤2 by norm_num)
    linarith only [z]
  have h':=Finset.sum_le_sum (s:=Finset.univ) (fun y _=>h y)
  rw [←Finset.mul_sum,nq k,mul_one] at h';exact h'

theorem total_candidate (w:I→Y→ℝ) (x:X):rowTotal (R.candidate w) x=(R.cls x).elim 1 (R.coreMass w):=by
  have sumA:(∑y,R.alloc w x y)=R.spent w x+∑k,if R.cls x=some k then R.coreMass w k else 0:=by
    unfold alloc spent;rw [Finset.sum_comm]
    simp only [piece,mul_add,Finset.sum_add_distrib]
    congr 1;apply Finset.sum_congr rfl;intro k _
    by_cases h:R.cls x=some k<;>simp [R.typ_rewrite,h,coreMass]
  unfold rowTotal candidate
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,sumA,←Finset.mul_sum,R.bg_norm,mul_one]
  cases h:R.cls x with
  | none=>simp [outside,h,R.stochastic.2]
  | some k=>simp [outside,h]

theorem admissible (hp:Positive p) (hq:Positive q) (np:Normalized p) (nq:Normalized q) {w:I→Y→ℝ}
    (lo:∀i y,1/2≤w i y) (hi:∀i y,w i y≤2):R.candidate w∈admitted R.cls:=by
  have nn(i:I)(y:Y):0≤w i y:=le_trans (by norm_num) (lo i y)
  have a(x:X)(y:Y):0≤R.alloc w x y:=Finset.sum_nonneg (fun k _=>mul_nonneg (nn _ _) (R.pos_piece hp hq _ _ _))
  have small(x:X):0≤R.spent w x ∧ R.spent w x≤1/64:=R.spend_bound hp hq nn hi x
  have good(x:X)(y:Y):0≤R.candidate w x y:=by
    cases e:R.cls x with
    | none=>
      simp only [candidate,outside,background,e,if_pos rfl,Option.elim_none]
      have h:=mul_le_mul_of_nonneg_right (show R.spent w x≤1 by linarith only [(small x).2]) (R.stochastic.1 x y)
      simp only [one_mul] at h
      change 0≤R.alloc w x y+R.fallback x y-R.spent w x*R.fallback x y
      linarith only [a x y,h]
    | some k=>
      simp only [candidate,outside,background,e,Option.some_ne_none,if_false,Option.elim_some,add_zero]
      by_cases m:y∈R.target k
      · have term:w k y*R.piece k y x≤R.alloc w x y:=Finset.single_le_sum (f:=fun j=>w j y*R.piece j y x)
          (fun j _=>mul_nonneg (nn _ _) (R.pos_piece hp hq _ _ _)) (Finset.mem_univ k)
        have ii:0<classMass p R.cls k k:=by linarith only [R.source_typ k]
        have own:q k y≤R.piece k y x:=by
          have div:q k y≤q k y/classMass p R.cls k k:=(le_div_iff₀ ii).2 (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (class_le_one hp np R.cls k k) (hq k y).le)
          have ty:R.typ k y x=q k y/classMass p R.cls k k:=by simp [typ,m,e]
          unfold piece;rw [ty];linarith only [div,R.rare_nonneg hp hq k y x]
        have lower:=mul_le_mul (lo k y) own (hq k y).le (nn _ _)
        have upper:=mul_le_mul (small x).2 (R.cond_le hq k y) (R.cond_pos hq k y) (show (0:ℝ)≤1/64 by norm_num)
        linarith only [term,lower,upper,(hq k y).le]
      · simpa only [cond,if_neg m,mul_zero,sub_zero] using a x y
  have total(x:X):rowTotal (R.candidate w) x≤4:=by
    rw [R.total_candidate];cases h:R.cls x with
    | none=>norm_num
    | some k=>exact R.core_cap hq nq hi k
  refine ⟨⟨good,fun x y=>(Finset.single_le_sum (f:=(R.candidate w) x) (fun j _=>good _ _) (Finset.mem_univ y)).trans (total x)⟩,?_,?_⟩
  · intro x h;rw [R.total_candidate,h];rfl
  · intro x z h;rw [R.total_candidate,R.total_candidate,h]
end Release007.StrictRaw.FFHT.TypeReserve
#print axioms Release007.StrictRaw.FFHT.TypeReserve.admissible