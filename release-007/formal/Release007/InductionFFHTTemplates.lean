import Release007.InductionFFHTData
/-! Genuine finite typical/rare templates. The rare supplier may be reused
for every requested target column; the incident budget accounts for this. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
attribute [local instance] Classical.propDecidable
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
variable {p:Table I X} {q:Table I Y}
local notation "τ" => tolerance I Y

theorem tolerance_bounds (I Y:Type) [Fintype I] [Fintype Y]:
    tolerance I Y≤1/128 ∧ (Fintype.card I:ℝ)*tolerance I Y≤1/128 ∧
      (Fintype.card I:ℝ)*(Fintype.card Y:ℝ)*tolerance I Y≤1/128:=by
  have m:0≤(Fintype.card I:ℝ):=Nat.cast_nonneg _
  have n:0≤(Fintype.card Y:ℝ):=Nat.cast_nonneg _
  have δ:0≤tolerance I Y:=(tolerance_pos _ _).le
  have a:=tolerance_card I Y
  have mn:=mul_nonneg m n
  have f(x:ℝ)(hx:x≤(1+(Fintype.card I:ℝ))*(1+(Fintype.card Y:ℝ))):
      x*tolerance I Y≤1/128:=(mul_le_mul_of_nonneg_right hx δ).trans_eq a
  exact ⟨by simpa using f 1 (by nlinarith),f _ (by nlinarith),f _ (by nlinarith)⟩

theorem class_nonneg (hp:Positive p) (s:X→Option I) (i k:I):0≤classMass p s i k:=
  Finset.sum_nonneg (fun x _=>by split_ifs<;>first | exact (hp i x).le | exact le_rfl)
theorem class_le_one (hp:Positive p) (np:Normalized p) (s:X→Option I) (i k:I):classMass p s i k≤1:=by
  rw [←np i];apply Finset.sum_le_sum;intro x _;split_ifs<;>first | exact le_rfl | exact (hp i x).le
theorem mask_le_one (hq:Positive q) (nq:Normalized q) (U:I→Finset Y) (i:I):maskMass q U i≤1:=by
  rw [←nq i];exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>(hq _ _).le)

namespace TypeReserve
variable (R:TypeReserve p q)
def supp (k:I) (y:Y) (hy:y∉R.target k):X:=(R.supply k y hy).choose
def rare (k:I) (y:Y) (x:X):ℝ:=
  if hy:y∉R.target k then if x=R.supp k y hy then q k y/p k x else 0 else 0
def typ (k:I) (y:Y) (x:X):ℝ:=
  if y∈R.target k then if R.cls x=some k then q k y/classMass p R.cls k k else 0 else 0
def piece (k:I) (y:Y) (x:X):ℝ:=R.rare k y x+R.typ k y x
theorem rare_nonneg (hp:Positive p) (hq:Positive q) (k:I)(y:Y)(x:X):0≤R.rare k y x:=by
  unfold rare;split_ifs<;>first | exact (div_pos (hq _ _) (hp _ _)).le | exact le_rfl
theorem typ_nonneg (hq:Positive q) (k:I)(y:Y)(x:X):0≤R.typ k y x:=by
  have pm:0<classMass p R.cls k k:=by linarith only [R.source_typ k]
  unfold typ;split_ifs<;>first | exact (div_pos (hq _ _) pm).le | exact le_rfl
theorem pos_piece (hp:Positive p) (hq:Positive q) (k:I)(y:Y)(x:X):0≤R.piece k y x:=
  add_nonneg (R.rare_nonneg hp hq _ _ _) (R.typ_nonneg hq _ _ _)

theorem rare_le (hp:Positive p) (k:I)(y:Y)(x:X):R.rare k y x≤τ:=by
  by_cases hy:y∈R.target k
  · simpa [rare,hy] using (tolerance_pos I Y).le
  · by_cases hx:x=R.supp k y hy
    · subst x;simpa [rare,hy] using (div_le_iff₀ (hp k (R.supp k y hy))).2 (R.supply k y hy).choose_spec.1
    · simpa [rare,hy,hx] using (tolerance_pos I Y).le

theorem typ_load (i k:I) (y:Y): (∑x,p i x*R.typ k y x)=
    if y∈R.target k then classMass p R.cls i k*(q k y/classMass p R.cls k k) else 0:=by
  by_cases h:y∈R.target k
  · simp only [typ,if_pos h,classMass,Finset.sum_mul];apply Finset.sum_congr rfl;intro x _
    by_cases hx:R.cls x=some k<;>simp [hx]
  · simp [typ,h]
theorem rare_load (i k:I) (y:Y) (hy:y∉R.target k):
    (∑x,p i x*R.rare k y x)=p i (R.supp k y hy)*(q k y/p k (R.supp k y hy)):=by
  simp [rare,hy,mul_ite]
theorem correct (hp:Positive p) (k:I) (y:Y):(∑x,p k x*R.piece k y x)=q k y:=by
  simp only [piece,mul_add,Finset.sum_add_distrib,R.typ_load]
  by_cases hy:y∈R.target k
  · simp only [rare,hy,not_true_eq_false,dite_false,mul_zero,Finset.sum_const_zero,zero_add,if_true]
    have hm:0<classMass p R.cls k k:=by linarith only [R.source_typ k]
    field_simp
  · rw [if_neg hy,add_zero,R.rare_load _ _ _ hy]
    field_simp [(hp _ _).ne']
theorem wrong (hp:Positive p) (hq:Positive q) (i k:I) (ne:i≠k) (y:Y):
    (∑x,p i x*R.piece k y x)≤(2*τ)*q i y:=by
  simp only [piece,mul_add,Finset.sum_add_distrib,R.typ_load]
  have τp:0<τ:=tolerance_pos _ _
  have py:=hq i y
  by_cases hy:y∈R.target k
  · simp only [rare,hy,not_true_eq_false,dite_false,mul_zero,Finset.sum_const_zero,zero_add,if_true]
    have h:=R.cross i k ne y hy
    have m:=R.source_typ k
    have mpos:0<classMass p R.cls k k:=by linarith
    rw [←mul_div_assoc];apply (div_le_iff₀ mpos).2
    nlinarith only [h,mul_nonneg (mul_nonneg τp.le py.le) (show 0≤2*classMass p R.cls k k-1 by linarith only [m])]
  · rw [if_neg hy,add_zero,R.rare_load _ _ _ hy,←mul_div_assoc]
    apply (div_le_iff₀ (hp _ _)).2
    have h:=(R.supply k y hy).choose_spec.2 i ne
    change q k y*p i (R.supp k y hy)≤τ*q i y*p k (R.supp k y hy) at h
    nlinarith only [h,mul_nonneg (mul_nonneg τp.le py.le) (hp k (R.supp k y hy)).le]
end TypeReserve
end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.TypeReserve.correct
#print axioms Release007.StrictRaw.FFHT.TypeReserve.wrong