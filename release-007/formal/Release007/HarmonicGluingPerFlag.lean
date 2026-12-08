import Release007.HarmonicGluingBulk
/-! # Graded physical moments factor exactly through a common original-flag table
The formula handles empty source/target occurrences, repeated flag grades, all real
orders, and the normalized physical denominator, not just formal scalar profiles. -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C F X Y G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype F] [Nonempty F]
    [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def gradeMoment (p:Table I X) (a:X→G) (t:G) (α:I→ℝ):ℝ:=
  ∑x,if a x=t then Real.exp (score α p x) else 0

theorem sector_atom_score (B:RawFlagTable I C) (p:Table I X) (hp:Positive p) (a:X→G) (d:C→G) (t:G)
    (β:I→ℝ) (z:Occ a (flagGrades d B.label) t):
    score β (B.sector p a d t) z=score β p z.val.1+score β (B.row z.val.2.1) z.val.2.2:=by
  simp only [score,sector,sectorTable,flagRows,Real.log_mul (hp _ _).ne' (B.pos _ _ _).ne',mul_add,Finset.sum_add_distrib]

theorem sector_moment (B:RawFlagTable I C) (p:Table I X) (hp:Positive p) (a:X→G) (d:C→G) (t:G) (α:I→ℝ):
    Analytic.moment (B.sector p a d t) α=∑c,gradeMoment p a (t-d c) α*Analytic.moment (B.row c) α:=by
  classical
  change (∑z,Real.exp (score α (B.sector p a d t) z))=_
  simp_rw [sector_atom_score B p hp a d t,Real.exp_add]
  rw [occ_sum_flag (V:=fun (x:X) (f:Sigma B.label)=>Real.exp (score α p x)*Real.exp (score α (B.row f.1) f.2)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro c _
  change (∑v,∑x,if a x=t-d c then Real.exp (score α p x)*Real.exp (score α (B.row c) v) else 0)=
    (∑x,if a x=t-d c then Real.exp (score α p x) else 0)*∑v,Real.exp (score α (B.row c) v)
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro x _
  by_cases hx:a x=t-d c <;> simp only [hx,if_true,if_false,Finset.mul_sum,Finset.sum_const_zero,zero_mul]

theorem sector_ratio (B N:RawFlagTable I C) (S:Table I F) (hs:Positive S) (p:Table I X) (hp:Positive p)
    (a:X→G) (d:C→G) (t:G) (α:I→ℝ):
    Analytic.moment ((correctedBulk B N S hs).sector p a d t) α / Analytic.moment (commonSpectator S) α =
      ∑c,gradeMoment p a (t-d c) α*(Analytic.moment (B.row c) α*(Analytic.moment (N.row c) α/Analytic.moment S α)):=by
  rw [sector_moment _ p hp,Finset.sum_div]
  apply Finset.sum_congr rfl;intro c _
  rw [mul_div_assoc,correctedBulk_ratio]

theorem sector_gap_ratio (B N:RawFlagTable I C) (S:Table I F) (hs:Positive S) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G) (d:C→G) (t:G) (α:I→ℝ):
    (Analytic.moment ((correctedBulk B N S hs).sector p a d t) α-Analytic.moment ((correctedBulk B N S hs).sector q b d t) α) /
      Analytic.moment (commonSpectator S) α=∑c,(gradeMoment p a (t-d c) α-gradeMoment q b (t-d c) α)*
       (Analytic.moment (B.row c) α*(Analytic.moment (N.row c) α/Analytic.moment S α)):=by
  rw [sub_div,sector_ratio B N S hs p hp,sector_ratio B N S hs q hq,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro c _;ring

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.sector_gap_ratio
