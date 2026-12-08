import Release007.InductionFFHTNormalization
import Release007.InductionFFHTRowShape
/-! Exact, common, stochastic finite filling for any number of hidden states.
All per-coefficient thresholds are explicit and valid at the given n. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [Nonempty I] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
theorem finite_filling (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (np:Normalized p) (nq:Normalized q)
    (R:TypeReserve p q):∃K:X→Y→ℝ,Stochastic K ∧ Converts p q K:=by
  classical
  obtain ⟨K,adm,hK⟩:=exact_admitted p q R.cls (fun g=>by
    let w(i:I)(y:Y):ℝ:=if g (i,y)=true then 3/2 else 1/2
    have lo(i:I)(y:Y):1/2≤w i y:=by unfold w;split_ifs<;>norm_num
    have hi(i:I)(y:Y):w i y≤2:=by unfold w;split_ifs<;>norm_num
    refine ⟨R.candidate w,R.admissible hp hq np nq lo hi,?_⟩
    intro i y
    obtain ⟨l,r⟩:=R.candidate_bounds hp hq np (fun i y=>le_trans (by norm_num) (lo i y)) hi i y
    constructor
    · intro b;dsimp only [w] at l;rw [if_pos b] at l;linarith only [l,(hq i y).le]
    · intro b;dsimp only [w] at r;rw [if_neg (by rw [b];decide)] at r;linarith only [r,(hq i y).le])
  exact ⟨K,stochastic_of_admitted p q R.cls hp np nq R.source_typ K adm hK,hK⟩
end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.finite_filling