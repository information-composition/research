import Release007.InductionFFHTCrossRate
import Release007.FFHTTypeConcentration
/-! Finite typical neighborhoods for the original physical rows (not auxiliary witnesses);
    combination with the exact finite filling and canonical unaggregation at each length. -/
noncomputable section
open scoped BigOperators
open Filter
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]

theorem typical_all (p:Table I X) (hp:Positive p) (np:Normalized p) {r:ℝ} (hr:0<r):
    ∀ᶠ n:ℕ in atTop,∀i,(1/2:ℝ)<∑t:TypeClass X n,if dist (empirical t) (p i)<r then classLaw p n i t else 0:=by
  apply Filter.eventually_all.mpr
  intro i
  have h:=eventually_typical (p i) (show p i∈faithfulSimplex X from ⟨⟨fun x=>(hp i x).le,np i⟩,hp i⟩) r hr
  filter_upwards [h] with n hn
  simpa only [typicalTypes,Finset.sum_filter,classLaw_row] using hn

theorem typical_power [Nonempty I] {p:Table I X} {q:Table I Y} (hp:Positive p) (hq:Positive q) (np:Normalized p) (nq:Normalized q)
    (W:TypicalWidth p q)
    (forward:∀ᶠ n:ℕ in atTop,∃B:TypeClass X n→TypeClass Y n→ℝ,Stochastic B ∧
      ∀i y,outsideLoad (classLaw p n) (W.cls n) B i y≤tolerance I (TypeClass Y n)*classLaw q n i y)
    (reverse:∀ᶠ n:ℕ in atTop,∀k y,y∉W.target n k→∃x,
      classLaw q n k y≤tolerance I (TypeClass Y n)*classLaw p n k x ∧
        ∀i,i≠k→classLaw q n k y*classLaw p n i x≤tolerance I (TypeClass Y n)*classLaw q n i y*classLaw p n k x):
    ∀ᶠ n:ℕ in atTop,Experiment.Markov ((⟨X,inferInstance,p⟩:Experiment I).power n)
      ((⟨Y,inferInstance,q⟩:Experiment I).power n):=by
  filter_upwards [typical_all p hp np W.rp,typical_all q hq nq W.rp,W.eventually_cross hp hq np,forward,reverse]
    with n px qy cross shed supply
  obtain ⟨B,st,load⟩:=shed
  exact power_of_type_reserve p q hp hq np nq n ⟨W.cls n,W.target n,B,st,
    fun i=>by rw [W.cls_typical];exact px i,fun i=>by rw [W.target_typical];exact qy i,cross,load,supply⟩

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.typical_all
#print axioms Release007.StrictRaw.FFHT.typical_power
