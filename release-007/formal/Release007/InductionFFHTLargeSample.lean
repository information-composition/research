import Release007.InductionFFHTReserveAssembly
import Release007.FFHTShedding
import Release007.FFHTSupply
/-! The positive finite strictly separated antecedent of the classical FFHT
large-sample theorem, proved without an external comparison axiom.
Every sufficiently large tensor power admits an exact common stochastic map. -/
noncomputable section
open Filter
namespace Release007.StrictRaw.FFHT

theorem finite_large_sample (I:Type) [Fintype I] [DecidableEq I] [Nonempty I]:
    LargeSampleComparison I:=by
  classical
  intro X Y fx fy nx ny p q hp hq np nq tests
  obtain ⟨W⟩:=choose_width p q hq nq tests.entropy
  apply typical_power hp hq np nq W
  · filter_upwards [eventually_shed p q hp hq np nq tests W.r W.rp] with n shed
    exact shed (W.cls n) (fun t h=>(W.classify_none _).1 h)
  · filter_upwards [eventually_supply p q hp hq np nq tests W.r W.rp] with n sup
    exact fun i y out=>sup i y (le_of_not_gt (fun near=>out (W.mem_target.mpr near)))

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.finite_large_sample
