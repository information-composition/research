import Release007.InductionPhysicalClosure
import Release007.InductionFFHTLargeSample

/-! # Release 007: both unconditional headline theorems

Unrestricted finite hidden-state/observation and quantum-helper dimensions.
The physical experiments have strictly positive entries. The second result allows
singular helper states and returns a classical helper with the same support
nerve and inclusion preorder. These are exact catalytic transformations,
not size-, efficiency- or computational-complexity equivalences. -/
namespace Release007

theorem positive_quantum_catalysis : Theorem1Statement ∧ Theorem2Statement:=by
  apply Graded.both_of_ffht
  intro n hn
  letI : NeZero n:=⟨by omega⟩
  exact StrictRaw.FFHT.finite_large_sample (Fin n)

theorem faithful_quantum_catalysis : Theorem1Statement:=positive_quantum_catalysis.1

theorem singular_quantum_catalysis : Theorem2Statement:=positive_quantum_catalysis.2

end Release007
#print axioms Release007.positive_quantum_catalysis
#print axioms Release007.faithful_quantum_catalysis
#print axioms Release007.singular_quantum_catalysis
