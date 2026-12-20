import CatalystSize.RawUnary

/-! # Strictly positive normalized comparison

The model and the statement of Addendum Theorem 1, with finite alphabets indexed by `Fin`
when asserting an exact cardinality. The quantum witness uses the paper's Choi convention.
-/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010

def PositiveNormalized {I X F : Type*} [Fintype X] [AddCommMonoid F] [One F] [LT F]
    (p : I → X → F) : Prop :=
  (∀ i x, 0 < p i x) ∧ ∀ i, ∑ x, p i x = 1

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

structure FaithfulQubitWitness {I X Y : Type*} [Fintype X] [Fintype Y]
    (p : I → X → ℝ) (q : I → Y → ℝ) where
  state : I → Qubit
  outcome : Y → X → Module.End ℂ Qubit
  state_pos : ∀ i, (state i).PosDef
  state_trace : ∀ i, (state i).trace = 1
  completely_positive : ∀ y x, (choi (outcome y x)).PosSemidef
  trace_preserving : ∀ x (S : Qubit), ∑ y, (outcome y x S).trace = S.trace
  product_return : ∀ i y, ∑ x, (p i x : ℂ) • outcome y x (state i) = (q i y : ℂ) • state i

structure ClassicalWitness {I X Y : Type*} [Fintype X] [Fintype Y]
    (Z : Type*) [Fintype Z] (p : I → X → ℝ) (q : I → Y → ℝ) where
  state : I → Z → ℝ
  outcome : Y → X → Matrix Z Z ℝ
  state_nonneg : ∀ i z, 0 ≤ state i z
  state_sum : ∀ i, ∑ z, state i z = 1
  outcome_nonneg : ∀ y x j k, 0 ≤ outcome y x j k
  column_stochastic : ∀ x k, ∑ y, ∑ j, outcome y x j k = 1
  product_return : ∀ i y, ∑ x, p i x • (outcome y x *ᵥ state i) = q i y • state i

def TernaryQubitUnbounded : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ (p : Fin (8 * m + 1) → Fin 3 → ℚ)
      (q : Fin (8 * m + 1) → Fin 2 → ℚ),
      PositiveNormalized p ∧ PositiveNormalized q ∧
      Nonempty (FaithfulQubitWitness (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ))) ∧
      (∀ n : ℕ, n ≤ m →
        IsEmpty (ClassicalWitness (Fin n) (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))) ∧
      Nonempty (ClassicalWitness (Fin (8 * m + 1))
        (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))

/-- One deterministic label per hypothesis gives the unrestricted upper bound `M ≤ |I|`. -/
def classicalTag {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {p : I → X → ℝ} {q : I → Y → ℝ} (hp : PositiveNormalized p)
    (hq : PositiveNormalized q) : ClassicalWitness I p q := by
  classical
  refine ⟨fun i => Pi.single i 1, fun y _ => Matrix.diagonal (fun i => q i y),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  · intro i
    simp [Pi.single_apply]
  · intro y x j k
    by_cases h : j = k <;> simp [h, (hq.1 k y).le]
  · intro x i
    simpa [Matrix.diagonal_apply] using hq.2 i
  · intro i y
    ext j
    by_cases h : j = i
    · subst j
      simp [← Finset.sum_mul, hp.2]
    · simp [h]

#print axioms classicalTag

end Release010
