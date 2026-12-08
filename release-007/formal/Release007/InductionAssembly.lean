import Release007.InductionGlue

/-! §8.2: the actual quantum-support nerve and inclusion preorder follow from
the face-wise faithful classical comparison data, not just their sizes. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators

variable {I D A : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Restrict the universe to nonzero vectors; every subspace contains zero but zero is
not allowed to witness a face. -/
def nzSupports (τ : I → Operator D) (i : I) : Set {v : D → ℂ // v ≠ 0} :=
  {v | v.1 ∈ operatorSupport (τ i)}

theorem operatorSupport_ne_bot {Z : Operator D} (h : Density Z) : operatorSupport Z ≠ ⊥ := by
  intro h0
  change LinearMap.range (Matrix.toLin' Z) = ⊥ at h0
  have hz : Matrix.toLin' Z = 0 := LinearMap.range_eq_bot.mp h0
  have hz' : Z = 0 := Matrix.toLin'.injective (by simpa using hz)
  simpa [hz'] using h.2

theorem nzSupports_nonempty (τ : I → Operator D) (h : ∀ i, Density (τ i)) :
    ∀ i, (nzSupports τ i).Nonempty := by
  intro i
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (operatorSupport_ne_bot (h i))
  exact ⟨⟨v,hn⟩,hv⟩

theorem nzSupports_nerve (τ : I → Operator D) (L : Finset I) :
    face (nzSupports τ) L ↔ L ∈ quantumNerve τ := by
  constructor
  · rintro ⟨hl,⟨v,hv⟩,h⟩
    exact ⟨hl,v,hv,h⟩
  · rintro ⟨hl,v,hv,h⟩
    exact ⟨hl,⟨v,hv⟩,h⟩

theorem nzSupports_le_iff (τ : I → Operator D) (i j : I) :
    nzSupports τ i ⊆ nzSupports τ j ↔ operatorSupport (τ i) ≤ operatorSupport (τ j) := by
  constructor
  · intro h v hv
    by_cases hz : v = 0
    · simpa [hz] using (operatorSupport (τ j)).zero_mem
    · exact @h ⟨v,hz⟩ hv
  · intro h v hv
    exact h hv

theorem tagged_quantum_support_exact (τ : I → Operator D) (h : ∀ i, Density (τ i))
    (R : Table I A) (tag : A → Finset I)
    (hta : ∀ a, chosenTag (nzSupports τ) (tag a))
    (hsur : ∀ U, chosenTag (nzSupports τ) U → ∃ a, tag a = U)
    (hpos : ∀ i a, 0 < R i a ↔ i ∈ tag a) :
    classicalNerve R = quantumNerve τ ∧ samePreorder τ R := by
  obtain ⟨hN,hP⟩ := tagged_support_exact (nzSupports τ) (nzSupports_nonempty τ h) R tag hta hsur hpos
  exact ⟨Set.ext fun L => (hN L).trans (nzSupports_nerve τ L),
    fun i j => (nzSupports_le_iff τ i j).symm.trans (hP i j)⟩

/-- End-to-end reconstruction in the quantum model, *conditional on the faithful classical
witnesses on the chosen faces*. All states (including inactive zero rows), product
equations, normalizations, actual stochastic capacity, nerve, and preorder are included. -/
theorem glued_quantum_replacement {X Y T : Type*} {F : T → Type*} [Fintype X] [Fintype Y]
    [DecidableEq T] [Fintype T] [∀ t, Fintype (F t)] [∀ t, Nonempty (F t)]
    (τ : I → Operator D) (h : ∀ i, Density (τ i)) (P : Table I X) (Q : Table I Y)
    (m : T → Finset I) (hta : ∀ t, chosenTag (nzSupports τ) (m t))
    (hsur : ∀ U, chosenTag (nzSupports τ) U → ∃ t, m t = U)
    (R : ∀ t, Table {i // i ∈ m t} (F t)) (K : ∀ t, (X × F t) → (Y × F t) → ℝ)
    (hp : ∀ t, Positive (R t)) (hs : ∀ t, Stochastic (K t))
    (hl : ∀ t, ClassicalWitness (fun i : {i // i ∈ m t} => P i)
                (fun i : {i // i ∈ m t} => Q i) (R t) (K t)) :
    ClassicalWitness P Q (taggedRow m R) (taggedKernel K) ∧
      Stochastic (taggedKernel K) ∧ classicalNerve (taggedRow m R) = quantumNerve τ ∧
        samePreorder τ (taggedRow m R) := by
  classical
  have hc (i : I) : ∃ t, i ∈ m t := by
    obtain ⟨t,ht⟩ := hsur (upTag (nzSupports τ) i) (Or.inr ⟨i,rfl⟩)
    exact ⟨t,ht ▸ ((mem_upTag ..).mpr Set.Subset.rfl)⟩
  obtain ⟨hw,hsto,hpos⟩ := glue_classical_witness m R K P Q hc hp hs hl
  refine ⟨hw,hsto,tagged_quantum_support_exact τ h (taggedRow m R) (fun z => m z.1)
    (fun z => hta z.1) ?_ hpos⟩
  intro U hU
  obtain ⟨t,ht⟩ := hsur U hU
  exact ⟨⟨t,Classical.choice (inferInstance : Nonempty (F t))⟩,ht⟩

end Release007.Induction
#print axioms Release007.Induction.glued_quantum_replacement
