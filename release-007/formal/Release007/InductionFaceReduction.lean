import Release007.InductionAssembly

/-! §8.2 (formal conclusion): an existential positive replacement on each chosen
nonempty face already implies the paper's entire singular conclusion, with a
single Fin-indexed helper, stochastic converter, exact quantum nerve and preorder.
No global consistency of the per-face witnesses is assumed. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators

variable {I X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

private def redRow (e : B ≃ A) (R : Table I A) : Table I B := fun i b => R i (e b)
private def redKernel (e : B ≃ A) (K : X × A → Y × A → ℝ) : X × B → Y × B → ℝ :=
  fun z w => K (z.1,e z.2) (w.1,e w.2)

private theorem reindexed_witness (P : Table I X) (Q : Table I Y) (e : B ≃ A)
    (R : Table I A) (K : X × A → Y × A → ℝ) (hw : ClassicalWitness P Q R K)
    (hs : Stochastic K) :
    ClassicalWitness P Q (redRow e R) (redKernel e K) ∧ Stochastic (redKernel e K) := by
  let ex := (Equiv.refl X).prodCongr e
  let ey := (Equiv.refl Y).prodCongr e
  have hsto : Stochastic (redKernel e K) := by
    refine ⟨fun z w => hs.1 (ex z) (ey w), fun z => ?_⟩
    exact (ey.sum_comp (fun w => K (ex z) w)).trans (hs.2 (ex z))
  refine ⟨⟨fun i b => hw.nonneg i (e b),fun i => ?_,sto_substo hsto,fun i w => ?_⟩,hsto⟩
  · exact (e.sum_comp (R i)).trans (hw.normalized i)
  · exact (ex.sum_comp (fun z => product P R i z * K z (ey w))).trans (hw.exactReturn i (ey w))

/-- A faithful positive replacement for the full restriction to the universal face
also compares the underlying hypothesis type itself (no reindexing of experiments). -/
private theorem replace_of_univ [Fintype I] [DecidableEq I]
    (P : Table I X) (Q : Table I Y)
    (h : FaithfulReplacement (fun i : {i : I // i ∈ (Finset.univ : Finset I)} => P i)
                             (fun i : {i : I // i ∈ (Finset.univ : Finset I)} => Q i)) :
    FaithfulReplacement P Q := by
  rcases h with ⟨a,ha,R,K,hw,hp,hs⟩
  let κ := fun i : I => (⟨i,Finset.mem_univ _⟩ : {i // i ∈ (Finset.univ : Finset I)})
  exact ⟨a, ha,fun i => R (κ i), K,⟨fun i => hw.nonneg (κ i),fun i => hw.normalized (κ i),
    hw.capacity,fun i => hw.exactReturn (κ i)⟩, fun i => hp (κ i),fun he => hs fun i => he i⟩

variable {D : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D]

/-- Once a faithful classical comparison is available for every face carrying a
common nonzero quantum direction, the singular global conclusion follows. This is
a conditional reduction, not an assertion that these local comparisons exist. -/
theorem theorem2_of_facewise_faithful (P : Table I X) (Q : Table I Y) (τ : I → Operator D)
    (hτ : ∀ i, Density (τ i)) (hP : Normalized P) (hQ : Normalized Q)
    (hf : ∀ L ∈ quantumNerve τ, FaithfulReplacement (fun i : {i // i ∈ L} => P i)
          (fun i : {i // i ∈ L} => Q i)) :
    (∃ a : ℕ, 0 < a ∧ ∃ (R : Table I (Fin a)) (C : (X × Fin a) → (Y × Fin a) → ℝ),
        ClassicalWitness P Q R C ∧ Stochastic C ∧ classicalNerve R = quantumNerve τ ∧
        samePreorder τ R) ∧
      ((∃ u : D → ℂ, u ≠ 0 ∧ ∀ i, u ∈ operatorSupport (τ i)) → FaithfulReplacement P Q) := by
  classical
  let T := {L : Finset I // chosenTag (nzSupports τ) L}
  let m : T → Finset I := Subtype.val
  have ht (t : T) : m t ∈ quantumNerve τ :=
    (nzSupports_nerve τ _).mp (chosen_face _ (nzSupports_nonempty τ hτ) t.property)
  have hfaces (t : T) := hf (m t) (ht t)
  choose a ha R K hw hp hs using hfaces
  let F := fun t : T => Fin (a t)
  haveI : ∀ t, Nonempty (F t) := fun t => ⟨⟨0,ha t⟩⟩
  haveI : Nonempty T := ⟨⟨upTag (nzSupports τ) (Classical.arbitrary I),Or.inr ⟨_,rfl⟩⟩⟩
  haveI : Nonempty (Sigma F) := ⟨⟨Classical.arbitrary T, Classical.arbitrary (F _)⟩⟩
  have hsto (t : T) := hs t (fun i => (hP i).trans (hQ i).symm)
  obtain ⟨hglob,hst,hner,hpre⟩ := glued_quantum_replacement (F:=F) τ hτ P Q m
    (fun t => t.property) (fun U hU => ⟨⟨U,hU⟩,rfl⟩) R K hp hsto hw
  let e := (Fintype.equivFin (Sigma F)).symm
  let R' := taggedRow m R
  let K' := taggedKernel K
  obtain ⟨hwr,hsr⟩ := reindexed_witness P Q e R' K' hglob hst
  refine ⟨⟨_,Fintype.card_pos,_,_,hwr,hsr,?_,?_⟩,?_⟩
  · rw [← hner]
    ext L
    constructor
    · rintro ⟨hL,b,h⟩
      exact ⟨hL,e b,h⟩
    · rintro ⟨hL,a',h⟩
      exact ⟨hL,e.symm a',fun i hi => by simpa [redRow] using h i hi⟩
  · intro i j
    rw [hpre i j]
    refine ⟨fun h b => h (e b),fun h a' => ?_⟩
    simpa [redRow] using h (e.symm a')
  · rintro ⟨u,hu,hall⟩
    exact replace_of_univ P Q (hf Finset.univ ⟨Finset.univ_nonempty,u,hu,fun i _ => hall i⟩)

end Release007.Induction

#print axioms Release007.Induction.theorem2_of_facewise_faithful