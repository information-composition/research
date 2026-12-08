import Release007.Diagonal
import Release007.ClassicalFace
import Release007.Mass

open scoped BigOperators ComplexOrder Matrix
noncomputable section
namespace Release007

/-- If every hypothesis uses precisely the same density matrix, trace each
Kraus branch. No commutativity or diagonal constraint on the channel is needed.
The physical conversion already exists with no helper. -/
theorem constant_state_conversion [Fintype X] [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {T : Operator D} {K : Kraus X Y V D}
    (hden : Density T) (hcap : TNI K) (hex : ProductReturn P Q (fun _ => T) K) :
    Substochastic (stateKernel T K) ∧ Converts P Q (stateKernel T K) :=
  ⟨stateKernel_substochastic hden hcap, fun i y => stateKernel_row (fun _ => hden) hex i y⟩

theorem one_hypothesis [Fintype X] [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table (Fin 1) X} {Q : Table (Fin 1) Y} {τ : Fin 1 → Operator D} {K : Kraus X Y V D}
    (hp : Positive P) (hden : ∀ i, Density (τ i)) (hcap : TNI K) (hex : ProductReturn P Q τ K) :
    FaithfulReplacement P Q := by
  have he : (fun _ : Fin 1 => τ 0) = τ := funext fun i => congrArg τ (Subsingleton.elim 0 i)
  have h := constant_state_conversion (hden 0) hcap (show ProductReturn P Q (fun _ => τ 0) K from he.symm ▸ hex)
  exact ordinary_to_faithful hp h.1 h.2

/-- Whole conclusion of Theorem 2 on diagonal inputs, *including* the separate
common-support upgrade. Different support relations need not survive that upgrade. -/
theorem theorem2_diagonal {k m n d r : ℕ} (hk : 0 < k) (hd : 0 < d)
    {P : Table (Fin k) (Fin m)} {Q : Table (Fin k) (Fin n)} {R : Table (Fin k) (Fin d)}
    {K : Kraus (Fin m) (Fin n) (Fin r) (Fin d)} (hP : Positive P)
    (hnP : Normalized P) (hnQ : Normalized Q) (hden : ∀ i, Density (diagState (R i)))
    (hcap : TP K) (hex : ProductReturn P Q (fun i => diagState (R i)) K) :
    (∃ a : ℕ, 0 < a ∧ ∃ (R' : Table (Fin k) (Fin a))
      (C : (Fin m × Fin a) → (Fin n × Fin a) → ℝ),
      ClassicalWitness P Q R' C ∧ Stochastic C ∧
      classicalNerve R' = quantumNerve (fun i => diagState (R i)) ∧
      samePreorder (fun i => diagState (R i)) R') ∧
    ((∃ u : Fin d → ℂ, u ≠ 0 ∧ ∀ i, u ∈ operatorSupport (diagState (R i))) →
      FaithfulReplacement P Q) := by
  classical
  obtain ⟨hc,hs,hn,hpre⟩ := theorem2_diagonal_support hden hcap hex
  refine ⟨⟨d,hd,R,readout K,hc,hs,hn,hpre⟩,?_⟩
  rintro ⟨u,hu,huS⟩
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hf : (Finset.univ : Finset (Fin k)) ∈ quantumNerve (fun i => diagState (R i)) :=
    ⟨Finset.univ_nonempty,u,hu,fun i _ => huS i⟩
  rw [← hn] at hf
  obtain ⟨a,ha⟩ := hf.2
  exact common_face_faithful hP hc hs (fun i => (hnP i).trans (hnQ i).symm)
    ⟨a,fun i => ha i (Finset.mem_univ _)⟩

end Release007
