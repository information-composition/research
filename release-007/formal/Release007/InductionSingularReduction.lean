import Release007.InductionFaceChannel
import Release007.InductionFaceReduction
import Release007.ClassicalFace

/-! Complete formal reduction of the paper's **Theorem 2 to Theorem 1**.
This implication is unconditional as an implication: the machinery in §8.2 has
no extra mathematical hypotheses or supplied facewise witnesses. It does NOT prove
Theorem 1, and consequently does not yet give a closed proof of Theorem 2. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators

/-- The full noncommutative singular-support result follows from the stated
arbitrary-finite-dimension faithful theorem. -/
theorem theorem2_of_theorem1 : Theorem1Statement → Theorem2Statement := by
  intro h1 k m n d r hk hm hn hd P Q τ K hp hq hnp hnq hτ htp hret
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  apply theorem2_of_facewise_faithful P Q τ hτ hnp hnq
  intro L hL
  obtain ⟨j,hj⟩ := hL.1
  let I := {i // i ∈ L}
  haveI : Nonempty I := ⟨⟨j,hj⟩⟩
  obtain ⟨f,hf,σ,T,hσ,hpd,hT,hex⟩ := faithful_quantum_face P Q τ K hp hnp hnq hτ htp hret L hL
  let e := (Fintype.equivFin I).symm
  let p : Table (Fin (Fintype.card I)) (Fin m) := fun a => P (e a)
  let q : Table (Fin (Fintype.card I)) (Fin n) := fun a => Q (e a)
  have hr := h1 (Fintype.card I) m n f r Fintype.card_pos hm hn hf p q (fun a => σ (e a)) T
    (fun a => hp (e a)) (fun a => hq (e a)) (fun a => hσ (e a)) (fun a => hpd (e a))
    (tp_tni hT) (fun a => hex (e a))
  obtain ⟨a,ha,R,C,hw,hrp,_⟩ := hr
  haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let R' := fun i : I => R (e.symm i)
  have hw' : ClassicalWitness (fun i : I => P i) (fun i : I => Q i) R' C := by
    refine ⟨fun i => hw.nonneg (e.symm i),fun i => hw.normalized (e.symm i),hw.capacity,?_⟩
    intro i y
    simpa only [product,p,q,Equiv.apply_symm_apply,R'] using hw.exactReturn (e.symm i) y
  exact faithfulReplacement_of_witness (fun i => hp i) hw' (fun i => hrp (e.symm i))

end Release007.Induction
#print axioms Release007.Induction.theorem2_of_theorem1