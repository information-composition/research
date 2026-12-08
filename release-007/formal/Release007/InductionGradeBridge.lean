import Release007.InductionGraded
import Release007.InductionSingularReduction
import Release007.ClassicalFace

/-! §8.1: the paper's faithful theorem is an actual specialization of the
fully specified heterogeneous selected-grade theorem at rank zero. No additional
lift to a global common converter, positivity, or normalization is assumed. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped ComplexOrder BigOperators Pointwise

variable {I X Y D J F : Type*}

/-- Every grade in the rank-zero lattice is the same, so **all** physical/flag
pairs participate. In particular a new padded helper may have arbitrary labels. -/
def allPairs {X F : Type*} (a : X → Lattice 0) (g : F → Lattice 0) (t : Lattice 0) :
    Occ a g t ≃ X × F where
  toFun := Subtype.val
  invFun z := ⟨z,Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def oneFlagPairs {X : Type*} (a : X → Lattice 0) (g : Fin 1 → Lattice 0) (t : Lattice 0) :
    Occ a g t ≃ X where
  toFun z := z.1.1
  invFun x := ⟨(x,0),Subsingleton.elim _ _⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl

private def singletonFlags {I : Type*} {d : ℕ} (hd : 0 < d) (τ : I → Operator (Fin d))
    (hτ : ∀ i, Density (τ i)) (hpd : ∀ i, (τ i).PosDef) : Flags I (Lattice 0) where
  count := 1
  dim _ := d
  dim_pos _ := hd
  grade _ := 0
  block i _ := τ i
  faithful i _ := hpd i
  normalized i := by simp [(hτ i).2]

private theorem zero_quantum_sector {k m n d r : ℕ} (hd : 0 < d)
    (P : Table (Fin k) (Fin m)) (Q : Table (Fin k) (Fin n)) (τ : Fin k → Operator (Fin d))
    (K : Kraus (Fin m) (Fin n) (Fin r) (Fin d))
    (hτ : ∀ i, Density (τ i)) (hpd : ∀ i, (τ i).PosDef) (hcap : TNI K)
    (hex : ProductReturn P Q τ K) (t : Lattice 0) :
    quantumSector P Q (fun _ => 0) (fun _ => 0) (singletonFlags hd τ hτ hpd) t := by
  let H := singletonFlags hd τ hτ hpd
  let eX := oneFlagPairs (fun _ : Fin m => 0) H.grade t
  let eY := oneFlagPairs (fun _ : Fin n => 0) H.grade t
  refine ⟨r,fun z w j => K z.1.1 w.1.1 j,?_,?_⟩
  · intro z
    have he := eY.sum_comp (fun y => ∑ j,(K z.1.1 y j)ᴴ * K z.1.1 y j)
    change (1-(∑ w, ∑ j,(K z.1.1 (eY w) j)ᴴ*K z.1.1 (eY w) j)).PosSemidef
    rw [he]
    exact hcap _
  · intro i w
    exact (eX.sum_comp (fun x => ∑ j, (P i x:ℂ) • (K x w.1.1 j*τ i*(K x w.1.1 j)ᴴ))).trans
      (hex i w.1.1)

/-- Entire selected-grade theorem at every positive finite hypothesis count
formally implies the paper's full faithful conclusion. -/
theorem theorem1_of_selected (hs : ∀ k, 0 < k → SelectedGradeStatement k) : Theorem1Statement := by
  intro k m n d r hk hm hn hd P Q τ K hp hq hτ hpd hcap hex
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨B,_,u,_,_,a,ha,g,R,hR,hnR,_,_,hsec⟩ := hs k hk 0 m n hm hn P Q
    (fun _ => 0) (fun _ => 0) (singletonFlags hd τ hτ hpd) Set.univ hp hq
    (fun t _ => zero_quantum_sector hd P Q τ K hτ hpd hcap hex t)
  haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  obtain ⟨C,hsC,heC⟩ := hsec (0 : Lattice 0) (fun _ _ => Set.mem_univ _)
  let eX := (allPairs (fun _ : Fin m => 0) g 0).symm
  let eY := (allPairs (fun _ : Fin n => 0) g 0).symm
  let C' : (Fin m × Fin a) → (Fin n × Fin a) → ℝ := fun z w => C (eX z) (eY w)
  have hw : ClassicalWitness P Q R C' := by
    refine ⟨fun i z => (hR i z).le,hnR,⟨fun z w => hsC.1 _ _,fun z => ?_⟩,fun i w => ?_⟩
    · exact (eY.sum_comp (C (eX z))).le.trans (hsC.2 (eX z))
    · exact (eX.sum_comp (fun z => P i z.1.1 * R i z.1.2 * C z (eY w))).trans (heC i (eY w))
  exact faithfulReplacement_of_witness hp hw hR

/-- Both main paper statements reduce to the exact selected-grade predicate. -/
theorem both_of_selected (hs : ∀ k, 0 < k → SelectedGradeStatement k) :
    Theorem1Statement ∧ Theorem2Statement :=
  ⟨theorem1_of_selected hs,Induction.theorem2_of_theorem1 (theorem1_of_selected hs)⟩

end Release007.Graded
#print axioms Release007.Graded.both_of_selected