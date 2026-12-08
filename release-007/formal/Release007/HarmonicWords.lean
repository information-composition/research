import Release007.FreeWords
import Release007.Resolvent

/-! # §5.2: a single resolvent ray separates all ordered relative words

This proves the implication (21) ⇒ (22) on each branch, including arbitrary
rectangular intertwiner, arbitrary vector, and finite noncommuting physical
operators. It does *not* assume that the branch intertwines generators.
-/
open scoped Matrix BigOperators Topology
noncomputable section
namespace Release007.Harmonic

variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {d : ℕ}

/-- The ray identity in (21), even only asymptotically eventually as a literal
equality at positive parameters, implies the exact scaled identity (22).
The separate target and source vectors also satisfy Lu=z (empty word). -/
theorem ordered_word_intertwining (ε : ℂ) (hε : ε ≠ 0) (T : J → Operator D)
    (S : J → Operator E) (γ : J → ℂ) (L : Matrix E D ℂ) (u : D → ℂ) (z : E → ℂ)
    (h : RayEq (freeMatrix (d := d) ε T) (freeMatrix (d := d) ε (fun j => γ j • S j))
      (liftMatrix L) (vacuum u) (vacuum z)) (s : List J) (hs : s.length ≤ d) :
    L *ᵥ (wordsMul T s *ᵥ u) = (s.map γ).prod • (wordsMul S s *ᵥ z) := by
  let w : Word J d := ⟨s,hs⟩
  let scaled := fun j => γ j • S j
  have topT : (fun b => ((freeMatrix ε T ^ s.length) *ᵥ vacuum u) (w,b)) =
      ε ^ s.length • (wordsMul T s *ᵥ u) := by
    funext b
    simpa only [w,if_true,Pi.smul_apply,smul_eq_mul] using freeMatrix_top ε T u s.length w le_rfl b
  have topS : (fun b => ((freeMatrix ε scaled ^ s.length) *ᵥ vacuum z) (w,b)) =
      ε ^ s.length • (wordsMul scaled s *ᵥ z) := by
    funext b
    simpa only [w,if_true,Pi.smul_apply,smul_eq_mul] using freeMatrix_top ε scaled z s.length w le_rfl b
  have both : ε ^ s.length • (L *ᵥ (wordsMul T s *ᵥ u)) =
      ε ^ s.length • (wordsMul scaled s *ᵥ z) := by
    funext a
    have q := congrFun (rayEq_powers h s.length) (w,a)
    rw [liftMatrix_apply,topT,Matrix.mulVec_smul] at q
    exact q.trans (congrFun topS a)
  have canceled := (smul_right_injective _ (pow_ne_zero _ hε)) both
  simpa only [scaled,wordsMul_scale,Matrix.smul_mulVec] using canceled

end Release007.Harmonic

