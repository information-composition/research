import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! A two-family packing inequality in column coordinates. -/

noncomputable section
namespace ReleaseOne

open scoped InnerProductSpace BigOperators

variable {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype A] [Fintype B]

/-- The trace of the sum of outer products of these columns. -/
def energy (k : B → E) : ℝ := ∑ b, ‖k b‖ ^ 2

/-- The common positive operator dominates this family in every direction. -/
def Dominates (k : B → E) (c : A → E) : Prop :=
  ∀ x : E, ∑ a, ‖⟪x, c a⟫_ℂ‖ ^ 2 ≤ ∑ b, ‖⟪x, k b⟫_ℂ‖ ^ 2

private theorem project_dom {k : B → E} {c : A → E} (h : Dominates k c)
    (P : Submodule ℂ E) :
    Dominates (fun b => P.starProjection (k b)) (fun a => P.starProjection (c a)) := by
  intro x
  simpa only [← P.inner_starProjection_left_eq_right] using h (P.starProjection x)

theorem energy_le {k : B → E} {c : A → E} (h : Dominates k c) :
    energy c ≤ energy k := by
  let e := stdOrthonormalBasis ℂ E
  unfold energy
  simp_rw [← e.sum_sq_norm_inner_right]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset _))
      (f := fun b j => ‖⟪e j, k b⟫_ℂ‖ ^ 2)]
  exact Finset.sum_le_sum (fun j _ => h (e j))

private theorem split_energy (P : Submodule ℂ E) (k : B → E) :
    energy (fun b => P.starProjection (k b)) + energy (fun b => Pᗮ.starProjection (k b)) =
      energy k := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have ho := P.inner_right_of_mem_orthogonal (P.starProjection_apply_mem (k b))
    (Pᗮ.starProjection_apply_mem (k b))
  simpa [Submodule.starProjection_orthogonal_val, pow_two] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho).symm

omit [FiniteDimensional ℂ E] in
private theorem pair_le (c d : A → E) :
    ∑ a, ‖⟪c a, d a⟫_ℂ‖ ≤ (energy c + energy d) / 2 := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro a _
  have h := norm_inner_le_norm (𝕜 := ℂ) (c a) (d a)
  nlinarith [sq_nonneg (‖c a‖ - ‖d a‖)]

/-- If cross-message column spaces are orthogonal and both families have a common
positive upper bound, their total paired-column weight is at most its trace. -/
theorem column_packing (m : ℕ) (c d : Fin m → A → E) (k : B → E)
    (hc : ∀ i, Dominates k (c i)) (hd : ∀ i, Dominates k (d i))
    (cross : ∀ i j, i ≠ j → ∀ a b, ⟪c i a, d j b⟫_ℂ = 0) :
    ∑ i, ∑ a, ‖⟪c i a, d i a⟫_ℂ‖ ≤ energy k := by
  classical
  induction m generalizing k with
  | zero => simpa [energy] using (Finset.sum_nonneg
      (s := (Finset.univ : Finset B)) (fun b _ => sq_nonneg ‖k b‖))
  | succ m ih =>
    let P := Submodule.span ℂ (Set.range (c 0))
    let Q := Pᗮ
    have hC (a : A) : P.starProjection (c 0 a) = c 0 a :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨a, rfl⟩)
    have hD (j : Fin m) (b : A) : Q.starProjection (d j.succ b) = d j.succ b := by
      apply Submodule.starProjection_eq_self_iff.mpr
      apply (P.mem_orthogonal _).mpr
      have hle : P ≤ (ℂ ∙ d j.succ b)ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨a, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
          (cross 0 j.succ (Fin.succ_ne_zero j).symm a b)
      intro v hv
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hv)
    have hfirstPair (a : A) :
        ⟪P.starProjection (c 0 a), P.starProjection (d 0 a)⟫_ℂ = ⟪c 0 a, d 0 a⟫_ℂ := by
      rw [hC, ← P.inner_starProjection_left_eq_right, hC]
    have hfirst := pair_le (fun a => P.starProjection (c 0 a))
      (fun a => P.starProjection (d 0 a))
    simp_rw [hfirstPair] at hfirst
    have hfirstBound : ∑ a, ‖⟪c 0 a, d 0 a⟫_ℂ‖ ≤ energy (fun b => P.starProjection (k b)) := by
      linarith [energy_le (project_dom (hc 0) P), energy_le (project_dom (hd 0) P)]
    have htailPair (i j : Fin m) (a b : A) :
        ⟪Q.starProjection (c i.succ a), Q.starProjection (d j.succ b)⟫_ℂ =
          ⟪c i.succ a, d j.succ b⟫_ℂ := by
      rw [hD, Q.inner_starProjection_left_eq_right, hD]
    have htail := ih (fun i a => Q.starProjection (c i.succ a))
      (fun i a => Q.starProjection (d i.succ a)) (fun b => Q.starProjection (k b))
      (fun i => project_dom (hc i.succ) Q) (fun i => project_dom (hd i.succ) Q)
      (fun i j hij a b => (htailPair i j a b).trans
        (cross i.succ j.succ (fun he => hij (Fin.succ_injective _ he)) a b))
    simp_rw [htailPair] at htail
    rw [Fin.sum_univ_succ, ← split_energy P k]
    exact add_le_add hfirstBound htail

end ReleaseOne
