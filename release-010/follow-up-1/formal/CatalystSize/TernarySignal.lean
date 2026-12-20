import CatalystSize.TernaryPencil
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The nonquadratic signal of Addendum Theorem 1, §3 -/

open Polynomial

noncomputable section
namespace Release010.Ternary

/-- A quadratic in the two actual input controls, including their mixed term. -/
def quadratic (a b c d e f t : ℝ) : ℝ :=
  a + b * t + c * control t + d * t ^ 2 + e * (t * control t) + f * control t ^ 2

private def cleared (a b c d e f : ℝ) : ℝ[X] :=
  (X ^ 5 + X ^ 3) -
    (C a * (X ^ 4 + 2 * X ^ 2 + 1) + C b * (X ^ 5 + 2 * X ^ 3 + X) +
      C c * (X ^ 6 + X ^ 4) + C d * (X ^ 6 + 2 * X ^ 4 + X ^ 2) +
      C e * (X ^ 7 + X ^ 5) + C f * X ^ 8)

private theorem cleared_eval (a b c d e f t : ℝ) :
    (cleared a b c d e f).eval t = (1 + t ^ 2) ^ 2 * (signal t - quadratic a b c d e f t) := by
  simp [cleared, quadratic, signal, control]
  field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
  ring

private theorem cleared_degree (a b c d e f : ℝ) : (cleared a b c d e f).natDegree ≤ 8 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hne (n : ℕ) (hn : n ≤ 8) : j ≠ n := by omega
  simp [cleared, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one,
    show (2 : ℝ[X]) = C (2 : ℝ) by norm_num [C_ofNat],
    hne 0 (by decide), Ne.symm (hne 1 (by decide)), hne 2 (by decide), hne 3 (by decide),
    hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide)]

/-- The coefficient of `X³` minus twice that of `X` is one for the cleared residual.
This coefficient functional annihilates every cleared quadratic. -/
private theorem cleared_ne (a b c d e f : ℝ) : cleared a b c d e f ≠ 0 := by
  have h : (cleared a b c d e f).coeff 3 - 2 * (cleared a b c d e f).coeff 1 = 1 := by
    norm_num [cleared, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one,
      show (2 : ℝ[X]) = C (2 : ℝ) by norm_num [C_ofNat]]
    ring
  intro hz
  simp [hz] at h

/-- No quadratic in `(t,c(t))` agrees with `h` at nine distinct real nodes. -/
theorem signal_not_quadratic (U : Finset ℝ) (hU : 9 ≤ U.card) (a b c d e f : ℝ) :
    ∃ t ∈ U, signal t ≠ quadratic a b c d e f t := by
  by_contra! hn
  have hroots : U.val ⊆ (cleared a b c d e f).roots := by
    intro t ht
    apply (mem_roots (cleared_ne a b c d e f)).mpr
    show (cleared a b c d e f).eval t = 0
    rw [cleared_eval, hn t (Finset.mem_def.mpr ht), sub_self, mul_zero]
  have hcard := (card_le_degree_of_subset_roots hroots).trans (cleared_degree a b c d e f)
  omega

private def quadBasis (t : ℝ) : Fin 6 → ℝ :=
  ![1, t, control t, t ^ 2, t * control t, control t ^ 2]

private def quadEvaluation {J : Type*} (t : J → ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun a j := ∑ i, a i * quadBasis (t j) i
  map_add' a b := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' b a := by ext j; simp [mul_assoc, Finset.mul_sum]

/-- A fixed set of nine or more distinct nodes has a strictly positive uniform
distance from its signal to every evaluated quadratic. -/
theorem signal_separation {J : Type*} [Fintype J] (t : J → ℝ) (hinj : Function.Injective t)
    (hsize : 9 ≤ Fintype.card J) : ∃ ε : ℝ, 0 < ε ∧ ∀ a b c d e f : ℝ,
      ∃ j, ε ≤ |signal (t j) - quadratic a b c d e f (t j)| := by
  classical
  let L := quadEvaluation t
  let v : J → ℝ := signal ∘ t
  have hv : v ∉ L.range := by
    rintro ⟨a, ha⟩
    let U := Finset.univ.image t
    have hU : 9 ≤ U.card := by
      simpa [U, Finset.card_image_of_injective Finset.univ hinj] using hsize
    obtain ⟨u, hu, hne⟩ := signal_not_quadratic U hU (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    apply hne
    have hj := congrFun ha j
    simpa [L, v, quadEvaluation, quadBasis, quadratic, Fin.sum_univ_succ, add_assoc] using hj.symm
  have hclosed : IsClosed (L.range : Set (J → ℝ)) := L.range.closed_of_finiteDimensional
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl v hv
  refine ⟨ε, hε, ?_⟩
  intro a b c d e f
  by_contra! h
  let w := L ![a, b, c, d, e, f]
  have hw : w ∈ L.range := ⟨_, rfl⟩
  apply hball _ hw
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  simpa [w, L, v, quadEvaluation, quadBasis, quadratic, Fin.sum_univ_succ, add_assoc,
    Real.dist_eq, abs_sub_comm] using h j

/-- One positive separation margin works for every sufficiently large subset of a fixed
finite node set. The finite minimum replaces the addendum's explicit cofactor bound. -/
theorem signal_separation_uniform {J : Type*} [Fintype J] (t : J → ℝ)
    (hinj : Function.Injective t) : ∃ ε : ℝ, 0 < ε ∧
      ∀ (U : Finset J), 9 ≤ U.card → ∀ a b c d e f : ℝ,
        ∃ j ∈ U, ε ≤ |signal (t j) - quadratic a b c d e f (t j)| := by
  classical
  have hex (U : Finset J) : ∃ ε : ℝ, 0 < ε ∧ (9 ≤ U.card → ∀ a b c d e f : ℝ,
      ∃ j ∈ U, ε ≤ |signal (t j) - quadratic a b c d e f (t j)|) := by
    by_cases hU : 9 ≤ U.card
    · obtain ⟨r, hr, hh⟩ := signal_separation (fun j : U => t j)
        (fun _ _ h => Subtype.ext (hinj h)) (by simpa using hU)
      refine ⟨r, hr, fun _ a b c d e f => ?_⟩
      obtain ⟨j, hj⟩ := hh a b c d e f
      exact ⟨j, j.property, hj⟩
    · exact ⟨1, zero_lt_one, fun h => (hU h).elim⟩
  choose r hr hp using hex
  obtain ⟨U, _, hU⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset J)) r
    ⟨∅, Finset.mem_univ _⟩
  refine ⟨r U, hr U, fun V hV a b c d e f => ?_⟩
  obtain ⟨j, hj, h⟩ := hp V hV a b c d e f
  exact ⟨j, hj, (hU V (Finset.mem_univ _)).trans h⟩

#print axioms signal_not_quadratic
#print axioms signal_separation
#print axioms signal_separation_uniform

end Release010.Ternary
