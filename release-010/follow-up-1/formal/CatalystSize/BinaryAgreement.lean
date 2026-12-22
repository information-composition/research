import Mathlib.Algebra.Polynomial.Roots

/-! # The scalar interpolation step of the normalized binary bound

This is the argument after the paper's cyclic stationary numerator has been constructed.
The hypothesis states the sampled multiplication property supplied by its coefficient basis.
-/

open Polynomial

noncomputable section
namespace Release010

/-- On at least `r+2` distinct biases, if multiplying any polynomial of degree at most
`r−1` by the sampled outcome produces values interpolable in degree `r`, then the sampled
outcome itself is affine. -/
theorem affine_of_sampled_polynomial_multipliers {K : Type*} [Field K] {r : ℕ}
    (hr : 0 < r) (U : Finset K) (hU : r + 2 ≤ U.card) (q : K → K)
    (h : ∀ f : K[X], f.natDegree ≤ r - 1 →
      ∃ b : K[X], b.natDegree ≤ r ∧ ∀ u ∈ U, b.eval u = q u * f.eval u) :
    ∃ a : K[X], a.natDegree ≤ 1 ∧ ∀ u ∈ U, a.eval u = q u := by
  obtain ⟨a, ha, he⟩ := h 1 (by simp)
  have hq : ∀ u ∈ U, a.eval u = q u := by
    intro u hu
    simpa using he u hu
  refine ⟨a, ?_, hq⟩
  by_contra! hdeg
  have hpos : a ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  let j := r + 1 - a.natDegree
  have hj : j ≤ r - 1 := by dsimp [j]; omega
  obtain ⟨b, hb, hbe⟩ := h (X ^ j) (by simpa using hj)
  have hprod : (a * X ^ j).natDegree = r + 1 := by
    rw [natDegree_mul hpos (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    dsimp [j]
    omega
  have hne : a * X ^ j - b ≠ 0 := by
    intro hz
    have heq := congrArg natDegree (sub_eq_zero.mp hz)
    omega
  have hdiff : (a * X ^ j - b).natDegree ≤ r + 1 := by
    exact (natDegree_sub_le_of_le hprod.le (hb.trans (Nat.le_succ r))).trans (by simp)
  have hroot (u : K) (hu : u ∈ U) : u ∈ (a * X ^ j - b).roots := by
    apply (mem_roots hne).mpr
    simp [IsRoot, eval_sub, eval_mul, hq u hu, hbe u hu]
  have hcard : U.card ≤ r + 1 :=
    (card_le_degree_of_subset_roots (fun u hu => hroot u hu)).trans hdiff
  omega

/-- The affine interpolant extends the sampled product identities to polynomial identities
in every vector coordinate. Here `n` is the stationary numerator and `out` is the affine
outcome pencil applied to that numerator, expressed in a coordinate system. -/
theorem polynomial_return_of_sampled_products {K V : Type*} [Field K] {r : ℕ}
    (hr : 0 < r) (U : Finset K) (hU : r + 2 ≤ U.card) (q : K → K)
    (h : ∀ f : K[X], f.natDegree ≤ r - 1 →
      ∃ b : K[X], b.natDegree ≤ r ∧ ∀ u ∈ U, b.eval u = q u * f.eval u)
    (n out : V → K[X]) (hn : ∀ j, (n j).natDegree ≤ r - 1)
    (hout : ∀ j, (out j).natDegree ≤ r)
    (he : ∀ j u, u ∈ U → (out j).eval u = q u * (n j).eval u) :
    ∃ a : K[X], a.natDegree ≤ 1 ∧ (∀ u ∈ U, a.eval u = q u) ∧
      ∀ j, out j = a * n j := by
  obtain ⟨a, ha, hq⟩ := affine_of_sampled_polynomial_multipliers hr U hU q h
  refine ⟨a, ha, hq, fun j => ?_⟩
  have hprod : (a * n j).natDegree ≤ r := (natDegree_mul_le ..).trans (by
    have hj := hn j
    omega)
  have hdiff : (out j - a * n j).natDegree ≤ r :=
    (natDegree_sub_le_of_le (hout j) hprod).trans (by simp)
  by_contra hne
  have hz := sub_ne_zero.mpr hne
  have hroot (u : K) (hu : u ∈ U) : u ∈ (out j - a * n j).roots := by
    apply (mem_roots hz).mpr
    simp [IsRoot, eval_sub, eval_mul, hq u hu, he j u hu]
  have hcard : U.card ≤ r :=
    (card_le_degree_of_subset_roots (fun u hu => hroot u hu)).trans hdiff
  omega

#print axioms affine_of_sampled_polynomial_multipliers
#print axioms polynomial_return_of_sampled_products

end Release010
