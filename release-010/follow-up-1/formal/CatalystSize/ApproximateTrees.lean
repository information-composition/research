import CatalystSize.ApproximateCrossings
import CatalystSize.StationaryCofactors
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Cofactor polynomials for the conic -/

open Polynomial Matrix Finset
open scoped Matrix
noncomputable section
namespace Release010.Approximate

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

private def rootEmission (x : Fin 3) : Matrix Z Z ℝ := if x = 0 then 1 else 0

/-- The auxiliary emission fixes the root's input to zero and destination to itself.
Its physical input factor is removed from the product below. -/
def treeCoefficient (A : Fin 3 → Matrix Z Z ℝ) (r : Z) (f : Z → Z × Fin 3) : ℝ :=
  emissionCoefficient A rootEmission r f

theorem treeCoefficient_nonneg (A : Fin 3 → Matrix Z Z ℝ)
    (hA : ∀ x j k, 0 ≤ A x j k) (r : Z) (f : Z → Z × Fin 3) :
    0 ≤ treeCoefficient A r f := by
  apply emissionCoefficient_nonneg _ _ hA
  intro x j k
  by_cases h : x = 0 <;> simp [rootEmission, h, Matrix.one_apply] <;> split <;> norm_num

private theorem treeCoefficient_zero (A : Fin 3 → Matrix Z Z ℝ) (r : Z) (f : Z → Z × Fin 3)
    (hf : (f r).2 ≠ 0) : treeCoefficient A r f = 0 := by
  simp only [treeCoefficient, emissionCoefficient]
  rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [rootEmission, hf]), mul_zero]

def treeValue (A : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℝ) (r : Z) : ℝ :=
  ∑ f : Z → Z × Fin 3, treeCoefficient A r f * ∏ j ∈ Finset.univ.erase r, p (f j).2

theorem treeValue_cofactor (A : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℝ) (hp : p 0 ≠ 0)
    (hc : ∀ k, ∑ j, inputAverage A p j k = 1) (r : Z) :
    treeValue A p r = ((1 : Matrix Z Z ℝ) - inputAverage A p).adjugate r r := by
  have h := emission_cofactor_expansion A rootEmission p hc r
  have hr : (∑ j, inputAverage (rootEmission : Fin 3 → Matrix Z Z ℝ) p j r) = p 0 := by
    have he : inputAverage (rootEmission : Fin 3 → Matrix Z Z ℝ) p = p 0 • 1 := by
      simp [inputAverage, rootEmission, smul_ite]
    simp [he, Matrix.one_apply, Matrix.smul_apply]
  rw [hr] at h
  apply (mul_left_inj' hp).mp
  rw [h, treeValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  change treeCoefficient A r f * _ * p 0 = treeCoefficient A r f * _
  by_cases hf : (f r).2 = 0
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), hf, mul_assoc]
  · simp [treeCoefficient_zero A r f hf]

def treePolynomial (A : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (r : Z) : ℝ[X] :=
  ∑ f : Z → Z × Fin 3, C (treeCoefficient A r f) *
    ∏ j ∈ Finset.univ.erase r, inputNumerator δ (f j).2

theorem treePolynomial_degree (A : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (r : Z) :
    (treePolynomial A δ r).natDegree ≤ 4 * (Fintype.card Z - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro f _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have h := Finset.sum_le_sum (s := Finset.univ.erase r)
    (fun j _ => inputNumerator_degree δ (f j).2)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r), mul_comm] using h

theorem treePolynomial_eval (A : Fin 3 → Matrix Z Z ℝ) (δ u : ℝ)
    (hF : 1 + u ^ 2 ≠ 0) (hJ : 1 - 2 * u - u ^ 2 ≠ 0) (r : Z) :
    (treePolynomial A δ r).eval u =
      ((1 + u ^ 2) * (1 - 2 * u - u ^ 2)) ^ (Fintype.card Z - 1) *
        treeValue A (input δ u) r := by
  simp only [treePolynomial, eval_finset_sum, eval_mul, eval_C, eval_prod,
    eval_inputNumerator δ u hF hJ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, treeValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [mul_pow]
  ac_rfl

/-- A positive collection of cofactors has positive total coefficient weight. -/
theorem treeCoefficient_sum_pos [Nonempty Z] (A : Fin 3 → Matrix Z Z ℝ)
    (hA : ∀ x j k, 0 ≤ A x j k) (p : Fin 3 → ℝ) (hp : ∀ x, 0 < p x)
    (hc : ∀ k, ∑ j, inputAverage A p j k = 1)
    (hi : ∀ j k, Relation.ReflTransGen (fun j k => 0 < inputAverage A p k j) j k) :
    0 < ∑ r : Z, ∑ f : Z → Z × Fin 3, treeCoefficient A r f := by
  have hnon (j k : Z) : 0 ≤ inputAverage A p j k := by
    simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (hA x j k)
  have hcof := (stationary_diagonalCofactors (inputAverage A p) hnon hc hi).2
  have hsum (r : Z) : 0 < ∑ f : Z → Z × Fin 3, treeCoefficient A r f := by
    by_contra! h
    have hzero : ∑ f : Z → Z × Fin 3, treeCoefficient A r f = 0 :=
      le_antisymm h (Finset.sum_nonneg fun f _ => treeCoefficient_nonneg A hA r f)
    have hz (f : Z → Z × Fin 3) : treeCoefficient A r f = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => treeCoefficient_nonneg A hA r f)).mp hzero f
        (Finset.mem_univ f)
    apply hcof r
    change ((1 : Matrix Z Z ℝ) - inputAverage A p).adjugate r r = 0
    rw [← treeValue_cofactor A p (hp 0).ne' hc r]
    simp [treeValue, hz]
  exact Finset.sum_pos (fun r _ => hsum r) Finset.univ_nonempty

#print axioms treeValue_cofactor
#print axioms treePolynomial_degree
#print axioms treePolynomial_eval

theorem ofRealHom_eq_cast (x : ℝ) : Complex.ofRealHom x = (x : ℂ) := rfl

def treeValueComplex (A : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℂ) (r : Z) : ℂ :=
  ∑ f : Z → Z × Fin 3, (treeCoefficient A r f : ℂ) *
    ∏ j ∈ Finset.univ.erase r, p (f j).2

theorem eval₂_inputNumerator (δ : ℝ) (u : ℂ)
    (hF : 1 + u ^ 2 ≠ 0) (hJ : 1 - 2 * u - u ^ 2 ≠ 0) (x : Fin 3) :
    (inputNumerator δ x).eval₂ Complex.ofRealHom u =
      (1 + u ^ 2) * (1 - 2 * u - u ^ 2) * input (δ : ℂ) u x := by
  rw [← eval_inputNumerator _ _ hF hJ]
  fin_cases x <;> simp [inputNumerator, F, J, T, eval₂_pow]

theorem treePolynomial_eval₂ (A : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (u : ℂ)
    (hF : 1 + u ^ 2 ≠ 0) (hJ : 1 - 2 * u - u ^ 2 ≠ 0) (r : Z) :
    (treePolynomial A δ r).eval₂ Complex.ofRealHom u =
      ((1 + u ^ 2) * (1 - 2 * u - u ^ 2)) ^ (Fintype.card Z - 1) *
        treeValueComplex A (input (δ : ℂ) u) r := by
  simp only [treePolynomial, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_finset_prod,
    eval₂_inputNumerator δ u hF hJ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, treeValueComplex,
    Finset.mul_sum, ofRealHom_eq_cast]
  apply Finset.sum_congr rfl
  intro f _
  rw [mul_pow]
  ac_rfl

private theorem product_near_one {ι : Type*} (S : Finset ι) (z : ι → ℂ) {η : ℝ}
    (hη : 0 ≤ η) (hz : ∀ j ∈ S, ‖z j - 1‖ ≤ η) (hS : 2 * (S.card : ℝ) * η ≤ 1) :
    ‖(∏ j ∈ S, z j) - 1‖ ≤ 2 * (S.card : ℝ) * η := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hcard : ((insert j S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    rw [hcard] at hS ⊢
    have hS' : 2 * (S.card : ℝ) * η ≤ 1 := by linarith
    have hprod := ih (fun k hk => hz k (Finset.mem_insert_of_mem hk)) hS'
    have hnorm : ‖∏ k ∈ S, z k‖ ≤ 2 := by
      have h := norm_add_le ((∏ k ∈ S, z k) - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at h
      linarith
    rw [Finset.prod_insert hj, show z j * (∏ k ∈ S, z k) - 1 =
      (z j - 1) * (∏ k ∈ S, z k) + ((∏ k ∈ S, z k) - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hh := mul_le_mul (hz j (Finset.mem_insert_self j S)) hnorm (norm_nonneg _) hη
    linarith

/-- A uniformly short sum of nonnegative tree monomials is nonzero close to the
uniform complex input, regardless of the total tree weight. -/
theorem tree_denominator_nonzero (A : Fin 3 → Matrix Z Z ℝ)
    (hA : ∀ x j k, 0 ≤ A x j k) (p : Fin 3 → ℂ) {η : ℝ}
    (hη : 0 ≤ η) (hp : ∀ x, ‖3 * p x - 1‖ ≤ η)
    (hsmall : 2 * ((Fintype.card Z - 1 : ℕ) : ℝ) * η < 1)
    (hpos : 0 < ∑ r : Z, ∑ f : Z → Z × Fin 3, treeCoefficient A r f) :
    (∑ r, treeValueComplex A p r) ≠ 0 := by
  let n := Fintype.card Z - 1
  let z (x : Fin 3) := 3 * p x
  let D := ∑ r : Z, ∑ f : Z → Z × Fin 3, treeCoefficient A r f
  let S := ∑ r : Z, ∑ f : Z → Z × Fin 3, (treeCoefficient A r f : ℂ) *
    ∏ j ∈ Finset.univ.erase r, z (f j).2
  have hS : S = (3 : ℂ) ^ n * ∑ r, treeValueComplex A p r := by
    simp only [S, z, treeValueComplex, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro f _
    ac_rfl
  have hdiff : ‖S - (D : ℂ)‖ ≤ (2 * (n : ℝ) * η) * D := by
    simp only [S, D, Complex.ofReal_sum, ← Finset.sum_sub_distrib, ← mul_sub_one,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (treeCoefficient_nonneg A hA r f), mul_comm (2 * (n : ℝ) * η)]
    apply mul_le_mul_of_nonneg_left _ (treeCoefficient_nonneg A hA r f)
    simpa only [n, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] using
      product_near_one (Finset.univ.erase r) (fun j => z (f j).2) hη (fun j _ => hp (f j).2)
        (by simpa only [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] using hsmall.le)
  intro hzero
  rw [hS, hzero, mul_zero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos] at hdiff
  exact (not_lt_of_ge hdiff) (by simpa using (mul_lt_mul_of_pos_right hsmall hpos))

#print axioms tree_denominator_nonzero

end Release010.Approximate
