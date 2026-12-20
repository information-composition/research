import CatalystSize.ApproximateFamily
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # The complex crossings of the conic input curve -/

open Polynomial
noncomputable section
namespace Release010.Approximate

def F {K : Type*} [Ring K] : K[X] := 1 + X ^ 2
def J {K : Type*} [Ring K] : K[X] := 1 - 2 * X - X ^ 2
def T {K : Type*} [Ring K] : K[X] := X ^ 2 - 2 * X - 1

def inputNumerator {K : Type*} [Field K] (δ : K) (x : Fin 3) : K[X] :=
  C (1 / 3) * (F * J) + C (32 * δ) *
    (![T * J + (C 3 * F ^ 2 - J ^ 2), -(T * J) + (C 3 * F ^ 2 - J ^ 2),
      C (-2) * (C 3 * F ^ 2 - J ^ 2)] : Fin 3 → K[X]) x

theorem inputNumerator_degree {K : Type*} [Field K] (δ : K) (x : Fin 3) :
    (inputNumerator δ x).natDegree ≤ 4 := by
  have hF : (F : K[X]).natDegree ≤ 2 := by unfold F; compute_degree
  have hJ : (J : K[X]).natDegree ≤ 2 := by unfold J; compute_degree
  have hT : (T : K[X]).natDegree ≤ 2 := by unfold T; compute_degree
  have hD : (F * J : K[X]).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
  have hTJ : (T * J : K[X]).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
  have hC : (C 3 * F ^ 2 - J ^ 2 : K[X]).natDegree ≤ 4 := by
    apply (natDegree_sub_le_of_le (m := 4) (n := 4) ?_ ?_).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
    · exact natDegree_pow_le.trans (by omega)
  have h₀ : (C (1 / 3 : K) * (F * J)).natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans hD
  have hadd (P Q : K[X]) (hP : P.natDegree ≤ 4) (hQ : Q.natDegree ≤ 4) :
      (P + Q).natDegree ≤ 4 := (natDegree_add_le_of_le hP hQ).trans (by simp)
  fin_cases x
  · exact hadd _ _ h₀ ((natDegree_C_mul_le _ _).trans (hadd _ _ hTJ hC))
  · exact hadd _ _ h₀ ((natDegree_C_mul_le _ _).trans
      (hadd _ _ (by simpa only [natDegree_neg] using hTJ) hC))
  · exact hadd _ _ h₀ ((natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hC))

theorem control_eq_three {K : Type*} [Field K] (u : K) (hF : 1 + u ^ 2 ≠ 0) (hW : w u ≠ 0) :
    c u = 3 / w u - w u := by
  unfold c
  apply (div_eq_iff hW).mpr
  calc
    1 + t u ^ 2 = 3 - w u ^ 2 := by linear_combination conic u hF
    _ = (3 / w u - w u) * w u := by field_simp <;> ring

theorem eval_inputNumerator {K : Type*} [Field K] [CharZero K] (δ u : K)
    (hF : 1 + u ^ 2 ≠ 0) (hJ : 1 - 2 * u - u ^ 2 ≠ 0) (x : Fin 3) :
    (inputNumerator δ x).eval u = (1 + u ^ 2) * (1 - 2 * u - u ^ 2) * input δ u x := by
  have hW : w u ≠ 0 := div_ne_zero hJ hF
  fin_cases x <;> simp [inputNumerator, input, F, J, T, control_eq_three u hF hW, t, w] <;>
    generalize 1 + u ^ 2 = f at hF ⊢ <;> generalize 1 - 2 * u - u ^ 2 = j at hJ ⊢ <;>
    field_simp [hF, hJ] <;> ring

/-- The coefficients in the basis `1,t,w,1/w,t/w` are real linear combinations of
the five cleared polynomial coefficients. This statement works over any characteristic-zero field. -/
theorem quartic_response {K : Type*} [Field K] [CharZero K] (P : K[X]) (hP : P.natDegree ≤ 4) :
    ∃ a₀ a₁ a₂ a₃ a₄ : K, ∀ u : K, 1 + u ^ 2 ≠ 0 → 1 - 2 * u - u ^ 2 ≠ 0 →
      P.eval u / ((1 + u ^ 2) * (1 - 2 * u - u ^ 2)) =
        a₀ + a₁ * t u + a₂ * w u + a₃ / w u + a₄ * t u / w u := by
  let p (j : ℕ) := P.coeff j
  refine ⟨(2 * p 0 - p 1 - p 3 - 2 * p 4) / 8, (-p 0 + p 2 - p 4) / 8,
    (-p 1 + p 3) / 8, (3 * p 0 + p 1 + p 2 - p 3 + 3 * p 4) / 8,
    (-2 * p 0 - p 1 - p 3 + 2 * p 4) / 8, ?_⟩
  intro u hF hJ
  have hsum : P.eval u = p 0 + p 1 * u + p 2 * u ^ 2 + p 3 * u ^ 3 + p 4 * u ^ 4 := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
    simp [p, Finset.sum_range_succ] <;> ring
  rw [hsum]
  unfold t w
  simp only [div_div_eq_mul_div]
  generalize hf : 1 + u ^ 2 = f at hF ⊢
  generalize hj : 1 - 2 * u - u ^ 2 = j at hJ ⊢
  field_simp [hF, hJ]
  rw [← hf, ← hj]
  ring

/-- Sign choices at either crossing have finite inverse parameters. -/
theorem inverse_crossing (z v : ℂ) (hz : z ^ 2 = -1) (hv : v ^ 2 = 3) :
    let u := (v - 1) / (z - 1)
    1 + u ^ 2 ≠ 0 ∧ 1 - 2 * u - u ^ 2 ≠ 0 ∧ t u = z ∧ w u = v ∧ c u = 0 := by
  intro u
  have hz₁ : z - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hz
    norm_num at hz
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h] at hv
    norm_num at hv
  have hF : 1 + u ^ 2 = (-2 * (v + z - 2)) / (z - 1) ^ 2 := by
    dsimp [u]
    field_simp
    linear_combination hv + hz
  have hvz' : v + z - 2 ≠ 0 := by
    intro h
    have he : v = 2 - z := eq_sub_of_add_eq (sub_eq_zero.mp h)
    rw [he] at hv
    have h4 : -4 * z = 0 := by linear_combination hv - hz
    have hz₀ : z = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
    simp [hz₀] at hz
  have hFne : 1 + u ^ 2 ≠ 0 := by
    rw [hF]
    exact div_ne_zero (mul_ne_zero (by norm_num) hvz') (pow_ne_zero _ hz₁)
  have ht : t u = z := by
    apply (div_eq_iff hFne).mpr
    dsimp [u]
    field_simp
    linear_combination (1 - z) * hv + (1 - z) * hz
  have hw : w u = v := by
    apply (div_eq_iff hFne).mpr
    dsimp [u]
    field_simp
    linear_combination (1 - v) * hv + (1 - v) * hz
  have hJne : 1 - 2 * u - u ^ 2 ≠ 0 := by
    intro h
    exact hv₀ (by simpa [w, h] using hw.symm)
  exact ⟨hFne, hJne, ht, hw, by simp [c, ht, hz]⟩

def crossing (z v : ℂ) : ℂ := (v - 1) / (z - 1)

/-- If a quartic-space response factors through both pairs, its span drops to `1,t,c`. -/
theorem affine_coefficients_of_crossings (a₀ a₁ a₂ a₃ a₄ : ℂ)
    (g : ℂ → ℂ)
    (hg : ∀ u, 1 + u ^ 2 ≠ 0 → 1 - 2 * u - u ^ 2 ≠ 0 →
      g u = a₀ + a₁ * t u + a₂ * w u + a₃ / w u + a₄ * t u / w u)
    (v : ℂ) (hv : v ^ 2 = 3)
    (hplus : g (crossing Complex.I v) = g (crossing Complex.I (-v)))
    (hminus : g (crossing (-Complex.I) v) = g (crossing (-Complex.I) (-v))) :
    a₄ = 0 ∧ a₃ = -3 * a₂ := by
  have hv₀ : v ≠ 0 := by intro h; rw [h] at hv; norm_num at hv
  have he (z : ℂ) (hz : z ^ 2 = -1) (hpair : g (crossing z v) = g (crossing z (-v))) :
      3 * a₂ + a₃ + z * a₄ = 0 := by
    have hneg : (-v) ^ 2 = 3 := by simpa using hv
    obtain ⟨hF, hJ, ht, hw, _⟩ := inverse_crossing z v hz hv
    obtain ⟨hF', hJ', ht', hw', _⟩ := inverse_crossing z (-v) hz hneg
    dsimp [crossing] at hpair
    rw [hg _ hF hJ, hg _ hF' hJ'] at hpair
    rw [ht, hw, ht', hw'] at hpair
    field_simp at hpair
    linear_combination (norm := ring_nf) hpair / 2 - a₂ * hv
  have hp := he Complex.I Complex.I_sq hplus
  have hm := he (-Complex.I) (by simpa using Complex.I_sq) hminus
  have hI : Complex.I * a₄ = 0 := by linear_combination (hp - hm) / 2
  have hzero := (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  exact ⟨hzero, by linear_combination hp - Complex.I * hzero⟩

#print axioms eval_inputNumerator
#print axioms quartic_response
#print axioms affine_coefficients_of_crossings

end Release010.Approximate
