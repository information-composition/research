import CatalystSize.TwoThirds.Params

/-! # Cleared input polynomials

Multiplying the raw inputs by `B = (1+t²)(1-Y₀t)(1-Y₁t)` gives real polynomials of degree
at most four. -/

open Polynomial

noncomputable section
namespace Release010.TwoThirds

/-- `1 - Y_y t`. -/
def ell (m : ℕ) (y : Fin 2) : ℝ[X] := 1 - C (YY m y) * X

/-- The common clearing factor `B`. -/
def Bp (m : ℕ) : ℝ[X] := (1 + X ^ 2) * ell m 0 * ell m 1

/-- `(1+t²)(1-Y_y t) A_y`. -/
def Pa (m : ℕ) (y : Fin 2) : ℝ[X] :=
  C (off y) * (1 + X ^ 2) * ell m y + C (1 / (4 * hh m y)) * X * (1 + X ^ 2) -
    C (sg y / 8) * X * ell m y * (C (rho m y).re + C (rho m y).im * X)

/-- The cleared physical inputs. -/
def Pin (m : ℕ) : Fin 3 → ℝ[X] := ![Pa m 0 * ell m 1, Pa m 1 * ell m 0, Bp m]

/-- Their sum `B S`. -/
def Fp (m : ℕ) : ℝ[X] := Pin m 0 + Pin m 1 + Pin m 2

theorem ell_natDegree (m : ℕ) (y : Fin 2) : (ell m y).natDegree ≤ 1 := by
  unfold ell; compute_degree

theorem Bp_natDegree (m : ℕ) : (Bp m).natDegree ≤ 4 := by
  unfold Bp ell; compute_degree

theorem Pa_natDegree (m : ℕ) (y : Fin 2) : (Pa m y).natDegree ≤ 3 := by
  unfold Pa ell; compute_degree

theorem Pin_natDegree (m : ℕ) (x : Fin 3) : (Pin m x).natDegree ≤ 4 := by
  fin_cases x
  · exact natDegree_mul_le.trans (Nat.add_le_add (Pa_natDegree m 0) (ell_natDegree m 1))
  · exact natDegree_mul_le.trans (Nat.add_le_add (Pa_natDegree m 1) (ell_natDegree m 0))
  · exact Bp_natDegree m

theorem Fp_natDegree (m : ℕ) : (Fp m).natDegree ≤ 4 := by
  unfold Fp
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (Pin_natDegree m 0)
    (Pin_natDegree m 1)) (Pin_natDegree m 2)

theorem ell_eval (m : ℕ) (y : Fin 2) (t : ℝ) : (ell m y).eval t = 1 - YY m y * t := by
  simp [ell]

theorem Bp_eval (m : ℕ) (t : ℝ) :
    (Bp m).eval t = (1 + t ^ 2) * (1 - YY m 0 * t) * (1 - YY m 1 * t) := by
  simp [Bp, ell]

theorem Pa_eval (m : ℕ) (y : Fin 2) (t : ℝ) (ht : 1 - YY m y * t ≠ 0) :
    (Pa m y).eval t = (1 + t ^ 2) * (1 - YY m y * t) * AA m y t := by
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have ht' : 1 - t * YY m y ≠ 0 := by rwa [mul_comm]
  simp only [Pa, ell, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, AA]
  rcases eq_or_ne (hh m y) 0 with h | h
  · simp only [h, mul_zero, zero_mul, div_zero]
    field_simp
    ring
  · field_simp

theorem Pin_eval (m : ℕ) (t : ℝ) (h0 : 1 - YY m 0 * t ≠ 0) (h1 : 1 - YY m 1 * t ≠ 0)
    (x : Fin 3) : (Pin m x).eval t = (Bp m).eval t * raw m t x := by
  fin_cases x <;>
    simp [Pin, raw, Bp_eval, Pa_eval m 0 t h0, Pa_eval m 1 t h1, ell_eval] <;> ring

theorem Fp_eval (m : ℕ) (t : ℝ) (h0 : 1 - YY m 0 * t ≠ 0) (h1 : 1 - YY m 1 * t ≠ 0) :
    (Fp m).eval t = (Bp m).eval t * SS m t := by
  simp only [Fp, eval_add, Pin_eval m t h0 h1, SS, raw]
  simp
  ring

end Release010.TwoThirds
