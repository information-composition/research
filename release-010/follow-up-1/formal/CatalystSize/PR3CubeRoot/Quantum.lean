import CatalystSize.PR3CubeRoot.Defs
import CatalystSize.TwoThirds.Quantum

/-! # The faithful qubit witness for the PR #3 chart

Maps: `a = 1/4`, `ζ = (3+4i)/5`, `U = diag(1, ζ)`, effect `E = I/2 + X/4`, reset
`σ = I/2 + X/4`, `R_F(H) = tr(F H) σ`.
* plus  at inputs `0,1,2`: `a • Ad_U`, `R_E`, `0`;
* minus at inputs `0,1,2`: `(1-a) • id`, `R_(I-E)`, `Ad_U`. -/

open Complex
open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.Approximate.PR3H

open Release010.TwoThirds.QuantumAux

namespace QWit

/-- Real coordinates of the off-diagonal entry of the state. -/
def q_u (z : ℝ) : ℝ := (1 - z) * (5 - 3 * z) / (2 * D z)
def q_v (z : ℝ) : ℝ := 2 * z * (1 - z) / D z
def q_Sh (z : ℝ) : ℝ := 2 * D z + 3 / 4 * z * Nf z

theorem q_D_pos (z : ℝ) : 0 < D z := by
  unfold D; nlinarith [sq_nonneg (z - 3 / 5)]

theorem q_Nf_pos {z : ℝ} (h1 : z < 1) : 0 < Nf z := by
  have := q_D_pos z
  unfold Nf; nlinarith

theorem q_Sh_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < q_Sh z := by
  have := q_D_pos z; have := q_Nf_pos h1
  unfold q_Sh; positivity

theorem q_S_eq (z : ℝ) : S z = q_Sh z / (8 * D z) := by
  have := (q_D_pos z).ne'
  unfold S f q_Sh; field_simp; ring

section
variable {z : ℝ} (h0 : 0 < z) (h1 : z < 1)
include h0 h1

theorem q_row0 : row z 0 = z * Nf z / q_Sh z := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  simp only [row, Matrix.cons_val_zero, q_S_eq, f]; field_simp

theorem q_row1 : row z 1 = 2 * D z * (1 - z) / q_Sh z := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  simp only [row, Matrix.cons_val_one, Matrix.cons_val_zero, q_S_eq]; field_simp; ring

theorem q_row2 : row z 2 = (2 * z * D z - z * Nf z / 4) / q_Sh z := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  simp only [row, q_S_eq, f]
  simp; field_simp; ring

theorem q_out0 : out z 0 = Nf z / 4 / q_Sh z := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  simp only [out, Matrix.cons_val_zero, q_S_eq, f]; field_simp

theorem q_out1 : out z 1 = (q_Sh z - Nf z / 4) / q_Sh z := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  simp only [out, Matrix.cons_val_one, Matrix.cons_val_zero, q_S_eq, f]; field_simp

theorem q_R1 : row z 0 / 8 + row z 1 * (1 / 2 + q_u z / 4) / 2 = out z 0 / 2 := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  rw [q_row0 h0 h1, q_row1 h0 h1, q_out0 h0 h1]; unfold q_u
  field_simp; unfold Nf D; ring

theorem q_R2 : row z 0 * (3 * q_u z - 4 * q_v z) / 40 + row z 1 * (1 / 2 + q_u z / 4) / 4 =
    out z 0 * q_u z / 2 := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  rw [q_row0 h0 h1, q_row1 h0 h1, q_out0 h0 h1]; unfold q_u q_v
  field_simp; unfold Nf D; ring

theorem q_R3 : row z 0 * (4 * q_u z + 3 * q_v z) / 40 = out z 0 * q_v z / 2 := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  rw [q_row0 h0 h1, q_out0 h0 h1]; unfold q_u q_v
  field_simp; unfold Nf D; ring

theorem q_S1 : 3 / 4 * row z 0 / 2 + row z 1 * (1 / 2 - q_u z / 4) / 2 + row z 2 / 2 =
    out z 1 / 2 := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  rw [q_row0 h0 h1, q_row1 h0 h1, q_row2 h0 h1, q_out1 h0 h1]; unfold q_u q_Sh
  field_simp; unfold Nf D; ring

theorem q_S2 : 3 / 4 * row z 0 * q_u z / 2 + row z 1 * (1 / 2 - q_u z / 4) / 4 +
    row z 2 * (3 * q_u z - 4 * q_v z) / 10 = out z 1 * q_u z / 2 := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  rw [q_row0 h0 h1, q_row1 h0 h1, q_row2 h0 h1, q_out1 h0 h1]; unfold q_u q_v q_Sh
  field_simp; unfold Nf D; ring

theorem q_S3 : 3 / 4 * row z 0 * q_v z / 2 + row z 2 * (4 * q_u z + 3 * q_v z) / 10 =
    out z 1 * q_v z / 2 := by
  have := (q_D_pos z).ne'; have := (q_Sh_pos h0 h1).ne'
  rw [q_row0 h0 h1, q_row2 h0 h1, q_out1 h0 h1]; unfold q_u q_v q_Sh
  field_simp; unfold Nf D; ring

omit h1 in
theorem q_norm : q_u z ^ 2 + q_v z ^ 2 ≤ 1 / 4 := by
  have hD := q_D_pos z
  have : q_u z ^ 2 + q_v z ^ 2 = 5 * (1 - z) ^ 2 / (4 * D z) := by
    unfold q_u q_v; field_simp; unfold D; ring
  rw [this, div_le_iff₀ (by positivity)]
  unfold D; nlinarith

end

/-- `ζ = (3+4i)/5`. -/
def q_zeta : ℂ := (3 + 4 * I) / 5
/-- `U = diag(1, ζ)`. -/
def q_U : Qubit := !![1, 0; 0, q_zeta]
/-- `E = σ = I/2 + X/4`. -/
def q_E : Qubit := !![1 / 2, 1 / 4; 1 / 4, 1 / 2]

/-- The state at parameter `z`. -/
def q_H (z : ℝ) : Qubit :=
  !![1 / 2, ((q_u z : ℂ) - I * (q_v z : ℂ)) / 2; ((q_u z : ℂ) + I * (q_v z : ℂ)) / 2, 1 / 2]

/-- The instrument (outcome 0 = plus, 1 = minus). -/
def q_A : Fin 2 → Fin 3 → Module.End ℂ Qubit :=
  ![![(1 / 4 : ℂ) • cm q_U, mp q_E q_E, 0],
    ![(3 / 4 : ℂ) • LinearMap.id, mp (1 - q_E) q_E, cm q_U]]

theorem q_conj_zeta : (starRingEnd ℂ) q_zeta = (3 - 4 * I) / 5 := by
  simp [q_zeta, map_div₀, map_ofNat, sub_eq_add_neg]

theorem q_zeta_mul : (starRingEnd ℂ) q_zeta * q_zeta = 1 := by
  rw [q_conj_zeta, q_zeta]; ring_nf; rw [I_sq]; ring

theorem q_U_unitary : q_Uᴴ * q_U = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q_U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, q_zeta_mul]

theorem q_cm_trace (S : Qubit) : (cm q_U S).trace = S.trace := by
  rw [cm_apply, Matrix.trace_mul_cycle, q_U_unitary, Matrix.one_mul]

theorem q_E_trace : q_E.trace = 1 := by
  simp [q_E, Matrix.trace_fin_two]; norm_num

theorem q_id_eq : (LinearMap.id : Module.End ℂ Qubit) = cm 1 := by
  ext X : 1; simp [cm_apply]

theorem q_E_psd : q_E.PosSemidef := by
  have := psd2 (1 / 2) (1 / 2) (1 / 4) (by norm_num) (by norm_num)
  convert this using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [q_E, map_ofNat]

theorem q_F_psd : (1 - q_E).PosSemidef := by
  have := psd2 (1 / 2) (1 / 2) (-(1 / 4)) (by norm_num) (by norm_num)
  convert this using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [q_E, map_ofNat] <;> norm_num

theorem q_cp (y : Fin 2) (x : Fin 3) : (choi (q_A y x)).PosSemidef := by
  fin_cases y <;> fin_cases x <;> simp only [q_A, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [choi_smul]; exact (cm_psd _).smul (by norm_num [Complex.le_def])
  · exact mp_psd q_E_psd q_E_psd
  · rw [choi_zero]; exact Matrix.PosSemidef.zero
  · rw [choi_smul, q_id_eq]; exact (cm_psd _).smul (by norm_num [Complex.le_def])
  · exact mp_psd q_F_psd q_E_psd
  · exact cm_psd _

theorem q_tp (x : Fin 3) (S : Qubit) : ∑ y, (q_A y x S).trace = S.trace := by
  rw [Fin.sum_univ_two]
  fin_cases x <;> simp [q_A, q_cm_trace, mp_apply, Matrix.trace_smul, q_E_trace]
  · ring
  · rw [← Matrix.trace_add, ← Matrix.add_mul]; simp

theorem q_H_posDef {z : ℝ} (h0 : 0 < z) (_h1 : z < 1) : (q_H z).PosDef := by
  have hn := q_norm (z := z) h0
  have hz : ‖((q_u z : ℂ) - I * (q_v z : ℂ)) / 2‖ ^ 2 ≤ 1 / 4 * (1 / 4) := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
    simp; nlinarith
  have h1 := psd2 (1 / 4) (1 / 4) _ (by norm_num) hz
  have hI : ((1 / 4 : ℂ) • (1 : Qubit)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num [Complex.lt_def])
  convert Matrix.PosDef.posSemidef_add h1 hI using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [q_H, map_ofNat, map_div₀] <;> norm_num

theorem q_H_trace (z : ℝ) : (q_H z).trace = 1 := by
  simp [q_H, Matrix.trace_fin_two]; norm_num

theorem q_cmU (X : Qubit) : cm q_U X =
    !![X 0 0, X 0 1 * ((3 - 4 * I) / 5); (3 + 4 * I) / 5 * X 1 0,
      (3 + 4 * I) / 5 * X 1 1 * ((3 - 4 * I) / 5)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cm_apply, q_U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      q_conj_zeta, Matrix.vecMul, dotProduct] <;> simp [q_zeta]

theorem q_ret {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (y : Fin 2) :
    ∑ x, ((row z x : ℝ) : ℂ) • q_A y x (q_H z) = ((out z y : ℝ) : ℂ) • q_H z := by
  have R1 := congrArg (fun r : ℝ => (r : ℂ)) (q_R1 h0 h1)
  have R2 := congrArg (fun r : ℝ => (r : ℂ)) (q_R2 h0 h1)
  have R3 := congrArg (fun r : ℝ => (r : ℂ)) (q_R3 h0 h1)
  have S1 := congrArg (fun r : ℝ => (r : ℂ)) (q_S1 h0 h1)
  have S2 := congrArg (fun r : ℝ => (r : ℂ)) (q_S2 h0 h1)
  have S3 := congrArg (fun r : ℝ => (r : ℂ)) (q_S3 h0 h1)
  simp only at R1 R2 R3 S1 S2 S3
  push_cast at R1 R2 R3 S1 S2 S3
  rw [Fin.sum_univ_three]
  fin_cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [q_A, q_H, q_cmU, q_E, mp_apply, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  · linear_combination R1
  · linear_combination R2 - I * R3 + (row z 0 * q_v z / 10) * I_sq
  · linear_combination R2 + I * R3 + (row z 0 * q_v z / 10) * I_sq
  · linear_combination R1 - (row z 0 / 8 * 16 / 25) * I_sq
  · linear_combination S1
  · linear_combination S2 - I * S3 + (2 * row z 2 * q_v z / 5) * I_sq
  · linear_combination S2 + I * S3 + (2 * row z 2 * q_v z / 5) * I_sq
  · linear_combination S1 - (row z 2 / 2 * 16 / 25) * I_sq

end QWit

open QWit in
/-- The PR #3 chart is realised by a faithful qubit witness at every interior parameter. -/
theorem chart_faithful {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 < z i ∧ z i < 1) :
    Nonempty (FaithfulQubitWitness (fun i => row (z i)) (fun i => out (z i))) :=
  ⟨{ state := fun i => q_H (z i)
     outcome := q_A
     state_pos := fun i => q_H_posDef (hz i).1 (hz i).2
     state_trace := fun i => q_H_trace (z i)
     completely_positive := q_cp
     trace_preserving := q_tp
     product_return := fun i y => q_ret (hz i).1 (hz i).2 y }⟩

end Release010.Approximate.PR3H

#print axioms Release010.Approximate.PR3H.chart_faithful
