import CatalystSize.PR3CubeRoot.Defs

/-! # Basic bounds and the cleared polynomial form of the PR #3 chart -/

noncomputable section
namespace Release010.Approximate.PR3H

theorem D_ge (z : ℝ) : 16 / 5 ≤ D z := by
  unfold D; nlinarith [sq_nonneg (z - 3/5)]

theorem D_pos (z : ℝ) : 0 < D z := lt_of_lt_of_le (by norm_num) (D_ge z)

/-- Cleared rows `P̂ = 8 D P`. -/
def Ph (z : ℝ) : Fin 3 → ℝ := ![z * Nf z, 2 * D z * (1 - z), 2 * z * D z - z * Nf z / 4]
def Sh (z : ℝ) : ℝ := 2 * D z + 3 / 4 * z * Nf z
def Qh (z : ℝ) : ℝ := Nf z / 4

theorem Ph_sum (z : ℝ) : ∑ x, Ph z x = Sh z := by
  simp [Fin.sum_univ_three, Ph, Sh]; ring

theorem S_eq (z : ℝ) : S z = Sh z / (8 * D z) := by
  have := D_pos z
  unfold S f Sh; field_simp; ring

theorem Nf_eq (z : ℝ) : Nf z = 23 * z ^ 2 - 32 * z + 25 := by unfold Nf D; ring

theorem f_ge {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 1 / 2 ≤ f z := by
  have := D_pos z
  unfold f; rw [le_div_iff₀ (by positivity)]; unfold Nf; nlinarith

theorem f_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : f z ≤ 5 / 8 := by
  have := D_pos z
  unfold f; rw [div_le_iff₀ (by positivity)]; unfold Nf D; nlinarith

theorem S_ge {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 1 / 4 ≤ S z := by
  have := f_ge h0 h1
  unfold S; nlinarith

theorem S_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : S z ≤ 1 := by
  have := f_le h0 h1
  unfold S; nlinarith

theorem S_pos {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 < S z :=
  lt_of_lt_of_le (by norm_num) (S_ge h0 h1)

theorem Sh_ge {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 2 ≤ Sh z := by
  have h := D_ge z
  have hN : 0 ≤ Nf z := by rw [Nf_eq]; nlinarith
  unfold Sh; nlinarith [mul_nonneg h0 hN]

theorem Sh_pos {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 < Sh z :=
  lt_of_lt_of_le (by norm_num) (Sh_ge h0 h1)

theorem row_eq {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (x : Fin 3) : row z x = Ph z x / Sh z := by
  have hD := D_pos z
  have hS := Sh_pos h0 h1
  rw [row]
  fin_cases x <;> simp [Ph, S_eq, f] <;> field_simp <;> ring

theorem out_eq {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : out z 0 = Qh z / Sh z := by
  have hD := D_pos z
  have hS := Sh_pos h0 h1
  simp [out, Qh, S_eq, f]; field_simp

theorem row_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (x : Fin 3) : 0 ≤ row z x := by
  have hS := S_pos h0 h1
  have hf := f_le h0 h1
  have hf' := f_ge h0 h1
  fin_cases x <;> simp [row] <;> apply div_nonneg <;> nlinarith

theorem row_sum {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : ∑ x, row z x = 1 := by
  have hS := S_pos h0 h1
  simp [Fin.sum_univ_three, row]; field_simp; unfold S; ring

theorem out_bounds {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 1 / 8 ≤ out z 0 ∧ out z 0 ≤ 5 / 8 := by
  have hS := S_pos h0 h1
  have hS1 := S_le h0 h1
  have hS2 := S_ge h0 h1
  have hf := f_le h0 h1
  have hf' := f_ge h0 h1
  simp only [out, Matrix.cons_val_zero]
  constructor
  · rw [le_div_iff₀ hS]; nlinarith
  · rw [div_le_iff₀ hS]; nlinarith

end Release010.Approximate.PR3H
