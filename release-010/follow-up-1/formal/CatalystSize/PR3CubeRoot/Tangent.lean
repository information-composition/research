import CatalystSize.PR3CubeRoot.Piece

/-! # One-label retained tangent pieces (section P)

For any affine `l`, the retained coin `β = (a l(1), l(0), l(1))` gives plus output
`a l(z) / S(z)`. With `l` the tangent of `f` at `t`, the error is at most `2 (z-t)²`. -/

open scoped Matrix

noncomputable section
namespace Release010.Approximate.PR3H

/-- The derivative of `f`. -/
def slope (t : ℝ) : ℝ := (11 * t ^ 2 - 10 * t - 5) / (4 * D t ^ 2)

def tline (t z : ℝ) : ℝ := f t + slope t * (z - t)

theorem slope_abs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |slope t| ≤ 1 / 5 := by
  have hD := D_ge t
  have hD2 : 40 ≤ 4 * D t ^ 2 := by nlinarith
  unfold slope
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 4 * D t ^ 2), div_le_iff₀ (by linarith)]
  have e1 : -8 ≤ 11 * t ^ 2 - 10 * t - 5 := by nlinarith [sq_nonneg (t - 5/11)]
  have e2 : 11 * t ^ 2 - 10 * t - 5 ≤ 8 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

theorem tangent_identity (t z : ℝ) :
    f z - tline t z = (z - t) ^ 2 * (-5 * (11 * t ^ 2 * z - 5 * t ^ 2 - 10 * t * z - 10 * t
      - 5 * z + 11) / (4 * D t ^ 2 * D z)) := by
  have ht := D_pos t
  have hz := D_pos z
  unfold tline slope f Nf
  field_simp
  unfold D
  ring

theorem tangent_err {t z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |f z - tline t z| ≤ 2 * (z - t) ^ 2 := by
  rw [tangent_identity, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  gcongr
  have hDt := D_ge t
  have hDz := D_ge z
  have hden : 128 ≤ 4 * D t ^ 2 * D z := by
    have : (16/5:ℝ)^2 ≤ D t ^ 2 := by gcongr
    nlinarith
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 4 * D t ^ 2 * D z), div_le_iff₀ (by linarith)]
  have a1 : 0 ≤ t ^ 2 * z := by positivity
  have a2 : t ^ 2 * z ≤ 1 := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have a3 : t ^ 2 ≤ 1 := by nlinarith
  have a4 : 0 ≤ t * z := by positivity
  have a5 : t * z ≤ 1 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]

/-- The retained tangent piece: one label. -/
theorem good_tangent {ε t h : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh : 2 * h ^ 2 ≤ ε) :
    Good ε (Set.Icc (t - h) (t + h) ∩ Set.Icc 0 1) 1 := by
  have hs := slope_abs ht0 ht1
  rw [abs_le] at hs
  have hf0 := f_ge ht0 ht1
  have hf1 := f_le ht0 ht1
  set l0 := tline t 0
  set l1 := tline t 1
  have hl0 : 0 ≤ l0 ∧ l0 ≤ 1 := by
    simp only [l0, tline]; constructor <;> nlinarith
  have hl1 : 0 ≤ l1 ∧ l1 ≤ 1 := by
    simp only [l1, tline]; constructor <;> nlinarith
  let β : Fin 3 → ℝ := ![l1 / 4, l0, l1]
  have hβ0 : ∀ x, 0 ≤ β x := by intro x; fin_cases x <;> simp [β] <;> linarith
  have hβ1 : ∀ x, β x ≤ 1 := by intro x; fin_cases x <;> simp [β] <;> linarith
  let g : ℝ → ℝ := fun z => ∑ x, row z x * β x
  have hg : ∀ z, 0 ≤ z → z ≤ 1 → g z = tline t z / (4 * S z) := by
    intro z h0 h1
    have hS := S_pos h0 h1
    have hl : tline t z = z * l1 + (1 - z) * l0 := by simp only [l0, l1, tline]; ring
    simp only [g, Fin.sum_univ_three, row, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hl]; field_simp; ring
  refine ⟨Fin 1, inferInstance, by simp, by simp, ⟨?_⟩⟩
  refine ⟨fun y x => if y = 0 then Matrix.of (fun _ _ => β x) else
      Matrix.of (fun _ _ => 1 - β x), fun _ _ => 1, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y x j k; fin_cases y <;> simp [hβ0, hβ1]
  · intro x k; simp [Fin.sum_univ_two]
  · intro z _ j; norm_num
  · intro z _; simp
  · intro z hz
    exact Finset.sum_nonneg fun x _ => mul_nonneg (row_nonneg hz.2.1 hz.2.2 x) (hβ0 x)
  · intro z hz
    calc g z ≤ ∑ x, row z x := Finset.sum_le_sum fun x _ =>
          mul_le_of_le_one_right (row_nonneg hz.2.1 hz.2.2 x) (hβ1 x)
      _ = 1 := row_sum hz.2.1 hz.2.2
  · intro z hz
    obtain ⟨⟨h1, h2⟩, h0, h3⟩ := hz
    have hS := S_pos h0 h3
    have hS4 := S_ge h0 h3
    rw [hg z h0 h3]
    have : tline t z / (4 * S z) - out z 0 = -(f z - tline t z) / (4 * S z) := by
      simp only [out, Matrix.cons_val_zero]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 4 * S z)]
    have he := tangent_err ht0 ht1 h0 h3
    have hzt : (z - t) ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (f z - tline t z)]
  · intro z hz y
    have hsum := row_sum hz.2.1 hz.2.2
    ext j
    fin_cases y
    · simp [g, Matrix.mulVec, dotProduct, Finset.sum_apply]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [g, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, hsum]

end Release010.Approximate.PR3H
