import CatalystSize.TwoThirds.Defs

/-! # Elementary bounds on the parameters for `m ≥ 2^128` -/

noncomputable section
namespace Release010.TwoThirds

theorem cst_pos : 0 < cst := by unfold cst; positivity

theorem cst_eq : cst = 1 / 2 ^ 320 := by
  unfold cst; rw [zpow_neg, one_div]; norm_cast

theorem cst_le : cst ≤ 1 / 2 ^ 200 := by
  rw [cst_eq]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem m_pos : (0 : ℝ) < m := by
  have : (0 : ℕ) < m := lt_of_lt_of_le (by positivity) hm
  exact_mod_cast this

theorem m_ge : (2 : ℝ) ^ 128 ≤ m := by exact_mod_cast hm

theorem uu_pos : 0 < uu m := by
  unfold uu; have := m_pos hm; positivity

theorem uu_sq : uu m ^ 2 = 1 / m := by
  unfold uu
  rw [div_pow, Real.sq_sqrt (m_pos hm).le, one_pow]

theorem inv_m_eq : 1 / (m : ℝ) = uu m ^ 2 := (uu_sq hm).symm

theorem uu_le : uu m ≤ 2 ^ (-64 : ℤ) := by
  have h1 := uu_pos hm
  have h2 : uu m ^ 2 ≤ ((2 : ℝ) ^ (-64 : ℤ)) ^ 2 := by
    rw [uu_sq hm, ← zpow_natCast, ← zpow_mul]
    norm_num
    rw [inv_le_comm₀ (m_pos hm) (by norm_num)]
    have := m_ge hm
    norm_num at this ⊢
    exact this
  exact (pow_le_pow_iff_left₀ h1.le (by positivity) (by norm_num)).mp h2

theorem uu_small : uu m ≤ 1 / 2 ^ 64 := by
  have := uu_le hm
  rw [zpow_neg] at this
  simpa using this

theorem vv_eq : vv m = uu m + uu m ^ 2 / 2 ^ 32 := by
  unfold vv
  rw [uu_sq hm]
  field_simp

theorem uu_lt_vv : uu m < vv m := by
  rw [vv_eq hm]; have := uu_pos hm; have : 0 < uu m ^ 2 / 2 ^ 32 := by positivity
  linarith

theorem vv_pos : 0 < vv m := (uu_pos hm).trans (uu_lt_vv hm)

theorem vv_le : vv m ≤ uu m * (1 + 1 / 2 ^ 96) := by
  rw [vv_eq hm]
  have h := uu_small hm
  have h0 := uu_pos hm
  nlinarith

theorem vv_le_two : vv m ≤ 2 * uu m := by
  have := vv_le hm; have := uu_pos hm; nlinarith

theorem vv_small : vv m ≤ 1 / 2 ^ 63 := by
  have := vv_le_two hm; have := uu_small hm; linarith

theorem vv_sub : vv m - uu m = uu m ^ 2 / 2 ^ 32 := by rw [vv_eq hm]; ring

theorem eta_eq : eta m = cst * uu m ^ 8 := by
  unfold eta
  have h : uu m ^ 8 = (uu m ^ 2) ^ 4 := by ring
  rw [h, uu_sq hm]; field_simp

theorem eta_pos : 0 < eta m := by
  unfold eta; have := m_pos hm; have := cst_pos; positivity

theorem dlt_eq : dlt m = cst * uu m ^ 3 := by
  unfold dlt
  have h : uu m ^ 3 = uu m * uu m ^ 2 := by ring
  rw [h, uu_sq hm]; field_simp

theorem dlt_pos : 0 < dlt m := by
  rw [dlt_eq hm]; have := cst_pos; have := uu_pos hm; positivity

end

end Release010.TwoThirds
