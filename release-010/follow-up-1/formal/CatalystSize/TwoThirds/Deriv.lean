import CatalystSize.TwoThirds.Table

/-! # Difference quotients of the raw inputs on `[0, u/2]` -/

noncomputable section
namespace Release010.TwoThirds

theorem AA_diff_eq (m : ℕ) (y : Fin 2) {t₁ t₂ : ℝ} (h₁ : 1 - YY m y * t₁ ≠ 0)
    (h₂ : 1 - YY m y * t₂ ≠ 0) (hh0 : hh m y ≠ 0) :
    hh m y * (AA m y t₂ - AA m y t₁) = (t₂ - t₁) * (1 / (4 * ((1 - YY m y * t₁) * (1 - YY m y * t₂))) -
      (ss m y * (rho m y).re * (1 - t₁ * t₂) + sg y * (hh m y * (rho m y).im) * (t₁ + t₂)) /
        (8 * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))) := by
  have hs : hh m y * sg y = ss m y := by
    rw [hh_eq]; linear_combination ss m y * sg_sq y
  have e1 : (1 + t₁ ^ 2) ≠ 0 := by positivity
  have e2 : (1 + t₂ ^ 2) ≠ 0 := by positivity
  have h₁' : 1 - t₁ * YY m y ≠ 0 := by rwa [mul_comm]
  have h₂' : 1 - t₂ * YY m y ≠ 0 := by rwa [mul_comm]
  rw [← hs]
  unfold AA
  field_simp
  ring

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

set_option maxHeartbeats 2000000 in
theorem AA_diff_bounds (y : Fin 2) {t₁ t₂ : ℝ} (h₁ : |t₁| ≤ uu m) (h₂ : |t₂| ≤ uu m)
    (h₁₂ : t₁ < t₂) :
    (t₂ - t₁) / 5 ≤ hh m y * (AA m y t₂ - AA m y t₁) ∧
      hh m y * (AA m y t₂ - AA m y t₁) ≤ 3 * (t₂ - t₁) / 10 := by
  rw [AA_diff_eq m y (ell_ne hm y h₁) (ell_ne hm y h₂) (hh_ne hm y)]
  have l1 := ell_ge_half hm y h₁
  have l1' := ell_pos hm y h₁
  have l2 := ell_ge_half hm y h₂
  have l2' := ell_pos hm y h₂
  have u1 := ell_le hm y h₁
  have u2 := ell_le hm y h₂
  have he := eta_pos hm
  have hel : eta m ≤ 1 / 2 ^ 70 := by
    have h := eta_le_u8 hm
    have hu := uu_small hm
    have hu0 := (uu_pos hm).le
    have h1 : uu m ≤ 1 := hu.trans (by norm_num)
    have : uu m ^ 8 ≤ 1 := pow_le_one₀ hu0 h1
    have : uu m ^ 8 / 2 ^ 200 ≤ 1 / 2 ^ 200 := by gcongr
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 70 := by norm_num
    linarith
  have hu := uu_small hm
  have hu0 := uu_pos hm
  have hs := ss_pos hm y
  have hs1 := ss_small hm y
  have hus := uu_le_ss hm y
  obtain ⟨r1, r2⟩ := rho_re_bounds hm y
  obtain ⟨i1, i2⟩ := rho_im_bounds hm y
  have hr2 : (rho m y).re ≤ 1 := by
    have : eta m / ss m y ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := eta_le_ss hm y
      have : ss m y ^ 8 ≤ ss m y ^ 2 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
      have : ss m y ^ 8 / 2 ^ 200 ≤ ss m y ^ 2 / 2 := by
        have : ss m y ^ 8 / 2 ^ 200 ≤ ss m y ^ 8 := div_le_self (by positivity) (by norm_num)
        nlinarith [sq_nonneg (ss m y)]
      linarith
    linarith
  have hi2 : |hh m y * (rho m y).im| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith
    · have : eta m ^ 2 / ss m y ^ 2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have := eta_le_ss hm y
        have : eta m ^ 2 ≤ eta m := by nlinarith
        have : ss m y ^ 8 / 2 ^ 200 ≤ ss m y ^ 2 := by
          have : ss m y ^ 8 ≤ ss m y ^ 2 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
          have : ss m y ^ 8 / 2 ^ 200 ≤ ss m y ^ 8 := div_le_self (by positivity) (by norm_num)
          linarith
        linarith
      linarith
  have ht1 := abs_le.mp h₁
  have ht2 := abs_le.mp h₂
  have hd : 0 < t₂ - t₁ := by linarith
  -- the correction term
  obtain ⟨c, hc⟩ : ∃ c, c = (ss m y * (rho m y).re * (1 - t₁ * t₂) +
      sg y * (hh m y * (rho m y).im) * (t₁ + t₂)) / (8 * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) := ⟨_, rfl⟩
  rw [← hc]
  have htt : |t₁ * t₂| ≤ 1 := by
    rw [abs_mul]
    have a : |t₁| ≤ 1 := h₁.trans (hu.trans (by norm_num))
    have b : |t₂| ≤ 1 := h₂.trans (hu.trans (by norm_num))
    calc |t₁| * |t₂| ≤ 1 * 1 := mul_le_mul a b (abs_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have a1 : |ss m y * (rho m y).re * (1 - t₁ * t₂)| ≤ 2 * ss m y := by
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (by linarith : (0:ℝ) < (rho m y).re)]
    have h12 : |1 - t₁ * t₂| ≤ 2 := by
      have := abs_le.mp htt
      rw [abs_le]; constructor <;> linarith
    have h3 : (rho m y).re * |1 - t₁ * t₂| ≤ 1 * 2 :=
      mul_le_mul hr2 h12 (abs_nonneg _) zero_le_one
    calc ss m y * (rho m y).re * |1 - t₁ * t₂| = ss m y * ((rho m y).re * |1 - t₁ * t₂|) := by ring
      _ ≤ ss m y * (1 * 2) := mul_le_mul_of_nonneg_left h3 hs.le
      _ = 2 * ss m y := by ring
  have a2 : |sg y * (hh m y * (rho m y).im) * (t₁ + t₂)| ≤ 2 * uu m := by
    rw [abs_mul, abs_mul, sg_abs, one_mul]
    have h12 : |t₁ + t₂| ≤ 2 * uu m := by
      have := abs_add_le t₁ t₂
      linarith
    calc |hh m y * (rho m y).im| * |t₁ + t₂| ≤ 1 * (2 * uu m) :=
          mul_le_mul hi2 h12 (abs_nonneg _) zero_le_one
      _ = 2 * uu m := by ring
  have hnum : |ss m y * (rho m y).re * (1 - t₁ * t₂) + sg y * (hh m y * (rho m y).im) * (t₁ + t₂)| ≤
      8 / 100 := by
    have := abs_add_le (ss m y * (rho m y).re * (1 - t₁ * t₂))
      (sg y * (hh m y * (rho m y).im) * (t₁ + t₂))
    have : (2 : ℝ) * (1 / 2 ^ 63) + 2 * (1 / 2 ^ 64) ≤ 8 / 100 := by norm_num
    linarith
  have hden : 8 ≤ 8 * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
    have : 1 ≤ (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by
      have := sq_nonneg t₁; have := sq_nonneg t₂
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := mul_le_mul (by linarith) (by linarith) zero_le_one
          (by linarith)
    linarith
  have hcb : |c| ≤ 1 / 100 := by
    rw [hc, abs_div, abs_of_pos (by linarith : (0:ℝ) < 8 * ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)))]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hl : 0 < (1 - YY m y * t₁) * (1 - YY m y * t₂) := by
    apply mul_pos <;> linarith
  have hP1 : (1 - YY m y * t₁) * (1 - YY m y * t₂) ≤ 101 / 100 := by
    have h3 : (1 - YY m y * t₁) * (1 - YY m y * t₂) ≤ (1 + eta m / 4) * (1 + eta m / 4) :=
      mul_le_mul u1 u2 (by linarith) (by linarith)
    have h4 : (1 + eta m / 4) * (1 + eta m / 4) ≤ 101 / 100 := by
      have h5 : eta m / 4 ≤ 1 / 1000 := by
        have : (1 : ℝ) / 2 ^ 70 ≤ 4 / 1000 := by norm_num
        linarith
      have h6 : 0 ≤ eta m / 4 := by positivity
      nlinarith [mul_le_mul h5 h5 h6 (by norm_num)]
    exact h3.trans h4
  have hP2 : 99 / 100 ≤ (1 - YY m y * t₁) * (1 - YY m y * t₂) := by
    have h3 : (1 - 2 * eta m) * (1 - 2 * eta m) ≤ (1 - YY m y * t₁) * (1 - YY m y * t₂) :=
      mul_le_mul l1' l2' (by
        have : (1 : ℝ) / 2 ^ 70 ≤ 1 / 4 := by norm_num
        linarith) (by linarith)
    have h4 : 99 / 100 ≤ (1 - 2 * eta m) * (1 - 2 * eta m) := by
      have h5 : 2 * eta m ≤ 1 / 1000 := by
        have : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2000 := by norm_num
        linarith
      have h6 : 0 ≤ 2 * eta m := by positivity
      nlinarith [mul_nonneg h6 h6]
    exact h4.trans h3
  have hq1 : 1 / 4 - 1 / 100 ≤ 1 / (4 * ((1 - YY m y * t₁) * (1 - YY m y * t₂))) := by
    calc (1 : ℝ) / 4 - 1 / 100 ≤ 1 / (4 * (101 / 100)) := by norm_num
      _ ≤ _ := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hq2 : 1 / (4 * ((1 - YY m y * t₁) * (1 - YY m y * t₂))) ≤ 1 / 4 + 1 / 100 := by
    calc 1 / (4 * ((1 - YY m y * t₁) * (1 - YY m y * t₂))) ≤ 1 / (4 * (99 / 100)) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ ≤ 1 / 4 + 1 / 100 := by norm_num
  have hcb' := abs_le.mp hcb
  constructor
  · have h3 : 1 / 5 ≤ 1 / (4 * ((1 - YY m y * t₁) * (1 - YY m y * t₂))) - c := by linarith
    have := mul_le_mul_of_nonneg_left h3 hd.le
    linarith
  · have h3 : 1 / (4 * ((1 - YY m y * t₁) * (1 - YY m y * t₂))) - c ≤ 3 / 10 := by linarith
    have := mul_le_mul_of_nonneg_left h3 hd.le
    linarith

end

end Release010.TwoThirds
