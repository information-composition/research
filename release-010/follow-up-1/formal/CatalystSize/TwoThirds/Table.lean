import CatalystSize.TwoThirds.Poly

/-! # Closed forms and bounds for the physical table

`1/γ_y` has the exact real and imaginary parts
`ρ_r = (η + h²(2-η))/D`, `ρ_i = -2h(1-η)/D`, `D = η² + h²(2-η)²`. -/

open Complex

noncomputable section
namespace Release010.TwoThirds

/-- `D = η² + h²(2-η)²`. -/
def Dn (m : ℕ) (y : Fin 2) : ℝ := eta m ^ 2 + hh m y ^ 2 * (2 - eta m) ^ 2

theorem om_re (m : ℕ) (y : Fin 2) :
    (om m y).re = (1 - hh m y ^ 2) / (1 + hh m y ^ 2) := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  simp [om, Complex.div_re, Complex.normSq_apply]
  field_simp
  ring

theorem om_im (m : ℕ) (y : Fin 2) :
    (om m y).im = -2 * hh m y / (1 + hh m y ^ 2) := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  simp [om, Complex.div_im, Complex.normSq_apply]
  field_simp
  ring

theorem gam_re (m : ℕ) (y : Fin 2) :
    (gam m y).re = (eta m + hh m y ^ 2 * (2 - eta m)) / (1 + hh m y ^ 2) := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [gam, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im]
  field_simp
  ring

theorem gam_im (m : ℕ) (y : Fin 2) :
    (gam m y).im = 2 * hh m y * (1 - eta m) / (1 + hh m y ^ 2) := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [gam, Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.sub_im,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im]
  field_simp
  ring

theorem gam_normSq (m : ℕ) (y : Fin 2) :
    Complex.normSq (gam m y) = Dn m y / (1 + hh m y ^ 2) := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  rw [Complex.normSq_apply, gam_re, gam_im, Dn]
  field_simp
  ring

theorem hh_eq (m : ℕ) (y : Fin 2) : hh m y = sg y * ss m y := by
  fin_cases y <;> simp [hh, sg, ss]

theorem sg_sq (y : Fin 2) : sg y ^ 2 = 1 := by
  fin_cases y <;> simp [sg]

theorem sg_abs (y : Fin 2) : |sg y| = 1 := by
  fin_cases y <;> simp [sg]

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem hh_ne (y : Fin 2) : hh m y ≠ 0 := by
  fin_cases y
  · simp [hh]; exact (vv_pos hm).ne'
  · simp [hh]; exact (uu_pos hm).ne'

theorem ss_pos (y : Fin 2) : 0 < ss m y := by
  fin_cases y
  · simp [ss]; exact vv_pos hm
  · simp [ss]; exact uu_pos hm

theorem hh_sq (y : Fin 2) : hh m y ^ 2 = ss m y ^ 2 := by
  rw [hh_eq, mul_pow, sg_sq, one_mul]

theorem uu_le_ss (y : Fin 2) : uu m ≤ ss m y := by
  fin_cases y
  · simp [ss]; exact (uu_lt_vv hm).le
  · simp [ss]

theorem ss_le_vv (y : Fin 2) : ss m y ≤ vv m := by
  fin_cases y
  · simp [ss]
  · simp [ss]; exact (uu_lt_vv hm).le

theorem ss_small (y : Fin 2) : ss m y ≤ 1 / 2 ^ 63 := (ss_le_vv hm y).trans (vv_small hm)

theorem eta_le_u8 : eta m ≤ uu m ^ 8 / 2 ^ 200 := by
  rw [eta_eq hm, cst_eq]
  have h : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hu : 0 ≤ uu m ^ 8 := by have := uu_pos hm; positivity
  calc 1 / 2 ^ 320 * uu m ^ 8 ≤ 1 / 2 ^ 200 * uu m ^ 8 := mul_le_mul_of_nonneg_right h hu
    _ = _ := by ring

theorem eta_le_ss (y : Fin 2) : eta m ≤ ss m y ^ 8 / 2 ^ 200 := by
  refine (eta_le_u8 hm).trans ?_
  gcongr
  · exact (uu_pos hm).le
  · exact uu_le_ss hm y

theorem eta_lt_one : eta m < 1 / 1000 := by
  have h := eta_le_u8 hm
  have hu := uu_small hm
  have hu0 := (uu_pos hm).le
  have h1 : uu m ≤ 1 := hu.trans (by norm_num)
  have : uu m ^ 8 ≤ 1 := pow_le_one₀ hu0 h1
  have : uu m ^ 8 / 2 ^ 200 ≤ 1 / 2 ^ 200 := by gcongr
  have : (1 : ℝ) / 2 ^ 200 < 1 / 1000 := by norm_num
  linarith

theorem Dn_pos (y : Fin 2) : 0 < Dn m y := by
  unfold Dn
  have := hh_ne hm y
  have h2 : 0 < 2 - eta m := by have := eta_lt_one hm; linarith
  positivity

theorem Dn_ge (y : Fin 2) : 3 * ss m y ^ 2 ≤ Dn m y := by
  unfold Dn
  rw [hh_sq hm]
  have h1 := eta_lt_one hm
  have h0 := (eta_pos hm).le
  have : 3 ≤ (2 - eta m) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (eta m), sq_nonneg (ss m y)]

theorem rho_re_eq (y : Fin 2) :
    (rho m y).re = (eta m + hh m y ^ 2 * (2 - eta m)) / Dn m y := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  have hD := (Dn_pos hm y).ne'
  rw [rho, one_div, Complex.inv_re, gam_normSq, gam_re]
  field_simp

theorem rho_im_eq (y : Fin 2) :
    (rho m y).im = -(2 * hh m y * (1 - eta m)) / Dn m y := by
  have h1 : (1 + hh m y ^ 2 : ℝ) ≠ 0 := by positivity
  have hD := (Dn_pos hm y).ne'
  rw [rho, one_div, Complex.inv_im, gam_normSq, gam_im]
  field_simp

/-- `ρ_r - 1/2 = η(2-η)(1+h²)/(2D)`. -/
theorem rho_re_sub (y : Fin 2) :
    (rho m y).re - 1 / 2 = eta m * (2 - eta m) * (1 + hh m y ^ 2) / (2 * Dn m y) := by
  have hD := (Dn_pos hm y).ne'
  rw [rho_re_eq hm]
  unfold Dn at hD ⊢
  field_simp
  ring

/-- `h ρ_i + 1/2 = η²(1+h²)/(2D)`. -/
theorem rho_im_add (y : Fin 2) :
    hh m y * (rho m y).im + 1 / 2 = eta m ^ 2 * (1 + hh m y ^ 2) / (2 * Dn m y) := by
  have hD := (Dn_pos hm y).ne'
  rw [rho_im_eq hm]
  unfold Dn at hD ⊢
  field_simp
  ring

/-- A crude smallness constant for the corrections. -/
theorem rho_re_bounds (y : Fin 2) :
    1 / 2 ≤ (rho m y).re ∧ (rho m y).re ≤ 1 / 2 + eta m / ss m y ^ 2 := by
  have h := rho_re_sub hm y
  have hD := Dn_pos hm y
  have hD3 := Dn_ge hm y
  have hs := ss_pos hm y
  have he := eta_pos hm
  have he1 := eta_lt_one hm
  have hs1 := ss_small hm y
  have hnum : 0 ≤ eta m * (2 - eta m) * (1 + hh m y ^ 2) := by
    have : 0 ≤ 2 - eta m := by linarith
    positivity
  constructor
  · have : 0 ≤ eta m * (2 - eta m) * (1 + hh m y ^ 2) / (2 * Dn m y) := by positivity
    linarith
  · have hle : eta m * (2 - eta m) * (1 + hh m y ^ 2) / (2 * Dn m y) ≤ eta m / ss m y ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hh_sq hm]
      have hs2 : ss m y ^ 2 ≤ 1 := by nlinarith
      have : (2 - eta m) * (1 + ss m y ^ 2) ≤ 6 := by nlinarith
      have : eta m * ((2 - eta m) * (1 + ss m y ^ 2)) * ss m y ^ 2 ≤
          eta m * 6 * ss m y ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left this he.le
      nlinarith
    linarith

theorem rho_im_bounds (y : Fin 2) :
    -(1 / 2) ≤ hh m y * (rho m y).im ∧
      hh m y * (rho m y).im ≤ -(1 / 2) + eta m ^ 2 / ss m y ^ 2 := by
  have h := rho_im_add hm y
  have hD := Dn_pos hm y
  have hD3 := Dn_ge hm y
  have hs := ss_pos hm y
  have he := eta_pos hm
  have hs1 := ss_small hm y
  constructor
  · have : 0 ≤ eta m ^ 2 * (1 + hh m y ^ 2) / (2 * Dn m y) := by positivity
    linarith
  · have hle : eta m ^ 2 * (1 + hh m y ^ 2) / (2 * Dn m y) ≤ eta m ^ 2 / ss m y ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hh_sq hm]
      have hs2 : ss m y ^ 2 ≤ 1 := by nlinarith
      have : eta m ^ 2 * (1 + ss m y ^ 2) * ss m y ^ 2 ≤ eta m ^ 2 * 2 * ss m y ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      nlinarith
    linarith

theorem YY_abs (y : Fin 2) : |YY m y| ≤ eta m / (4 * ss m y) := by
  have he := eta_pos hm
  fin_cases y
  · show |eta m / (16 * vv m)| ≤ eta m / (4 * vv m)
    have hv := vv_pos hm
    rw [abs_of_pos (div_pos he (by linarith))]
    apply div_le_div_of_nonneg_left he.le (by linarith) (by linarith)
  · show |-eta m / (4 * uu m)| ≤ eta m / (4 * uu m)
    have hu := uu_pos hm
    rw [abs_div, abs_neg, abs_of_pos he, abs_of_pos (by linarith)]

/-- `|Y t| ≤ η/4` for `|t| ≤ u`, so the real poles are far away. -/
theorem YY_t_small (y : Fin 2) {t : ℝ} (ht : |t| ≤ uu m) : |YY m y * t| ≤ eta m / 4 := by
  have h := YY_abs hm y
  have hs := ss_pos hm y
  have hus := uu_le_ss hm y
  have he := eta_pos hm
  rw [abs_mul]
  calc |YY m y| * |t| ≤ eta m / (4 * ss m y) * ss m y :=
        mul_le_mul h (ht.trans hus) (abs_nonneg _) (by positivity)
    _ = eta m / 4 := by field_simp

theorem ell_pos (y : Fin 2) {t : ℝ} (ht : |t| ≤ uu m) : 1 - 2 * eta m ≤ 1 - YY m y * t := by
  have h := YY_t_small hm y ht
  have he := eta_pos hm
  have := le_abs_self (YY m y * t)
  linarith

theorem ell_ne (y : Fin 2) {t : ℝ} (ht : |t| ≤ uu m) : 1 - YY m y * t ≠ 0 := by
  have h := ell_pos hm y ht
  have := eta_lt_one hm
  have : 0 < 1 - 2 * eta m := by norm_num at this; linarith
  linarith


theorem ell_ge_half (y : Fin 2) {t : ℝ} (ht : |t| ≤ uu m) : 1 / 2 ≤ 1 - YY m y * t := by
  have h := ell_pos hm y ht
  have := eta_lt_one hm
  linarith

theorem ell_le (y : Fin 2) {t : ℝ} (ht : |t| ≤ uu m) : 1 - YY m y * t ≤ 1 + eta m / 4 := by
  have h := YY_t_small hm y ht
  have := neg_abs_le (YY m y * t)
  linarith

/-- `A_y = off_y + t φ_y(t)`. -/
def phi (m : ℕ) (y : Fin 2) (t : ℝ) : ℝ :=
  1 / (4 * hh m y * (1 - YY m y * t)) -
    sg y * ((rho m y).re + t * (rho m y).im) / (8 * (1 + t ^ 2))

omit hm in
theorem AA_eq_phi (y : Fin 2) (t : ℝ) : AA m y t = off y + t * phi m y t := by
  unfold AA phi
  ring

theorem hphi_eq (y : Fin 2) (t : ℝ) (ht : |t| ≤ uu m) :
    hh m y * phi m y t = 1 / (4 * (1 - YY m y * t)) -
      (ss m y * (rho m y).re + sg y * t * (hh m y * (rho m y).im)) / (8 * (1 + t ^ 2)) := by
  have hh0 := hh_ne hm y
  have hl := ell_ne hm y ht
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have hsgh : hh m y * sg y = ss m y := by
    rw [hh_eq]; linear_combination ss m y * sg_sq y
  unfold phi
  rw [mul_sub]
  congr 1
  · field_simp
  · have : hh m y * (sg y * ((rho m y).re + t * (rho m y).im) / (8 * (1 + t ^ 2))) =
        (hh m y * sg y * (rho m y).re + sg y * t * (hh m y * (rho m y).im)) /
          (8 * (1 + t ^ 2)) := by ring
    rw [this, hsgh]

theorem hphi_bound (y : Fin 2) (t : ℝ) (ht : |t| ≤ uu m) :
    |hh m y * phi m y t - 1 / 4| ≤ 1 / 2 ^ 60 := by
  rw [hphi_eq hm y t ht]
  have hl1 := ell_ge_half hm y ht
  have hl2 := ell_le hm y ht
  have he := eta_pos hm
  have he1 := eta_lt_one hm
  have hel : eta m ≤ 1 / 2 ^ 70 := by
    have h := eta_le_u8 hm
    have hu := uu_small hm
    have hu0 := (uu_pos hm).le
    have h1 : uu m ≤ 1 := hu.trans (by norm_num)
    have : uu m ^ 8 ≤ 1 := pow_le_one₀ hu0 h1
    have : uu m ^ 8 / 2 ^ 200 ≤ 1 / 2 ^ 200 := by gcongr
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 70 := by norm_num
    linarith
  have hs := ss_pos hm y
  have hs1 := ss_small hm y
  have hu1 := uu_small hm
  have ⟨hr1, hr2⟩ := rho_re_bounds hm y
  have ⟨hi1, hi2⟩ := rho_im_bounds hm y
  have hes : eta m / ss m y ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := eta_le_ss hm y
    have h8 : ss m y ^ 8 ≤ ss m y ^ 2 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have : ss m y ^ 8 / 2 ^ 200 ≤ ss m y ^ 8 := by
      apply div_le_self (by positivity) (by norm_num)
    linarith
  have hes2 : eta m ^ 2 / ss m y ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := eta_le_ss hm y
    have h8 : ss m y ^ 8 ≤ ss m y ^ 2 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have : ss m y ^ 8 / 2 ^ 200 ≤ ss m y ^ 8 := by
      apply div_le_self (by positivity) (by norm_num)
    nlinarith
  have hrho : |(rho m y).re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hrhoi : |hh m y * (rho m y).im| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have htu : |t| ≤ 1 / 2 ^ 64 := ht.trans hu1
  have hnum : |ss m y * (rho m y).re + sg y * t * (hh m y * (rho m y).im)| ≤ 1 / 2 ^ 61 := by
    calc _ ≤ |ss m y * (rho m y).re| + |sg y * t * (hh m y * (rho m y).im)| := abs_add_le _ _
      _ = ss m y * |(rho m y).re| + |t| * |hh m y * (rho m y).im| := by
          rw [abs_mul, abs_mul, abs_mul, sg_abs, abs_of_pos hs, one_mul]
      _ ≤ 1 / 2 ^ 63 * 2 + 1 / 2 ^ 64 * 1 := by gcongr
      _ ≤ 1 / 2 ^ 61 := by norm_num
  have hden : 1 ≤ 8 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
  have hq : |(ss m y * (rho m y).re + sg y * t * (hh m y * (rho m y).im)) / (8 * (1 + t ^ 2))|
      ≤ 1 / 2 ^ 61 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 * (1 + t ^ 2) by positivity)]
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  have hl : |1 / (4 * (1 - YY m y * t)) - 1 / 4| ≤ 1 / 2 ^ 68 := by
    have hpos : 0 < 1 - YY m y * t := by linarith
    have hdiff : 1 / (4 * (1 - YY m y * t)) - 1 / 4 = (YY m y * t) / (4 * (1 - YY m y * t)) := by
      field_simp; ring
    rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (1 - YY m y * t) by linarith)]
    have hyt := YY_t_small hm y ht
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc _ = |(1 / (4 * (1 - YY m y * t)) - 1 / 4) -
        (ss m y * (rho m y).re + sg y * t * (hh m y * (rho m y).im)) / (8 * (1 + t ^ 2))| := by
          ring_nf
    _ ≤ |1 / (4 * (1 - YY m y * t)) - 1 / 4| +
        |(ss m y * (rho m y).re + sg y * t * (hh m y * (rho m y).im)) / (8 * (1 + t ^ 2))| :=
          abs_sub _ _
    _ ≤ 1 / 2 ^ 68 + 1 / 2 ^ 61 := add_le_add hl hq
    _ ≤ 1 / 2 ^ 60 := by norm_num


theorem phi_bounds (y : Fin 2) {t : ℝ} (ht : |t| ≤ uu m) :
    1 / 4 - 1 / 2 ^ 60 ≤ hh m y * phi m y t ∧ hh m y * phi m y t ≤ 1 / 4 + 1 / 2 ^ 60 := by
  have h := abs_le.mp (hphi_bound hm y t ht)
  constructor <;> linarith [h.1, h.2]

theorem AA1_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ uu m / 2) :
    t / (8 * uu m) ≤ AA m 1 t ∧ AA m 1 t ≤ t / uu m := by
  have hu := uu_pos hm
  have hta : |t| ≤ uu m := by rw [abs_of_nonneg ht0]; linarith
  have ⟨h1, h2⟩ := phi_bounds hm 1 hta
  have hh1 : hh m 1 = uu m := by simp [hh]
  rw [hh1] at h1 h2
  rw [AA_eq_phi]
  have hoff : off 1 = 0 := by simp [off]
  rw [hoff, zero_add]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hu]
    nlinarith

theorem AA0_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ uu m / 2) :
    1 - t / vv m ≤ AA m 0 t ∧ AA m 0 t ≤ 1 := by
  have hv := vv_pos hm
  have hu := uu_pos hm
  have hta : |t| ≤ uu m := by rw [abs_of_nonneg ht0]; linarith
  have ⟨h1, h2⟩ := phi_bounds hm 0 hta
  have hh0 : hh m 0 = -vv m := by simp [hh]
  rw [hh0] at h1 h2
  rw [AA_eq_phi]
  have hoff : off 0 = 1 := by simp [off]
  rw [hoff]
  constructor
  · have : t / vv m * (vv m * phi m 0 t) = t * phi m 0 t := by field_simp
    have hq : 0 ≤ t / vv m := by positivity
    nlinarith
  · nlinarith

theorem AA1_pos {t : ℝ} (ht0 : 0 < t) (ht : t ≤ uu m / 2) : 0 < AA m 1 t := by
  have := (AA1_bounds hm ht0.le ht).1
  have hu := uu_pos hm
  have : 0 < t / (8 * uu m) := by positivity
  linarith

theorem AA0_ge {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ uu m / 2) : 1 / 2 ≤ AA m 0 t := by
  have h := (AA0_bounds hm ht0 ht).1
  have hv := vv_pos hm
  have huv := uu_lt_vv hm
  have : t / vv m ≤ 1 / 2 := by
    rw [div_le_iff₀ hv]; linarith
  linarith

theorem SS_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ uu m / 2) :
    3 / 2 ≤ SS m t ∧ SS m t ≤ 3 := by
  have h0 := AA0_bounds hm ht0 ht
  have h0' := AA0_ge hm ht0 ht
  have h1 := AA1_bounds hm ht0 ht
  have hu := uu_pos hm
  have : t / uu m ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith
  have : 0 ≤ t / (8 * uu m) := by positivity
  unfold SS
  constructor <;> linarith [h1.1, h1.2, h0.2]

omit hm in
theorem gg_bounds (y : Fin 2) {t : ℝ} (ht : |t| ≤ 1) : 1 / 4 ≤ gg y t ∧ gg y t ≤ 3 / 4 := by
  unfold gg
  have h8 : |sg y * t / (8 * (1 + t ^ 2))| ≤ 1 / 4 := by
    rw [abs_div, abs_mul, sg_abs, one_mul, abs_of_pos (show (0 : ℝ) < 8 * (1 + t ^ 2) by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  have := abs_le.mp h8
  constructor <;> linarith [this.1, this.2]

omit hm in
theorem gg_sum (t : ℝ) : gg 0 t + gg 1 t = 1 := by
  simp [gg, sg]; ring

theorem node_bounds (k : Fin (8 * m)) : uu m / 4 ≤ node m k ∧ node m k ≤ uu m / 2 := by
  have hu := uu_pos hm
  have hmp := m_pos hm
  have hk : (k : ℝ) + 1 / 2 ≤ 8 * m := by
    have : (k : ℕ) + 1 ≤ 8 * m := k.isLt
    have : ((k : ℕ) : ℝ) + 1 ≤ 8 * (m : ℝ) := by exact_mod_cast this
    linarith
  unfold node
  constructor
  · have : 0 ≤ ((k : ℝ) + 1 / 2) * (uu m / (32 * m)) := by positivity
    linarith
  · have : ((k : ℝ) + 1 / 2) * (uu m / (32 * m)) ≤ 8 * m * (uu m / (32 * m)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have h2 : 8 * (m : ℝ) * (uu m / (32 * m)) = uu m / 4 := by field_simp; ring
    linarith

theorem raw_pos {t : ℝ} (ht0 : 0 < t) (ht : t ≤ uu m / 2) (x : Fin 3) : 0 < raw m t x := by
  fin_cases x
  · show 0 < AA m 0 t; have := AA0_ge hm ht0.le ht; linarith
  · show 0 < AA m 1 t; exact AA1_pos hm ht0 ht
  · show (0 : ℝ) < 1; norm_num

omit hm in
theorem raw_sum (t : ℝ) : ∑ x, raw m t x = SS m t := by
  simp [raw, SS, Fin.sum_univ_three]; ring

theorem rawOut_pos {t : ℝ} (ht0 : 0 < t) (ht : t ≤ uu m / 2) (y : Fin 2) : 0 < rawOut m t y := by
  have hu := uu_small hm
  have hta : |t| ≤ 1 := by rw [abs_of_pos ht0]; linarith [uu_pos hm]
  have hg := (gg_bounds y hta).1
  unfold rawOut
  fin_cases y
  · have := AA0_ge hm ht0.le ht; simp at hg ⊢; linarith
  · have := AA1_pos hm ht0 ht; simp at hg ⊢; linarith

omit hm in
theorem rawOut_sum (t : ℝ) : ∑ y, rawOut m t y = SS m t := by
  simp [rawOut, SS, Fin.sum_univ_two]; linarith [gg_sum t]

theorem tab_positive : PositiveNormalized (tabP m) ∧ PositiveNormalized (tabQ m) := by
  have hu := uu_pos hm
  refine ⟨⟨fun k x => ?_, fun k => ?_⟩, ⟨fun k y => ?_, fun k => ?_⟩⟩ <;>
    obtain ⟨hk1, hk2⟩ := node_bounds hm k <;>
    have hk0 : 0 < node m k := by linarith
  all_goals have hS := (SS_bounds hm hk0.le hk2).1
  · exact div_pos (raw_pos hm hk0 hk2 x) (by linarith)
  · simp only [tabP, pRow, ← Finset.sum_div, raw_sum (m := m)]
    exact div_self (by linarith)
  · exact div_pos (rawOut_pos hm hk0 hk2 y) (by linarith)
  · simp only [tabQ, qRow, ← Finset.sum_div, rawOut_sum (m := m)]
    exact div_self (by linarith)

end

end Release010.TwoThirds
