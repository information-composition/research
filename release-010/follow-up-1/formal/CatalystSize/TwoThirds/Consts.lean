import CatalystSize.TwoThirds.CoreDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Estimates for the constants at `t = i` -/

open Complex

noncomputable section
namespace Release010.TwoThirds

theorem om_norm (m : ℕ) (x : Fin 2) : ‖om m x‖ = 1 := by
  have h1 : (0 : ℝ) < 1 + hh m x ^ 2 := by positivity
  have hsq : ‖om m x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, om_re, om_im]
    field_simp
    ring
  have h0 := norm_nonneg (om m x)
  nlinarith

namespace ConstsAux

theorem hh0 (m : ℕ) : hh m 0 = -vv m := by simp [hh]
theorem hh1 (m : ℕ) : hh m 1 = uu m := by simp [hh]

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem eta_small : eta m ≤ uu m ^ 2 / 2 ^ 200 := by
  have h := eta_le_u8 hm
  have hu := uu_small hm
  have hu0 := (uu_pos hm).le
  have h1 : uu m ≤ 1 := hu.trans (by norm_num)
  have : uu m ^ 8 ≤ uu m ^ 2 := pow_le_pow_of_le_one hu0 h1 (by norm_num)
  have : uu m ^ 8 / 2 ^ 200 ≤ uu m ^ 2 / 2 ^ 200 := by gcongr
  linarith

theorem b1_bounds : 19 / 10 * uu m ≤ (gam m 1).im ∧ (gam m 1).im ≤ 2 * uu m := by
  rw [gam_im, hh1]
  have hu := uu_pos hm
  have hu1 := uu_small hm
  have he := eta_pos hm
  have he1 := eta_lt_one hm
  have hd : 0 < 1 + uu m ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    have : 0 ≤ uu m * (1 / 10 - 19 / 10 * uu m ^ 2 - 2 * eta m) :=
      mul_nonneg hu.le (by nlinarith)
    nlinarith
  · rw [div_le_iff₀ hd]
    nlinarith [mul_pos hu he, pow_pos hu 3]

theorem b0_bounds : -(2 * vv m) ≤ (gam m 0).im ∧ (gam m 0).im ≤ -(19 / 10 * vv m) := by
  rw [gam_im, hh0]
  have hu := vv_pos hm
  have hu1 := vv_small hm
  have he := eta_pos hm
  have he1 := eta_lt_one hm
  have hd : 0 < 1 + (-vv m) ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith [mul_pos hu he, pow_pos hu 3]
  · rw [div_le_iff₀ hd]
    have : 0 ≤ vv m * (1 / 10 - 19 / 10 * vv m ^ 2 - 2 * eta m) :=
      mul_nonneg hu.le (by nlinarith)
    nlinarith

theorem a_bounds (y : Fin 2) :
    0 ≤ (gam m y).re ∧ (gam m y).re ≤ 5 / 2 * hh m y ^ 2 := by
  rw [gam_re]
  have he := eta_pos hm
  have he1 := eta_lt_one hm
  have hd : 0 < 1 + hh m y ^ 2 := by positivity
  have hes : eta m ≤ hh m y ^ 2 / 2 := by
    have := eta_small hm
    have hu := uu_le_ss hm y
    have hu0 := (uu_pos hm).le
    rw [hh_sq hm]
    have : uu m ^ 2 ≤ ss m y ^ 2 := by gcongr
    have : uu m ^ 2 / 2 ^ 200 ≤ uu m ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    linarith
  constructor
  · apply div_nonneg _ hd.le
    have : 0 ≤ hh m y ^ 2 * (2 - eta m) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg (hh m y), mul_nonneg (sq_nonneg (hh m y)) he.le,
      mul_nonneg (sq_nonneg (hh m y)) (sq_nonneg (hh m y))]

theorem gnorm_diff :
    0 ≤ Complex.normSq (gam m 0) - Complex.normSq (gam m 1) ∧
      Complex.normSq (gam m 0) - Complex.normSq (gam m 1) ≤ 4 * (vv m ^ 2 - uu m ^ 2) := by
  have heq : Complex.normSq (gam m 0) - Complex.normSq (gam m 1) =
      (4 - 4 * eta m) * (vv m ^ 2 - uu m ^ 2) / ((1 + uu m ^ 2) * (1 + vv m ^ 2)) := by
    rw [gam_normSq, gam_normSq, Dn, Dn, hh0, hh1]
    field_simp
    ring
  rw [heq]
  have he := eta_pos hm
  have he1 := eta_lt_one hm
  have huv := uu_lt_vv hm
  have hu := uu_pos hm
  have hvu : 0 ≤ vv m ^ 2 - uu m ^ 2 := by nlinarith
  have hd : 1 ≤ (1 + uu m ^ 2) * (1 + vv m ^ 2) := by
    nlinarith [sq_nonneg (uu m), sq_nonneg (vv m), mul_nonneg (sq_nonneg (uu m)) (sq_nonneg (vv m))]
  have hn : 0 ≤ (4 - 4 * eta m) * (vv m ^ 2 - uu m ^ 2) := mul_nonneg (by linarith) hvu
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem gam_ne (y : Fin 2) : gam m y ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.zero_im] at this
  fin_cases y
  · have := (b0_bounds hm).2; have := vv_pos hm; simp at *; linarith
  · have := (b1_bounds hm).1; have := uu_pos hm; simp at *; linarith

theorem gam_sub_ne : gam m 0 - gam m 1 ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.zero_im, Complex.sub_im] at this
  have := (b0_bounds hm).2; have := vv_pos hm; have := (b1_bounds hm).1; have := uu_pos hm
  linarith

theorem th_eq : th m = gam m 0 * gam m 1 / (gam m 0 - gam m 1) := by
  have h0 := gam_ne hm 0
  have h1 := gam_ne hm 1
  have h01 := gam_sub_ne hm
  unfold th rho
  rw [div_sub_div _ _ h1 h0]
  field_simp

theorem PP1_eq : PP m 1 = gam m 0 / (gam m 0 - gam m 1) := by
  have h0 := gam_ne hm 0
  have h1 := gam_ne hm 1
  have h01 := gam_sub_ne hm
  rw [PP, th_eq hm]
  simp only [sg, rho]
  simp
  field_simp

theorem PP0_eq : PP m 0 = -gam m 1 / (gam m 0 - gam m 1) := by
  have h0 := gam_ne hm 0
  have h1 := gam_ne hm 1
  have h01 := gam_sub_ne hm
  rw [PP, th_eq hm]
  simp only [sg, rho]
  simp
  field_simp

end

end ConstsAux

open ConstsAux

theorem PP_sum {m : ℕ} (hm : 2 ^ 128 ≤ m) : PP m 0 + PP m 1 = 1 := by
  have h01 := gam_sub_ne hm
  rw [PP0_eq hm, PP1_eq hm]
  field_simp
  ring

theorem th_gam1 {m : ℕ} (hm : 2 ^ 128 ≤ m) : gam m 1 * PP m 1 = th m := by
  rw [PP1_eq hm, th_eq hm]
  ring

theorem th_gam0 {m : ℕ} (hm : 2 ^ 128 ≤ m) : gam m 0 * PP m 0 = -th m := by
  rw [PP0_eq hm, th_eq hm]
  ring

namespace ConstsAux

theorem pq_real {u v a0 a1 b0 b1 p q : ℝ} (hu : 0 < u) (huv : u < v)
    (hsub : 2 * (v ^ 2 - u ^ 2) ≤ 1 / 1000 * (361 / 100 * (u + v) ^ 2))
    (hb1l : 19 / 10 * u ≤ b1) (hb1u : b1 ≤ 2 * u) (hb0l : -(2 * v) ≤ b0)
    (hb0u : b0 ≤ -(19 / 10 * v)) (ha0l : 0 ≤ a0) (ha0u : a0 ≤ 5 / 2 * v ^ 2)
    (ha1l : 0 ≤ a1) (ha1u : a1 ≤ 5 / 2 * u ^ 2)
    (hdl : 0 ≤ a0 * a0 + b0 * b0 - (a1 * a1 + b1 * b1))
    (hdu : a0 * a0 + b0 * b0 - (a1 * a1 + b1 * b1) ≤ 4 * (v ^ 2 - u ^ 2))
    (hNp : 0 < (a0 - a1) ^ 2 + (b0 - b1) ^ 2)
    (hre : p * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) = a0 * (a0 - a1) + b0 * (b0 - b1))
    (him : q * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) = b0 * (a0 - a1) - a0 * (b0 - b1)) :
    1 / 2 ≤ p ∧ p ≤ 1 / 2 + 1 / 1000 ∧ 0 ≤ q ∧ q ≤ v := by
  generalize hNdef : (a0 - a1) ^ 2 + (b0 - b1) ^ 2 = N at *
  have hNge : 361 / 100 * (u + v) ^ 2 ≤ N := by
    rw [← hNdef]; nlinarith [sq_nonneg (a0 - a1)]
  have hp : (p - 1 / 2) * N = (a0 * a0 + b0 * b0 - (a1 * a1 + b1 * b1)) / 2 := by
    rw [← hNdef] at hre ⊢; linear_combination hre
  have hq : q * N = a0 * b1 - a1 * b0 := by
    rw [← hNdef] at him ⊢; linear_combination him
  have hv : 0 < v := hu.trans huv
  have hq1 : 0 ≤ a0 * b1 := mul_nonneg ha0l (by linarith)
  have hq2 : a0 * b1 ≤ 5 / 2 * v ^ 2 * (2 * u) :=
    mul_le_mul ha0u hb1u (by linarith) (by positivity)
  have hq3 : 0 ≤ a1 * (-b0) := mul_nonneg ha1l (by linarith)
  have hq4 : a1 * (-b0) ≤ 5 / 2 * u ^ 2 * (2 * v) :=
    mul_le_mul ha1u (by linarith) (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 * N ≤ (p - 1 / 2) * N := by rw [hp]; linarith
    have := le_of_mul_le_mul_right this hNp
    linarith
  · have : (p - 1 / 2) * N ≤ 1 / 1000 * N := by rw [hp]; linarith
    have := le_of_mul_le_mul_right this hNp
    linarith
  · have : 0 * N ≤ q * N := by rw [hq]; linarith
    exact le_of_mul_le_mul_right this hNp
  · have h5 : 5 / 2 * v ^ 2 * (2 * u) + 5 / 2 * u ^ 2 * (2 * v) ≤
        v * (361 / 100 * (u + v) ^ 2) := by
      have h1 : 5 * u ≤ 361 / 100 * (u + v) := by linarith
      have h2 : 0 ≤ v * (u + v) := by positivity
      have := mul_le_mul_of_nonneg_left h1 h2
      nlinarith
    have h6 : v * (361 / 100 * (u + v) ^ 2) ≤ v * N := mul_le_mul_of_nonneg_left hNge hv.le
    have : q * N ≤ v * N := by
      rw [hq]
      have : a0 * b1 - a1 * b0 = a0 * b1 + a1 * (-b0) := by ring
      rw [this]; linarith
    exact le_of_mul_le_mul_right this hNp

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem vsq_sub : 2 * (vv m ^ 2 - uu m ^ 2) ≤ 1 / 1000 * (361 / 100 * (uu m + vv m) ^ 2) := by
  have hu := uu_pos hm
  have huv := uu_lt_vv hm
  have hus := uu_small hm
  have hw : vv m - uu m ≤ uu m / 2 ^ 96 := by
    rw [vv_sub hm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : uu m * 2 ^ 64 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hus (show (0:ℝ) ≤ 2 ^ 64 by positivity)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    have h2 : uu m ^ 2 * 2 ^ 96 = (uu m * 2 ^ 64) * uu m * 2 ^ 32 := by ring
    rw [h2]
    have := mul_le_mul_of_nonneg_right this hu.le
    nlinarith
  have h1 : vv m ^ 2 - uu m ^ 2 = (vv m - uu m) * (uu m + vv m) := by ring
  have h2 : (vv m - uu m) * (uu m + vv m) ≤ uu m / 2 ^ 96 * (uu m + vv m) :=
    mul_le_mul_of_nonneg_right hw (by linarith)
  have h3 : uu m / 2 ^ 96 * (uu m + vv m) ≤ (uu m + vv m) / 2 ^ 96 * (uu m + vv m) :=
    mul_le_mul_of_nonneg_right (by gcongr; linarith) (by linarith)
  have h4 : 0 ≤ (uu m + vv m) ^ 2 := sq_nonneg _
  rw [h1]
  nlinarith

theorem P1_bounds : 1 / 2 ≤ (PP m 1).re ∧ (PP m 1).re ≤ 1 / 2 + 1 / 1000 ∧
    0 ≤ (PP m 1).im ∧ (PP m 1).im ≤ vv m := by
  have hN : Complex.normSq (gam m 0 - gam m 1) =
      ((gam m 0).re - (gam m 1).re) ^ 2 + ((gam m 0).im - (gam m 1).im) ^ 2 := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
  have hNp : 0 < Complex.normSq (gam m 0 - gam m 1) := Complex.normSq_pos.mpr (gam_sub_ne hm)
  have hre : (PP m 1).re * Complex.normSq (gam m 0 - gam m 1) =
      (gam m 0).re * ((gam m 0).re - (gam m 1).re) +
        (gam m 0).im * ((gam m 0).im - (gam m 1).im) := by
    rw [PP1_eq hm, Complex.div_re]; field_simp; simp only [Complex.sub_re, Complex.sub_im]
  have him : (PP m 1).im * Complex.normSq (gam m 0 - gam m 1) =
      (gam m 0).im * ((gam m 0).re - (gam m 1).re) -
        (gam m 0).re * ((gam m 0).im - (gam m 1).im) := by
    rw [PP1_eq hm, Complex.div_im]; field_simp; simp only [Complex.sub_re, Complex.sub_im]
  obtain ⟨hb1l, hb1u⟩ := b1_bounds hm
  obtain ⟨hb0l, hb0u⟩ := b0_bounds hm
  obtain ⟨ha0l, ha0u⟩ := a_bounds hm 0
  obtain ⟨ha1l, ha1u⟩ := a_bounds hm 1
  rw [hh0, neg_sq] at ha0u
  rw [hh1] at ha1u
  obtain ⟨hdl, hdu⟩ := gnorm_diff hm
  rw [Complex.normSq_apply, Complex.normSq_apply] at hdl hdu
  rw [hN] at hNp hre him
  exact pq_real (uu_pos hm) (uu_lt_vv hm) (vsq_sub hm) hb1l hb1u hb0l hb0u ha0l ha0u ha1l ha1u
    hdl hdu hNp hre him

end

end ConstsAux

namespace ConstsAux

theorem leak_gen (w : ℂ) (R : ℝ) (hR : 0 < R) (hw : ‖w‖ = R) (hre : 0 ≤ w.re) :
    R - w.re ≤ w.im ^ 2 / R := by
  have h := Complex.sq_norm_sub_sq_re w
  rw [hw] at h
  have hle : w.re ≤ R := hw ▸ Complex.re_le_norm w
  rw [le_div_iff₀ hR]
  nlinarith

theorem leak_real {c s X q v Ra Rb : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 2 * v) (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 4) (hq0 : 0 ≤ q) (hq1 : q ≤ v)
    (hRa : 49 / 100 ≤ Ra) (hRb : 49 / 100 ≤ Rb) :
    ((c * q - s * X) / Ra) ^ 2 / Rb ≤ 64 * v ^ 2 := by
  have hv : 0 ≤ v := hq0.trans hq1
  have h1 : c * q ≤ v := by nlinarith
  have h2 : s * X ≤ v / 2 := by nlinarith
  have h3 : 0 ≤ c * q := mul_nonneg hc0 hq0
  have h4 : 0 ≤ s * X := mul_nonneg hs0 hX0
  have h5 : (c * q - s * X) ^ 2 ≤ v ^ 2 := by nlinarith
  have hRa0 : 0 < Ra := by linarith
  have hRb0 : 0 < Rb := by linarith
  rw [div_pow, div_div, div_le_iff₀ (by positivity)]
  have : 1 / 16 ≤ Ra ^ 2 * Rb := by
    have : (49 / 100 : ℝ) ^ 2 ≤ Ra ^ 2 := by gcongr
    nlinarith
  nlinarith

theorem abs_le_sin {x : ℝ} (h : |x| ≤ Real.pi / 2) : |x| ≤ Real.pi / 2 * |Real.sin x| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    have h1 := Real.mul_le_sin hx h
    have h2 : 0 ≤ Real.sin x := le_trans (by positivity) h1
    rw [abs_of_nonneg h2]
    calc x = Real.pi / 2 * (2 / Real.pi * x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [abs_of_neg hx] at h ⊢
    have h1 := Real.mul_le_sin (by linarith : 0 ≤ -x) h
    rw [Real.sin_neg] at h1
    have h2 : 0 ≤ -Real.sin x := le_trans (mul_nonneg (by positivity) (by linarith)) h1
    rw [abs_of_nonpos (by linarith : Real.sin x ≤ 0)]
    calc -x = Real.pi / 2 * (2 / Real.pi * -x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem conj_nu (m : ℕ) (x : Fin 2) :
    (starRingEnd ℂ) (nu m x) =
      (starRingEnd ℂ) (om m x) * (starRingEnd ℂ) (PP m x) / (RR m x : ℂ) := by
  rw [nu, map_div₀, map_mul, Complex.conj_ofReal]

theorem PP_mul_conj (m : ℕ) (x : Fin 2) :
    (starRingEnd ℂ) (PP m x) * PP m x = ((RR m x ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

theorem om_conj_mul (m : ℕ) (x : Fin 2) : (starRingEnd ℂ) (om m x) * om m x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, om_norm]
  simp

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem P0_eq : PP m 0 = 1 - PP m 1 := by
  rw [← PP_sum hm]; ring

theorem P0_re : (PP m 0).re = 1 - (PP m 1).re := by
  rw [P0_eq hm, Complex.sub_re, Complex.one_re]

theorem P0_im : (PP m 0).im = -(PP m 1).im := by
  rw [P0_eq hm, Complex.sub_im, Complex.one_im, zero_sub]

omit hm in
theorem RR_sq (x : Fin 2) : RR m x ^ 2 = (PP m x).re ^ 2 + (PP m x).im ^ 2 := by
  rw [RR, Complex.sq_norm, Complex.normSq_apply]; ring

theorem q_small : (PP m 1).im ≤ 1 / 100 := by
  have := (P1_bounds hm).2.2.2
  have := vv_small hm
  have : (1 : ℝ) / 2 ^ 63 ≤ 1 / 100 := by norm_num
  linarith

theorem om0_bounds : 0 ≤ (om m 0).re ∧ (om m 0).re ≤ 1 ∧ 0 ≤ (om m 0).im ∧
    (om m 0).im ≤ 2 * vv m := by
  rw [om_re, om_im, hh0]
  have hv := vv_pos hm
  have hv1 := vv_small hm
  have hd : 0 < 1 + (-vv m) ^ 2 := by positivity
  refine ⟨div_nonneg (by nlinarith) hd.le, ?_, div_nonneg (by linarith) hd.le, ?_⟩
  · rw [div_le_one hd]; nlinarith [sq_nonneg (vv m)]
  · rw [div_le_iff₀ hd]; nlinarith [pow_pos hv 3]

theorem om1_bounds : 0 ≤ (om m 1).re ∧ (om m 1).re ≤ 1 ∧ 0 ≤ -(om m 1).im ∧
    -(om m 1).im ≤ 2 * vv m := by
  rw [om_re, om_im, hh1]
  have hv := uu_pos hm
  have hv1 := uu_small hm
  have huv := uu_lt_vv hm
  have hd : 0 < 1 + uu m ^ 2 := by positivity
  refine ⟨div_nonneg (by nlinarith) hd.le, ?_, ?_, ?_⟩
  · rw [div_le_one hd]; nlinarith [sq_nonneg (uu m)]
  · rw [neg_div', neg_mul, neg_neg]; exact div_nonneg (by linarith) hd.le
  · rw [neg_div', neg_mul, neg_neg, div_le_iff₀ hd]; nlinarith [pow_pos hv 3]

theorem X_bounds : 0 ≤ (1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2 ∧
    (1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2 ≤ 1 / 4 := by
  obtain ⟨hp1, hp2, hq0, hq1⟩ := P1_bounds hm
  have hq := q_small hm
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ((PP m 1).re - 1 / 2), sq_nonneg (PP m 1).im]

end

end ConstsAux

open ConstsAux

theorem RR_bounds {m : ℕ} (hm : 2 ^ 128 ≤ m) (x : Fin 2) :
    49 / 100 ≤ RR m x ∧ RR m x ≤ 51 / 100 := by
  obtain ⟨hp1, hp2, hq0, hq1⟩ := P1_bounds hm
  have hq := q_small hm
  have hR0 : 0 ≤ RR m x := norm_nonneg _
  have hsq := RR_sq (m := m) x
  fin_cases x
  · simp only [Fin.zero_eta] at hsq hR0 ⊢
    rw [P0_re hm, P0_im hm] at hsq
    constructor <;> nlinarith
  · simp only [Fin.mk_one] at hsq hR0 ⊢
    constructor <;> nlinarith

theorem nu_norm {m : ℕ} (hm : 2 ^ 128 ≤ m) (x : Fin 2) : ‖nu m x‖ = 1 := by
  have hR : 0 < RR m x := by linarith [(RR_bounds hm x).1]
  rw [nu, norm_div, norm_mul, om_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact div_self hR.ne'

/-- `ν̄_x ω_x P_x = R_x`. -/
theorem nu_om_PP {m : ℕ} (hm : 2 ^ 128 ≤ m) (x : Fin 2) :
    (starRingEnd ℂ) (nu m x) * (om m x * PP m x) = (RR m x : ℂ) := by
  have hR : 0 < RR m x := by linarith [(RR_bounds hm x).1]
  have hR' : (RR m x : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [conj_nu]
  have h1 := PP_mul_conj m x
  have h2 := om_conj_mul m x
  calc (starRingEnd ℂ) (om m x) * (starRingEnd ℂ) (PP m x) / (RR m x : ℂ) * (om m x * PP m x)
      = ((starRingEnd ℂ) (om m x) * om m x) * ((starRingEnd ℂ) (PP m x) * PP m x) /
          (RR m x : ℂ) := by ring
    _ = (RR m x : ℂ) := by rw [h1, h2]; push_cast; field_simp

theorem nu_th0 {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    (starRingEnd ℂ) (nu m 0) * th m = (RR m 0 : ℂ) *
      (((2 * vv m ^ 2 / (1 + vv m ^ 2) - eta m : ℝ) : ℂ) +
        ((2 * vv m / (1 + vv m ^ 2) : ℝ) : ℂ) * I) := by
  have hR : 0 < RR m 0 := by linarith [(RR_bounds hm 0).1]
  have hR' : (RR m 0 : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 := PP_mul_conj m 0
  have h2 := om_conj_mul m 0
  have key : (starRingEnd ℂ) (nu m 0) * th m =
      (RR m 0 : ℂ) * ((1 - (eta m : ℂ)) - (starRingEnd ℂ) (om m 0)) := by
    rw [← neg_neg (th m), ← th_gam0 hm, conj_nu, gam]
    calc (starRingEnd ℂ) (om m 0) * (starRingEnd ℂ) (PP m 0) / (RR m 0 : ℂ) *
          -((1 - (1 - (eta m : ℂ)) * om m 0) * PP m 0)
        = -((starRingEnd ℂ) (om m 0) * (1 - (1 - (eta m : ℂ)) * om m 0) *
            ((starRingEnd ℂ) (PP m 0) * PP m 0) / (RR m 0 : ℂ)) := by ring
      _ = (RR m 0 : ℂ) * -((starRingEnd ℂ) (om m 0) * (1 - (1 - (eta m : ℂ)) * om m 0)) := by
          rw [h1]; push_cast; field_simp
      _ = _ := by
          congr 1
          linear_combination (1 - (eta m : ℂ)) * h2
  rw [key]
  congr 1
  have hd : (1 + vv m ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.conj_re, om_re, hh0, Complex.one_re, Complex.ofReal_re,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.conj_im, om_im, hh0, Complex.one_im, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    field_simp
    ring

theorem nu_th1 {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    (starRingEnd ℂ) (nu m 1) * th m = (RR m 1 : ℂ) *
      (((eta m - 2 * uu m ^ 2 / (1 + uu m ^ 2) : ℝ) : ℂ) +
        ((2 * uu m / (1 + uu m ^ 2) : ℝ) : ℂ) * I) := by
  have hR : 0 < RR m 1 := by linarith [(RR_bounds hm 1).1]
  have hR' : (RR m 1 : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 := PP_mul_conj m 1
  have h2 := om_conj_mul m 1
  have key : (starRingEnd ℂ) (nu m 1) * th m =
      (RR m 1 : ℂ) * ((starRingEnd ℂ) (om m 1) - (1 - (eta m : ℂ))) := by
    rw [← th_gam1 hm, conj_nu, gam]
    calc (starRingEnd ℂ) (om m 1) * (starRingEnd ℂ) (PP m 1) / (RR m 1 : ℂ) *
          ((1 - (1 - (eta m : ℂ)) * om m 1) * PP m 1)
        = (starRingEnd ℂ) (om m 1) * (1 - (1 - (eta m : ℂ)) * om m 1) *
            ((starRingEnd ℂ) (PP m 1) * PP m 1) / (RR m 1 : ℂ) := by ring
      _ = (RR m 1 : ℂ) * ((starRingEnd ℂ) (om m 1) * (1 - (1 - (eta m : ℂ)) * om m 1)) := by
          rw [h1]; push_cast; field_simp
      _ = _ := by
          congr 1
          linear_combination (-(1 - (eta m : ℂ))) * h2
  rw [key]
  congr 1
  have hd : (1 + uu m ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.conj_re, om_re, hh1, Complex.one_re, Complex.ofReal_re,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.conj_im, om_im, hh1, Complex.one_im, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
    field_simp
    ring

/-- Leakage of the wrong input into the projection on `ν₀`. -/
theorem leak0 {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    RR m 1 - ((starRingEnd ℂ) (nu m 0) * PP m 1).re ≤ 64 * vv m ^ 2 := by
  obtain ⟨hp1, hp2, hq0, hq1⟩ := P1_bounds hm
  have hR0 := RR_bounds hm 0
  have hR1 := RR_bounds hm 1
  have hR0p : 0 < RR m 0 := by linarith [hR0.1]
  have hR1p : 0 < RR m 1 := by linarith [hR1.1]
  obtain ⟨hc0, hc1, hs0, hs1⟩ := om0_bounds hm
  obtain ⟨hX0, hX1⟩ := X_bounds hm
  have hw : (starRingEnd ℂ) (nu m 0) * PP m 1 =
      (starRingEnd ℂ) (om m 0) * ((starRingEnd ℂ) (PP m 0) * PP m 1) / (RR m 0 : ℂ) := by
    rw [conj_nu]; ring
  have hZre : ((starRingEnd ℂ) (PP m 0) * PP m 1).re =
      (1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2 := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, P0_re hm, P0_im hm]; ring
  have hZim : ((starRingEnd ℂ) (PP m 0) * PP m 1).im = (PP m 1).im := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, P0_re hm, P0_im hm]; ring
  have hwre : ((starRingEnd ℂ) (nu m 0) * PP m 1).re =
      ((om m 0).re * ((1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2) +
        (om m 0).im * (PP m 1).im) / RR m 0 := by
    rw [hw, Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, hZre, hZim]
    ring
  have hwim : ((starRingEnd ℂ) (nu m 0) * PP m 1).im =
      ((om m 0).re * (PP m 1).im -
        (om m 0).im * ((1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2)) / RR m 0 := by
    rw [hw, Complex.div_ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, hZre, hZim]
    ring
  have hnorm : ‖(starRingEnd ℂ) (nu m 0) * PP m 1‖ = RR m 1 := by
    rw [norm_mul, Complex.norm_conj, nu_norm hm, one_mul]; rfl
  have hre : 0 ≤ ((starRingEnd ℂ) (nu m 0) * PP m 1).re := by
    rw [hwre]
    exact div_nonneg (add_nonneg (mul_nonneg hc0 hX0) (mul_nonneg hs0 hq0)) hR0p.le
  have h1 := leak_gen _ _ hR1p hnorm hre
  rw [hwim] at h1
  have h2 := leak_real hc0 hc1 hs0 hs1 hX0 hX1 hq0 hq1 hR0.1 hR1.1
  linarith

/-- Leakage of the wrong input into the projection on `ν₁`. -/
theorem leak1 {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    RR m 0 - ((starRingEnd ℂ) (nu m 1) * PP m 0).re ≤ 64 * vv m ^ 2 := by
  obtain ⟨hp1, hp2, hq0, hq1⟩ := P1_bounds hm
  have hR0 := RR_bounds hm 0
  have hR1 := RR_bounds hm 1
  have hR0p : 0 < RR m 0 := by linarith [hR0.1]
  have hR1p : 0 < RR m 1 := by linarith [hR1.1]
  obtain ⟨hc0, hc1, hs0, hs1⟩ := om1_bounds hm
  obtain ⟨hX0, hX1⟩ := X_bounds hm
  have hw : (starRingEnd ℂ) (nu m 1) * PP m 0 =
      (starRingEnd ℂ) (om m 1) * ((starRingEnd ℂ) (PP m 1) * PP m 0) / (RR m 1 : ℂ) := by
    rw [conj_nu]; ring
  have hZre : ((starRingEnd ℂ) (PP m 1) * PP m 0).re =
      (1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2 := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, P0_re hm, P0_im hm]; ring
  have hZim : ((starRingEnd ℂ) (PP m 1) * PP m 0).im = -(PP m 1).im := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, P0_re hm, P0_im hm]; ring
  have hwre : ((starRingEnd ℂ) (nu m 1) * PP m 0).re =
      ((om m 1).re * ((1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2) +
        (-(om m 1).im) * (PP m 1).im) / RR m 1 := by
    rw [hw, Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, hZre, hZim]
    ring
  have hwim : ((starRingEnd ℂ) (nu m 1) * PP m 0).im ^ 2 =
      (((om m 1).re * (PP m 1).im -
        (-(om m 1).im) * ((1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2)) / RR m 1) ^ 2 := by
    rw [hw, Complex.div_ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, hZre, hZim]
    ring
  have hnorm : ‖(starRingEnd ℂ) (nu m 1) * PP m 0‖ = RR m 0 := by
    rw [norm_mul, Complex.norm_conj, nu_norm hm, one_mul]; rfl
  have hre : 0 ≤ ((starRingEnd ℂ) (nu m 1) * PP m 0).re := by
    rw [hwre]
    exact div_nonneg (add_nonneg (mul_nonneg hc0 hX0) (mul_nonneg hs0 hq0)) hR1p.le
  have h1 := leak_gen _ _ hR0p hnorm hre
  rw [hwim] at h1
  have h2 := leak_real hc0 hc1 hs0 hs1 hX0 hX1 hq0 hq1 hR1.1 hR0.1
  linarith

theorem th_norm {m : ℕ} (hm : 2 ^ 128 ≤ m) : ‖th m‖ ≤ 2 * vv m := by
  have hR1 := RR_bounds hm 1
  obtain ⟨hb1l, hb1u⟩ := b1_bounds hm
  obtain ⟨ha1l, ha1u⟩ := a_bounds hm 1
  rw [hh1] at ha1u
  have hu := uu_pos hm
  have hus := uu_small hm
  have huv := uu_lt_vv hm
  rw [← th_gam1 hm, norm_mul]
  have hg : ‖gam m 1‖ ^ 2 ≤ 41 / 10 * uu m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (gam m 1).im * (gam m 1).im ≤ 4 * uu m ^ 2 := by nlinarith
    have h2 : (gam m 1).re ≤ uu m / 10 := by nlinarith
    have h3 : (gam m 1).re * (gam m 1).re ≤ uu m / 10 * (uu m / 10) :=
      mul_le_mul h2 h2 ha1l (by positivity)
    nlinarith
  have hn0 := norm_nonneg (gam m 1)
  have hR0 : 0 ≤ RR m 1 := norm_nonneg _
  change ‖gam m 1‖ * RR m 1 ≤ 2 * vv m
  have hsq : (‖gam m 1‖ * RR m 1) ^ 2 ≤ (2 * vv m) ^ 2 := by
    rw [mul_pow]
    have : RR m 1 ^ 2 ≤ 51 / 100 * (51 / 100) := by nlinarith [hR1.2]
    have := mul_le_mul hg this (sq_nonneg _) (by positivity)
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).mp hsq

/-- The relative phase of the two residue weights is `O(v)`. -/
theorem PP_phase {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    ∃ φ : ℝ, |φ| ≤ 32 * vv m ∧
      PP m 0 = PP m 1 / (RR m 1 : ℂ) * (RR m 0 : ℂ) * Complex.exp ((φ : ℂ) * I) := by
  obtain ⟨hp1, hp2, hq0, hq1⟩ := P1_bounds hm
  have hR0 := RR_bounds hm 0
  have hR1 := RR_bounds hm 1
  have hR0p : 0 < RR m 0 := by linarith [hR0.1]
  have hR1p : 0 < RR m 1 := by linarith [hR1.1]
  have hRR : 0 < RR m 0 * RR m 1 := mul_pos hR0p hR1p
  obtain ⟨hX0, hX1⟩ := X_bounds hm
  have hZre : (PP m 0 * (starRingEnd ℂ) (PP m 1)).re =
      (1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2 := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, P0_re hm, P0_im hm]; ring
  have hZim : (PP m 0 * (starRingEnd ℂ) (PP m 1)).im = -(PP m 1).im := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, P0_re hm, P0_im hm]; ring
  set e : ℂ := PP m 0 * (starRingEnd ℂ) (PP m 1) / ((RR m 0 * RR m 1 : ℝ) : ℂ) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hRR.le]
    exact div_self hRR.ne'
  have here : e.re = ((1 - (PP m 1).re) * (PP m 1).re - (PP m 1).im ^ 2) /
      (RR m 0 * RR m 1) := by
    rw [he, Complex.div_ofReal_re, hZre]
  have heim : e.im = -(PP m 1).im / (RR m 0 * RR m 1) := by
    rw [he, Complex.div_ofReal_im, hZim]
  have hexp : Complex.exp ((Complex.arg e : ℂ) * I) = e := by
    have := Complex.norm_mul_exp_arg_mul_I e
    rw [hen, Complex.ofReal_one, one_mul] at this
    exact this
  refine ⟨Complex.arg e, ?_, ?_⟩
  · have h1 : |Complex.arg e| ≤ Real.pi / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [here]; exact div_nonneg hX0 hRR.le)
    have h2 := abs_le_sin h1
    rw [Complex.sin_arg, hen, div_one, heim, abs_div, abs_neg, abs_of_nonneg hq0,
      abs_of_pos hRR] at h2
    have h3 : (PP m 1).im / (RR m 0 * RR m 1) ≤ 5 * vv m := by
      rw [div_le_iff₀ hRR]
      have : 49 / 100 * (49 / 100) ≤ RR m 0 * RR m 1 :=
        mul_le_mul hR0.1 hR1.1 (by norm_num) hR0p.le
      have hv := vv_pos hm
      nlinarith
    have hpi := Real.pi_le_four
    have hpi0 := Real.pi_pos
    have h4 : 0 ≤ (PP m 1).im / (RR m 0 * RR m 1) := div_nonneg hq0 hRR.le
    have h5 : Real.pi / 2 * ((PP m 1).im / (RR m 0 * RR m 1)) ≤ 2 * (5 * vv m) :=
      mul_le_mul (by linarith) h3 h4 (by norm_num)
    have hv := vv_pos hm
    linarith
  · rw [hexp, he]
    have hc := PP_mul_conj m 1
    have hR0' : (RR m 0 : ℂ) ≠ 0 := by exact_mod_cast hR0p.ne'
    have hR1' : (RR m 1 : ℂ) ≠ 0 := by exact_mod_cast hR1p.ne'
    symm
    calc PP m 1 / (RR m 1 : ℂ) * (RR m 0 : ℂ) *
          (PP m 0 * (starRingEnd ℂ) (PP m 1) / ((RR m 0 * RR m 1 : ℝ) : ℂ))
        = PP m 0 * ((starRingEnd ℂ) (PP m 1) * PP m 1) / ((RR m 1 : ℂ) * (RR m 1 : ℂ)) := by
          push_cast; field_simp
      _ = PP m 0 := by rw [hc]; push_cast; field_simp

end Release010.TwoThirds

#print axioms Release010.TwoThirds.om_norm
#print axioms Release010.TwoThirds.PP_sum
#print axioms Release010.TwoThirds.th_gam1
#print axioms Release010.TwoThirds.th_gam0
#print axioms Release010.TwoThirds.RR_bounds
#print axioms Release010.TwoThirds.nu_norm
#print axioms Release010.TwoThirds.nu_om_PP
#print axioms Release010.TwoThirds.nu_th0
#print axioms Release010.TwoThirds.nu_th1
#print axioms Release010.TwoThirds.leak0
#print axioms Release010.TwoThirds.leak1
#print axioms Release010.TwoThirds.th_norm
#print axioms Release010.TwoThirds.PP_phase
