import CatalystSize.TwoThirds.CoreDefs

/-! # Far tilt: subinvariance at the large negative parameters `t = -4uw/η`

At `t = -4uw/η`, `3/2 ≤ w ≤ 16`, all raw inputs are positive, `η A₁ ≈ w/(w-1)` and
`η A₀ ≈ (u/v) w/(1 + (u/v) w/4)`. By the intermediate value theorem the ratio `A₀/A₁` takes
the value `e^τ R₀/R₁`; at that parameter the positive common eigenvector of the raw pencils,
after dividing by `A₁/R₁` and deleting the nonnegative measuring input, is subinvariant. -/

open Polynomial

noncomputable section
namespace Release010.TwoThirds

namespace FarAux

def EE (m : ℕ) (y : Fin 2) (t : ℝ) : ℝ :=
  sg y * t * ((rho m y).re + t * (rho m y).im) / (8 * (1 + t ^ 2))

theorem AA_eq (m : ℕ) (y : Fin 2) (t : ℝ) :
    AA m y t = off y + t / (4 * hh m y * (1 - YY m y * t)) - EE m y t := rfl

theorem EE_cont (m : ℕ) (y : Fin 2) : Continuous (EE m y) := by
  unfold EE
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t; positivity

theorem frac_abs (t : ℝ) : |t / (1 + t ^ 2)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + t ^ 2 by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

theorem inv_abs (t : ℝ) : |1 / (1 + t ^ 2)| ≤ 1 := by
  rw [abs_div, abs_one, abs_of_pos (show (0 : ℝ) < 1 + t ^ 2 by positivity),
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg t]

theorem lin_abs (α β t : ℝ) : |(α * t + β) / (1 + t ^ 2)| ≤ |α| + |β| := by
  have h : (α * t + β) / (1 + t ^ 2) = α * (t / (1 + t ^ 2)) + β * (1 / (1 + t ^ 2)) := by
    field_simp
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := frac_abs t; have := inv_abs t
  have := abs_nonneg α; have := abs_nonneg β
  nlinarith

theorem gg0_abs (t : ℝ) : |gg 0 t| ≤ 1 ∧ |1 - gg 0 t| ≤ 1 := by
  have h : gg 0 t = 1 / 2 - (t / (1 + t ^ 2)) / 8 := by
    simp [gg, sg]; field_simp; ring
  have := abs_le.mp (frac_abs t)
  rw [h]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [this.1, this.2]

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem eta_le_s2 (y : Fin 2) : eta m ≤ ss m y ^ 2 / 2 ^ 200 ∧ ss m y ^ 2 ≤ ss m y := by
  have hs := ss_pos hm y
  have hs1 := ss_small hm y
  have hs1' : ss m y ≤ 1 := hs1.trans (by norm_num)
  have h := eta_le_ss hm y
  have h6 : ss m y ^ 6 ≤ 1 := pow_le_one₀ hs.le hs1'
  have h8 : ss m y ^ 8 ≤ ss m y ^ 2 := by
    have : ss m y ^ 8 = ss m y ^ 2 * ss m y ^ 6 := by ring
    rw [this]; nlinarith [sq_nonneg (ss m y)]
  refine ⟨h.trans (by gcongr), by nlinarith⟩

theorem EE_bound (y : Fin 2) (t : ℝ) : eta m * |EE m y t| ≤ 1 / 1000 := by
  have hs := ss_pos hm y
  have he := eta_pos hm
  have hes := eta_le_s2 hm y
  have ha := rho_re_bounds hm y
  have hb := rho_im_bounds hm y
  set a := (rho m y).re
  set b := (rho m y).im
  have ha0 : 0 < a := by linarith [ha.1]
  have hsb : ss m y * |b| ≤ 1 / 2 := by
    have hh2 : |hh m y * b| ≤ 1 / 2 := by
      rw [abs_le]; constructor
      · linarith [hb.1]
      · have : eta m ^ 2 / ss m y ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : eta m ≤ ss m y ^ 2 := by
            have : ss m y ^ 2 / 2 ^ 200 ≤ ss m y ^ 2 := by
              have : 0 < ss m y ^ 2 := by positivity
              linarith [show ss m y ^ 2 / 2 ^ 200 = ss m y ^ 2 * (1 / 2 ^ 200) by ring,
                mul_le_of_le_one_right this.le (show (1:ℝ) / 2 ^ 200 ≤ 1 by norm_num)]
            linarith [hes.1]
          have hs1 : ss m y ^ 2 ≤ 1 := by nlinarith [ss_small hm y]
          nlinarith
        linarith [hb.2]
    rwa [hh_eq m y, mul_assoc, abs_mul, sg_abs, one_mul, abs_mul, abs_of_pos hs] at hh2
  have ha2 : a ≤ 2 := by
    have : eta m / ss m y ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : ss m y ^ 2 / 2 ^ 200 ≤ ss m y ^ 2 := by
        have : 0 < ss m y ^ 2 := by positivity
        linarith [show ss m y ^ 2 / 2 ^ 200 = ss m y ^ 2 * (1 / 2 ^ 200) by ring,
          mul_le_of_le_one_right this.le (show (1:ℝ) / 2 ^ 200 ≤ 1 by norm_num)]
      linarith [hes.1]
    linarith [ha.2]
  have key : |EE m y t| ≤ (a / 2 + |b|) / 8 := by
    unfold EE
    rw [mul_assoc, abs_div, abs_mul, sg_abs, one_mul,
      abs_of_pos (show (0 : ℝ) < 8 * (1 + t ^ 2) by positivity), div_le_iff₀ (by positivity),
      abs_mul]
    have h1 : |a + t * b| ≤ a + |t| * |b| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos ha0, abs_mul]
    have h2 : |t| * |a + t * b| ≤ |t| * (a + |t| * |b|) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    nlinarith [mul_nonneg ha0.le (sq_nonneg (|t| - 1)), sq_abs t, abs_nonneg b, abs_nonneg t,
      mul_nonneg (abs_nonneg b) (sq_nonneg t)]
  -- η |b| ≤ 1/2
  have heb : eta m * |b| ≤ 1 / 2 := by
    have hes1 : eta m ≤ ss m y := by
      have : ss m y ^ 2 / 2 ^ 200 ≤ ss m y ^ 2 := by
        have : 0 < ss m y ^ 2 := by positivity
        linarith [show ss m y ^ 2 / 2 ^ 200 = ss m y ^ 2 * (1 / 2 ^ 200) by ring,
          mul_le_of_le_one_right this.le (show (1:ℝ) / 2 ^ 200 ≤ 1 by norm_num)]
      linarith [hes.1, hes.2]
    nlinarith [abs_nonneg b]
  have heb' : eta m * |b| ≤ 1 / 2 ^ 200 := by
    have : eta m * |b| ≤ ss m y / 2 ^ 200 * |b| := by
      have : eta m ≤ ss m y / 2 ^ 200 := by
        have := hes.1; have := hes.2
        calc eta m ≤ ss m y ^ 2 / 2 ^ 200 := hes.1
          _ ≤ ss m y / 2 ^ 200 := by gcongr
      exact mul_le_mul_of_nonneg_right this (abs_nonneg b)
    have : ss m y / 2 ^ 200 * |b| = (ss m y * |b|) / 2 ^ 200 := by ring
    have : (ss m y * |b|) / 2 ^ 200 ≤ (1 / 2) / 2 ^ 200 := by gcongr
    linarith [show (1:ℝ) / 2 / 2 ^ 200 ≤ 1 / 2 ^ 200 by norm_num]
  have he1 := eta_lt_one hm
  calc eta m * |EE m y t| ≤ eta m * ((a / 2 + |b|) / 8) := mul_le_mul_of_nonneg_left key he.le
    _ = eta m * a / 16 + eta m * |b| / 8 := by ring
    _ ≤ 1 / 1000 := by
      have : eta m * a ≤ 2 / 1000 := by nlinarith
      have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 1000 := by norm_num
      linarith

theorem YY1_T (w : ℝ) : YY m 1 * (-4 * uu m * w / eta m) = w := by
  have hu := (uu_pos hm).ne'; have he := (eta_pos hm).ne'
  simp [YY]; field_simp

theorem YY0_T (w : ℝ) : YY m 0 * (-4 * uu m * w / eta m) = -(uu m * w) / (4 * vv m) := by
  have hv := (vv_pos hm).ne'; have he := (eta_pos hm).ne'
  simp [YY]; field_simp; ring

theorem AA1_T {w : ℝ} (hw : w ≠ 1) :
    eta m * AA m 1 (-4 * uu m * w / eta m) =
      w / (w - 1) - eta m * EE m 1 (-4 * uu m * w / eta m) := by
  have hu := (uu_pos hm).ne'; have he := (eta_pos hm).ne'
  have hw' : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hw'' : 1 - w ≠ 0 := fun h => hw' (by linarith)
  rw [AA_eq, YY1_T hm]
  simp only [off, hh, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem AA0_T {w : ℝ} (hw : 0 ≤ w) :
    eta m * AA m 0 (-4 * uu m * w / eta m) =
      eta m + 4 * uu m * w / (4 * vv m + uu m * w) - eta m * EE m 0 (-4 * uu m * w / eta m) := by
  have hu := uu_pos hm; have he := (eta_pos hm).ne'; have hv := vv_pos hm
  have h1 : 4 * vv m + uu m * w ≠ 0 := by positivity
  have h2 : 1 - -(uu m * w) / (4 * vv m) ≠ 0 := by
    have : 0 ≤ uu m * w / (4 * vv m) := by positivity
    rw [neg_div]; linarith
  have hx : 1 - -(uu m * w) / (4 * vv m) = (4 * vv m + uu m * w) / (4 * vv m) := by
    field_simp; ring
  rw [AA_eq, YY0_T hm, hx]
  simp only [off, hh, Matrix.cons_val_zero]
  field_simp

theorem cont_T (c : ℝ) : ContinuousOn
    (fun w => AA m 0 (-4 * uu m * w / eta m) - c * AA m 1 (-4 * uu m * w / eta m))
    (Set.Icc (3 / 2) 16) := by
  have hu := uu_pos hm; have he := (eta_pos hm).ne'; have hv := vv_pos hm
  intro w hw
  have hw1 : 3 / 2 ≤ w := hw.1
  apply ContinuousAt.continuousWithinAt
  have d1 : 4 * hh m 1 * (1 - YY m 1 * (-4 * uu m * w / eta m)) ≠ 0 := by
    rw [YY1_T hm]; simp only [hh, Matrix.cons_val_one]
    have : 1 - w < 0 := by linarith
    have : 4 * uu m * (1 - w) < 0 := by nlinarith
    exact this.ne
  have d0 : 4 * hh m 0 * (1 - YY m 0 * (-4 * uu m * w / eta m)) ≠ 0 := by
    rw [YY0_T hm]; simp only [hh, Matrix.cons_val_zero]
    have : 0 ≤ uu m * w / (4 * vv m) := by positivity
    have : 0 < 1 - -(uu m * w) / (4 * vv m) := by rw [neg_div]; linarith
    have : 0 < 4 * vv m * (1 - -(uu m * w) / (4 * vv m)) := by positivity
    intro h; linarith
  have e0 := (EE_cont m 0).continuousAt (x := -4 * uu m * w / eta m)
  have e1 := (EE_cont m 1).continuousAt (x := -4 * uu m * w / eta m)
  simp only [AA_eq]
  apply ContinuousAt.sub
  · apply ContinuousAt.sub
    · apply ContinuousAt.add continuousAt_const
      exact ContinuousAt.div (f := fun x => -4 * uu m * x / eta m)
        (g := fun x => 4 * hh m 0 * (1 - YY m 0 * (-4 * uu m * x / eta m))) (by fun_prop) (by fun_prop) d0
    · exact ContinuousAt.comp (f := fun w => -4 * uu m * w / eta m) e0 (by fun_prop)
  · apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub
    · apply ContinuousAt.add continuousAt_const
      exact ContinuousAt.div (f := fun x => -4 * uu m * x / eta m)
        (g := fun x => 4 * hh m 1 * (1 - YY m 1 * (-4 * uu m * x / eta m))) (by fun_prop) (by fun_prop) d1
    · exact ContinuousAt.comp (f := fun w => -4 * uu m * w / eta m) e1 (by fun_prop)

theorem EE_bound' (y : Fin 2) (t : ℝ) :
    -(1 / 1000) ≤ eta m * EE m y t ∧ eta m * EE m y t ≤ 1 / 1000 := by
  apply abs_le.mp
  rw [abs_mul, abs_of_pos (eta_pos hm)]
  exact EE_bound hm y t


theorem exists_t {c : ℝ} (hc0 : 72 / 100 ≤ c) (hc1 : c ≤ 139 / 100) :
    ∃ t, (Bp m).eval t ≠ 0 ∧ 1 ≤ eta m * AA m 1 t ∧ AA m 0 t = c * AA m 1 t := by
  have hu := uu_pos hm; have he := eta_pos hm; have hv := vv_pos hm
  have hv2 := vv_le_two hm; have huv := uu_lt_vv hm
  have hFc := cont_T hm c
  have he1 := eta_lt_one hm
  have hFa : AA m 0 (-4 * uu m * (3 / 2) / eta m) - c * AA m 1 (-4 * uu m * (3 / 2) / eta m) ≤ 0 := by
    have h1 := AA1_T hm (w := 3 / 2) (by norm_num)
    have h0 := AA0_T hm (w := 3 / 2) (by norm_num)
    have b0 := EE_bound' hm 0 (-4 * uu m * (3 / 2) / eta m)
    have b1 := EE_bound' hm 1 (-4 * uu m * (3 / 2) / eta m)
    have q : 4 * uu m * (3 / 2) / (4 * vv m + uu m * (3 / 2)) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [show (3 / 2 : ℝ) / (3 / 2 - 1) = 3 by norm_num] at h1
    have hx : 3 - 1 / 1000 ≤ eta m * AA m 1 (-4 * uu m * (3 / 2) / eta m) := by linarith
    have hcx : 72 / 100 * (3 - 1 / 1000) ≤ c * (eta m * AA m 1 (-4 * uu m * (3 / 2) / eta m)) :=
      mul_le_mul hc0 hx (by norm_num) (by linarith)
    have : eta m * (AA m 0 (-4 * uu m * (3 / 2) / eta m) -
        c * AA m 1 (-4 * uu m * (3 / 2) / eta m)) ≤ 0 := by
      rw [mul_sub, mul_left_comm (eta m) c]
      linarith
    by_contra hcon; push_neg at hcon
    linarith [mul_pos he hcon]
  have hFb : 0 ≤ AA m 0 (-4 * uu m * 16 / eta m) - c * AA m 1 (-4 * uu m * 16 / eta m) := by
    have h1 := AA1_T hm (w := 16) (by norm_num)
    have h0 := AA0_T hm (w := 16) (by norm_num)
    have b0 := EE_bound' hm 0 (-4 * uu m * 16 / eta m)
    have b1 := EE_bound' hm 1 (-4 * uu m * 16 / eta m)
    have q : 8 / 3 ≤ 4 * uu m * 16 / (4 * vv m + uu m * 16) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [show (16 : ℝ) / (16 - 1) = 16 / 15 by norm_num] at h1
    have hx : eta m * AA m 1 (-4 * uu m * 16 / eta m) ≤ 16 / 15 + 1 / 1000 := by linarith
    have hx0 : 0 ≤ eta m * AA m 1 (-4 * uu m * 16 / eta m) := by linarith
    have hcx : c * (eta m * AA m 1 (-4 * uu m * 16 / eta m)) ≤ 139 / 100 * (16 / 15 + 1 / 1000) :=
      mul_le_mul hc1 hx hx0 (by norm_num)
    have : 0 ≤ eta m * (AA m 0 (-4 * uu m * 16 / eta m) -
        c * AA m 1 (-4 * uu m * 16 / eta m)) := by
      rw [mul_sub, mul_left_comm (eta m) c]
      linarith
    by_contra hcon; push_neg at hcon
    linarith [mul_neg_of_pos_of_neg he hcon]
  obtain ⟨w, hw, hFw⟩ := intermediate_value_Icc (by norm_num : (3 / 2 : ℝ) ≤ 16) hFc ⟨hFa, hFb⟩
  simp only at hFw
  obtain ⟨hw1, hw2⟩ := hw
  have hA1 : 1 ≤ eta m * AA m 1 (-4 * uu m * w / eta m) := by
    have h1 := AA1_T hm (w := w) (by linarith)
    have b1 := EE_bound' hm 1 (-4 * uu m * w / eta m)
    have : 16 / 15 ≤ w / (w - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = -4 * uu m * w / eta m := ⟨_, rfl⟩
  rw [← ht] at hA1 hFw
  have hA1pos : 0 < AA m 1 t := by
    by_contra hcon; push_neg at hcon; nlinarith
  have hA0eq : AA m 0 t = c * AA m 1 t := by linarith
  have hcpos : 0 < c := by linarith
  have hA0pos : 0 < AA m 0 t := by rw [hA0eq]; positivity
  have hBp : (Bp m).eval t ≠ 0 := by
    rw [Bp_eval, ht, YY0_T hm, YY1_T hm]
    have : 0 ≤ uu m * w / (4 * vv m) := by
      have : 0 ≤ w := by linarith
      positivity
    have h0 : 1 - -(uu m * w) / (4 * vv m) ≠ 0 := by rw [neg_div]; intro h; linarith
    have h1 : 1 - w ≠ 0 := by intro h; linarith
    exact mul_ne_zero (mul_ne_zero (by positivity) h0) h1
  exact ⟨t, hBp, hA1, hA0eq⟩

end
end FarAux

open FarAux in
theorem far_tilt {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z]
    (B : Fin 2 → Fin 3 → Z → Z → ℝ) (hB : ∀ y x j k, 0 ≤ B y x j k)
    (Qf : Fin 2 → ℝ → ℝ)
    (hfar : ∀ t : ℝ, (Bp m).eval t ≠ 0 → (∀ x, 0 < raw m t x) → ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      ∀ y j, ∑ x, ∑ k, raw m t x * B y x j k * r k = Qf y t * r j)
    {dA dB e0 α β : ℝ} (hdA : 0 ≤ dA) (hdA1 : dA ≤ 1) (hdB : 0 ≤ dB) (hdB1 : dB ≤ 1)
    (hQ0 : ∀ t, (Bp m).eval t ≠ 0 → Qf 0 t =
      dB * AA m 1 t + (1 - dA) * AA m 0 t + gg 0 t + e0 + (α * t + β) / (1 + t ^ 2))
    (hQ1 : ∀ t, (Bp m).eval t ≠ 0 → Qf 1 t =
      (1 - dB) * AA m 1 t + dA * AA m 0 t + (1 - gg 0 t - e0 - (α * t + β) / (1 + t ^ 2)))
    {R0 R1 : ℝ} (hR0 : 49 / 100 ≤ R0) (hR0' : R0 ≤ 51 / 100)
    (hR1 : 49 / 100 ≤ R1) (hR1' : R1 ≤ 51 / 100)
    {τ : ℝ} (hτ : |τ| ≤ tz) :
    ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      (∀ j, ∑ k, (R1 * B 0 1 j k + Real.exp τ * R0 * B 0 0 j k) * r k ≤
        (dB * R1 + (1 - dA) * Real.exp τ * R0 +
          128 * eta m * (1 + |e0| + |α| + |β|)) * r j) ∧
      (∀ j, ∑ k, (R1 * B 1 1 j k + Real.exp τ * R0 * B 1 0 j k) * r k ≤
        ((1 - dB) * R1 + dA * Real.exp τ * R0 +
          128 * eta m * (1 + |e0| + |α| + |β|)) * r j) := by
  have hu := uu_pos hm; have he := eta_pos hm; have hv := vv_pos hm
  have hv2 := vv_le_two hm; have huv := uu_lt_vv hm
  have he1 := eta_lt_one hm
  have hexp1 : Real.exp τ ≤ 4 / 3 := by
    have := (abs_le.mp hτ).2
    calc Real.exp τ ≤ Real.exp tz := Real.exp_le_exp.mpr this
      _ = 4 / 3 := by unfold tz; exact Real.exp_log (by norm_num)
  have hexp0 : 3 / 4 ≤ Real.exp τ := by
    have := (abs_le.mp hτ).1
    calc (3 : ℝ) / 4 = Real.exp (-tz) := by
          unfold tz; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp τ := Real.exp_le_exp.mpr this
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp τ * R0 / R1 := ⟨_, rfl⟩
  have hc0 : 72 / 100 ≤ c := by rw [hc, le_div_iff₀ (by linarith)]; nlinarith
  have hc1 : c ≤ 139 / 100 := by rw [hc, div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨t, hBp, hA1, hA0eq⟩ := exists_t hm hc0 hc1
  have hA1pos : 0 < AA m 1 t := by
    by_contra hcon; push_neg at hcon; nlinarith
  have hcpos : 0 < c := by linarith
  have hA0pos : 0 < AA m 0 t := by rw [hA0eq]; positivity
  have hraw : ∀ x, 0 < raw m t x := by
    intro x; fin_cases x
    · exact hA0pos
    · exact hA1pos
    · show (0 : ℝ) < 1; norm_num
  obtain ⟨r, hr, hsum⟩ := hfar t hBp hraw
  have hR1pos : 0 < R1 := by linarith
  have hKpos : 0 < R1 / AA m 1 t := div_pos hR1pos hA1pos
  have hK : R1 / AA m 1 t ≤ eta m := by rw [div_le_iff₀ hA1pos]; linarith
  have hKA0 : R1 / AA m 1 t * AA m 0 t = Real.exp τ * R0 := by
    rw [hA0eq, hc]; field_simp
  have hKA1 : R1 / AA m 1 t * AA m 1 t = R1 := by field_simp
  have key : ∀ y j, ∑ k, (R1 * B y 1 j k + Real.exp τ * R0 * B y 0 j k) * r k ≤
      R1 / AA m 1 t * Qf y t * r j := by
    intro y j
    have h := hsum y j
    rw [Fin.sum_univ_three] at h
    have e : ∀ x, ∑ k, raw m t x * B y x j k * r k = raw m t x * ∑ k, B y x j k * r k := by
      intro x; rw [Finset.mul_sum]; congr 1; ext k; ring
    rw [e, e, e] at h
    have hS2 : 0 ≤ ∑ k, B y 2 j k * r k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hB _ _ _ _) (hr k).le)
    have r0 : raw m t 0 = AA m 0 t := rfl
    have r1 : raw m t 1 = AA m 1 t := rfl
    have r2 : raw m t 2 = 1 := rfl
    rw [r0, r1, r2] at h
    have hL : ∑ k, (R1 * B y 1 j k + Real.exp τ * R0 * B y 0 j k) * r k =
        R1 / AA m 1 t * (AA m 0 t * ∑ k, B y 0 j k * r k + AA m 1 t * ∑ k, B y 1 j k * r k) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hKA0, hKA1, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1; ext k; ring
    rw [hL, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hKpos.le
    linarith
  have hM : 0 ≤ 1 + |e0| + |α| + |β| := by positivity
  have hg := gg0_abs t
  have hg1 := abs_le.mp hg.1
  have hg2 := abs_le.mp hg.2
  have hz := abs_le.mp (lin_abs α β t)
  have he0 := abs_le.mp (le_refl |e0|)
  have herr : ∀ X : ℝ, |X| ≤ 1 + |e0| + |α| + |β| →
      R1 / AA m 1 t * X ≤ 128 * eta m * (1 + |e0| + |α| + |β|) := by
    intro X hX
    calc R1 / AA m 1 t * X ≤ R1 / AA m 1 t * |X| :=
          mul_le_mul_of_nonneg_left (le_abs_self X) hKpos.le
      _ ≤ eta m * (1 + |e0| + |α| + |β|) := mul_le_mul hK hX (abs_nonneg _) he.le
      _ ≤ 128 * eta m * (1 + |e0| + |α| + |β|) := by have := mul_nonneg he.le hM; linarith
  refine ⟨r, hr, ?_, ?_⟩
  · intro j
    refine (key 0 j).trans (mul_le_mul_of_nonneg_right ?_ (hr j).le)
    rw [hQ0 t hBp]
    have := herr (gg 0 t + e0 + (α * t + β) / (1 + t ^ 2)) (by
      rw [abs_le]; constructor <;> linarith [neg_abs_le e0, le_abs_self e0])
    have expand : R1 / AA m 1 t * (dB * AA m 1 t + (1 - dA) * AA m 0 t + gg 0 t + e0 +
        (α * t + β) / (1 + t ^ 2)) = dB * (R1 / AA m 1 t * AA m 1 t) +
        (1 - dA) * (R1 / AA m 1 t * AA m 0 t) +
        R1 / AA m 1 t * (gg 0 t + e0 + (α * t + β) / (1 + t ^ 2)) := by ring
    rw [expand, hKA0, hKA1]
    linarith
  · intro j
    refine (key 1 j).trans (mul_le_mul_of_nonneg_right ?_ (hr j).le)
    rw [hQ1 t hBp]
    have := herr (1 - gg 0 t - e0 - (α * t + β) / (1 + t ^ 2)) (by
      rw [abs_le]; constructor <;> linarith [neg_abs_le e0, le_abs_self e0])
    have expand : R1 / AA m 1 t * ((1 - dB) * AA m 1 t + dA * AA m 0 t +
        (1 - gg 0 t - e0 - (α * t + β) / (1 + t ^ 2))) = (1 - dB) * (R1 / AA m 1 t * AA m 1 t) +
        dA * (R1 / AA m 1 t * AA m 0 t) +
        R1 / AA m 1 t * (1 - gg 0 t - e0 - (α * t + β) / (1 + t ^ 2)) := by ring
    rw [expand, hKA0, hKA1]
    linarith

end Release010.TwoThirds

#print axioms Release010.TwoThirds.far_tilt
