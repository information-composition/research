import CatalystSize.TwoThirds.Poles
import CatalystSize.TwoThirds.Consts
import CatalystSize.TwoThirds.Far
import CatalystSize.TwoThirds.Word
import CatalystSize.TwoThirds.LP
import CatalystSize.TwoThirds.Deriv

/-! # Assembly of §§3.2-3.5: a continuing class serves only nearby nodes -/

open Polynomial Complex

noncomputable section
namespace Release010.TwoThirds

/-- Complex domination: a subinvariant positive vector bounds the modulus of every
eigenvalue of an entrywise dominated complex matrix. -/
theorem dom_bound {Z : Type*} [Fintype Z] (M : Z → Z → ℂ) (Cm : Z → Z → ℝ)
    (hMC : ∀ j k, ‖M j k‖ ≤ Cm j k) (r : Z → ℝ) (hr : ∀ j, 0 < r j) {L : ℝ}
    (hC : ∀ j, ∑ k, Cm j k * r k ≤ L * r j) (w : Z → ℂ) (hw : w ≠ 0) {lam : ℂ}
    (heig : ∀ j, ∑ k, M j k * w k = lam * w j) : ‖lam‖ ≤ L := by
  classical
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hw
  haveI : Nonempty Z := ⟨j0⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖ / r k)
    Finset.univ_nonempty
  set c := ‖w j‖ / r j
  have hc0 : 0 < c := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj0) (hr j0))
    (hj j0 (Finset.mem_univ _))
  have hwk : ∀ k, ‖w k‖ ≤ c * r k := fun k => by
    have := hj k (Finset.mem_univ _)
    rwa [div_le_iff₀ (hr k)] at this
  have hwj : ‖w j‖ = c * r j := (div_mul_cancel₀ _ (hr j).ne').symm
  have key : ‖lam‖ * ‖w j‖ ≤ L * ‖w j‖ := by
    rw [← norm_mul, ← heig j]
    calc ‖∑ k, M j k * w k‖ ≤ ∑ k, ‖M j k * w k‖ := norm_sum_le _ _
      _ ≤ ∑ k, Cm j k * (c * r k) := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          exact mul_le_mul (hMC j k) (hwk k) (norm_nonneg _)
            ((norm_nonneg _).trans (hMC j k))
      _ = c * ∑ k, Cm j k * r k := by rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ c * (L * r j) := mul_le_mul_of_nonneg_left (hC j) hc0.le
      _ = L * ‖w j‖ := by rw [hwj]; ring
  have hpos : 0 < ‖w j‖ := by rw [hwj]; exact mul_pos hc0 (hr j)
  exact le_of_mul_le_mul_right key hpos

theorem Bp_ne_small {m : ℕ} (hm : 2 ^ 128 ≤ m) {t : ℝ} (ht : |t| ≤ uu m) :
    (Bp m).eval t ≠ 0 := by
  rw [Bp_eval]
  have h0 := ell_ge_half hm 0 ht
  have h1 := ell_ge_half hm 1 ht
  have : 0 < 1 + t ^ 2 := by positivity
  apply ne_of_gt
  apply mul_pos (mul_pos this (by linarith)) (by linarith)

theorem err_formula {m : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) {q : ℝ[X]} (hqd : q.natDegree ≤ 2)
    (hq : Rem K = ell m 0 * ell m 1 * q) (t : ℝ) (hB : (Bp m).eval t ≠ 0) :
    K.err t = dB K * AA m 1 t - dA K * AA m 0 t + q.coeff 2 +
      (q.coeff 1 * t + (q.coeff 0 - q.coeff 2)) / (1 + t ^ 2) := by
  unfold ContinuingClass.err
  rw [Q0_real K hqd hq t hB]
  simp only [rawOut]
  ring

theorem Q1_real {m : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) {q : ℝ[X]} (hqd : q.natDegree ≤ 2)
    (hq : Rem K = ell m 0 * ell m 1 * q) (t : ℝ) (hB : (Bp m).eval t ≠ 0) :
    (K.Q 1).eval t / (Bp m).eval t = (1 - dB K) * AA m 1 t + dA K * AA m 0 t +
      (1 - gg 0 t - q.coeff 2 - (q.coeff 1 * t + (q.coeff 0 - q.coeff 2)) / (1 + t ^ 2)) := by
  have hB' := hB
  rw [Bp_eval] at hB'
  have h0 : 1 - YY m 0 * t ≠ 0 := fun h => hB' (by rw [h]; ring)
  have h1 : 1 - YY m 1 * t ≠ 0 := fun h => hB' (by rw [h]; ring)
  have hQ1 : K.Q 1 = Fp m - K.Q 0 := by rw [← K.Q_sum]; ring
  have h := Q0_real K hqd hq t hB
  rw [hQ1, eval_sub, Fp_eval m t h0 h1, sub_div, mul_div_cancel_left₀ _ hB, h]
  simp only [SS]
  ring

/-- The plus error at an assigned node controls the constant term. -/
theorem e0_bound {m : ℕ} (hm : 2 ^ 128 ≤ m) {dA dB e0 α β t : ℝ} (hdA : 0 ≤ dA) (hdA1 : dA ≤ 1)
    (hdB : 0 ≤ dB) (hdB1 : dB ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ uu m / 2)
    (he : |dB * AA m 1 t - dA * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2)| ≤ 3 * dlt m) :
    |e0| ≤ 3 + |α| + |β| := by
  obtain ⟨a1, a1'⟩ := AA1_bounds hm ht0 ht
  obtain ⟨a0, a0'⟩ := AA0_bounds hm ht0 ht
  have a0'' := AA0_ge hm ht0 ht
  have hu := uu_pos hm
  have hu1 := uu_small hm
  have ht1 : t ≤ 1 := by
    have : uu m / 2 ≤ 1 := by linarith [show (1 : ℝ) / 2 ^ 64 ≤ 1 by norm_num]
    linarith
  have hAA1 : AA m 1 t ≤ 1 := by
    have : t / uu m ≤ 1 / 2 := by rw [div_le_iff₀ hu]; linarith
    linarith
  have hAA1' : 0 ≤ AA m 1 t := le_trans (by positivity) a1
  have hdl : 3 * dlt m ≤ 1 := by
    rw [dlt_eq hm]
    have : uu m ^ 3 ≤ 1 := pow_le_one₀ hu.le (by linarith [show (1 : ℝ) / 2 ^ 64 ≤ 1 by norm_num])
    have := cst_le
    have : cst * uu m ^ 3 ≤ 1 / 2 ^ 200 * 1 := mul_le_mul this ‹_› (by positivity) (by norm_num)
    have : (3 : ℝ) * (1 / 2 ^ 200 * 1) ≤ 1 := by norm_num
    linarith
  have hfrac : |(α * t + β) / (1 + t ^ 2)| ≤ |α| + |β| := by
    have hp : 1 ≤ 1 + t ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 + t ^ 2), div_le_iff₀ (by linarith)]
    have : |α * t + β| ≤ |α| + |β| := by
      calc |α * t + β| ≤ |α * t| + |β| := abs_add_le _ _
        _ = |α| * t + |β| := by rw [abs_mul, abs_of_nonneg ht0]
        _ ≤ |α| * 1 + |β| := by gcongr
        _ = |α| + |β| := by ring
    nlinarith [abs_nonneg α, abs_nonneg β]
  have h1 : |dB * AA m 1 t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hdB hAA1')]
    calc dB * AA m 1 t ≤ 1 * 1 := mul_le_mul hdB1 hAA1 hAA1' (by norm_num)
      _ = 1 := by norm_num
  have h2 : |dA * AA m 0 t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hdA (by linarith))]
    calc dA * AA m 0 t ≤ 1 * 1 := mul_le_mul hdA1 a0' (by linarith) (by norm_num)
      _ = 1 := by norm_num
  have : e0 = (dB * AA m 1 t - dA * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2)) -
      dB * AA m 1 t + dA * AA m 0 t - (α * t + β) / (1 + t ^ 2) := by ring
  rw [this]
  calc _ ≤ |dB * AA m 1 t - dA * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2) - dB * AA m 1 t +
        dA * AA m 0 t| + |(α * t + β) / (1 + t ^ 2)| := abs_sub _ _
    _ ≤ |dB * AA m 1 t - dA * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2) - dB * AA m 1 t| +
        |dA * AA m 0 t| + |(α * t + β) / (1 + t ^ 2)| := by gcongr; exact abs_add_le _ _
    _ ≤ |dB * AA m 1 t - dA * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2)| + |dB * AA m 1 t| +
        |dA * AA m 0 t| + |(α * t + β) / (1 + t ^ 2)| := by gcongr; exact abs_sub _ _
    _ ≤ 3 + |α| + |β| := by linarith

theorem frac_diff {α β t₁ t₂ u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (h₁ : 0 ≤ t₁) (h₁₂ : t₁ < t₂)
    (h₂ : t₂ ≤ u / 2) :
    (t₂ - t₁) * (α - |α| * u ^ 2 - |β| * u) ≤
      (α * t₂ + β) / (1 + t₂ ^ 2) - (α * t₁ + β) / (1 + t₁ ^ 2) := by
  have hP1 : 0 < 1 + t₁ ^ 2 := by positivity
  have hP2 : 0 < 1 + t₂ ^ 2 := by positivity
  have hP : 1 ≤ (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by
    nlinarith [sq_nonneg t₁, sq_nonneg t₂, mul_nonneg (sq_nonneg t₁) (sq_nonneg t₂)]
  have key : (α * t₂ + β) / (1 + t₂ ^ 2) - (α * t₁ + β) / (1 + t₁ ^ 2) =
      (t₂ - t₁) * ((α * (1 - t₁ * t₂) - β * (t₁ + t₂)) / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))) := by
    field_simp; ring
  rw [key]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [le_div_iff₀ (by linarith)]
  -- bounds on the pieces
  set P := (1 + t₁ ^ 2) * (1 + t₂ ^ 2) with hPdef
  have hd : 0 ≤ P - 1 + t₁ * t₂ := by
    have : 0 ≤ t₁ * t₂ := mul_nonneg h₁ (by linarith)
    nlinarith [sq_nonneg t₁, sq_nonneg t₂, mul_nonneg (sq_nonneg t₁) (sq_nonneg t₂)]
  have hd' : P - 1 + t₁ * t₂ ≤ u ^ 2 := by
    have a : t₁ ≤ u / 2 := by linarith
    have b : t₂ ≤ u / 2 := h₂
    have hb0 : 0 ≤ t₂ := by linarith
    have : t₁ * t₂ ≤ u / 2 * (u / 2) := mul_le_mul a b hb0 (by linarith)
    have : t₁ ^ 2 ≤ (u / 2) ^ 2 := by nlinarith
    have : t₂ ^ 2 ≤ (u / 2) ^ 2 := by nlinarith
    have : t₁ ^ 2 * t₂ ^ 2 ≤ (u / 2) ^ 2 * (u / 2) ^ 2 :=
      mul_le_mul ‹_› ‹_› (sq_nonneg _) (sq_nonneg _)
    have : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu.le hu1 (by norm_num)
    simp only [hPdef]
    nlinarith
  have hs : 0 ≤ t₁ + t₂ ∧ t₁ + t₂ ≤ u := ⟨by linarith, by linarith⟩
  -- α (1 - t₁t₂) = α P - α (P - 1 + t₁ t₂)
  have e1 : α * (P - 1 + t₁ * t₂) ≤ |α| * u ^ 2 * P := by
    calc α * (P - 1 + t₁ * t₂) ≤ |α| * (P - 1 + t₁ * t₂) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hd
      _ ≤ |α| * u ^ 2 := mul_le_mul_of_nonneg_left hd' (abs_nonneg α)
      _ ≤ |α| * u ^ 2 * P := by
          have : 0 ≤ |α| * u ^ 2 := by positivity
          nlinarith
  have e2 : β * (t₁ + t₂) ≤ |β| * u * P := by
    calc β * (t₁ + t₂) ≤ |β| * (t₁ + t₂) := mul_le_mul_of_nonneg_right (le_abs_self β) hs.1
      _ ≤ |β| * u := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg β)
      _ ≤ |β| * u * P := by
          have : 0 ≤ |β| * u := by positivity
          nlinarith
  have : α * (1 - t₁ * t₂) = α * P - α * (P - 1 + t₁ * t₂) := by ring
  rw [this]
  nlinarith

theorem deriv_ineq {m : ℕ} (hm : 2 ^ 128 ≤ m) {n : ℝ} (hn1 : 1 ≤ n) {dA dB e0 α β t₁ t₂ : ℝ}
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (h₁ : uu m / 4 ≤ t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ uu m / 2)
    (E : ℝ → ℝ)
    (hE : ∀ t, |t| ≤ uu m → E t = dB * AA m 1 t - dA * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2))
    (he₁ : |E t₁| ≤ 3 * dlt m) (he₂ : |E t₂| ≤ 3 * dlt m)
    (hgap : n * uu m / (1024 * m) ≤ t₂ - t₁) :
    dB / (5 * uu m) + dA / (5 * vv m) + α - |α| * uu m ^ 2 - |β| * uu m ≤ 6144 * (cst / n) := by
  have hu := uu_pos hm
  have hv := vv_pos hm
  have hu1 : uu m ≤ 1 := (uu_small hm).trans (by norm_num)
  have ht1 : 0 ≤ t₁ := le_trans (by positivity) h₁
  have a1 : |t₁| ≤ uu m := by rw [abs_of_nonneg ht1]; linarith
  have a2 : |t₂| ≤ uu m := by rw [abs_of_nonneg (by linarith)]; linarith
  have hΔ : 0 < t₂ - t₁ := by linarith
  obtain ⟨d1, -⟩ := AA_diff_bounds hm 1 a1 a2 h₁₂
  obtain ⟨d0, -⟩ := AA_diff_bounds hm 0 a1 a2 h₁₂
  have hh1 : hh m 1 = uu m := by simp [hh]
  have hh0 : hh m 0 = -vv m := by simp [hh]
  rw [hh1] at d1
  rw [hh0] at d0
  have q1 : (t₂ - t₁) * (dB / (5 * uu m)) ≤ dB * (AA m 1 t₂ - AA m 1 t₁) := by
    have : (t₂ - t₁) / (5 * uu m) ≤ AA m 1 t₂ - AA m 1 t₁ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (t₂ - t₁) * (dB / (5 * uu m)) = dB * ((t₂ - t₁) / (5 * uu m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hdB
  have q0 : (t₂ - t₁) * (dA / (5 * vv m)) ≤ -(dA * (AA m 0 t₂ - AA m 0 t₁)) := by
    have : (t₂ - t₁) / (5 * vv m) ≤ -(AA m 0 t₂ - AA m 0 t₁) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (t₂ - t₁) * (dA / (5 * vv m)) = dA * ((t₂ - t₁) / (5 * vv m)) := by ring
      _ ≤ dA * (-(AA m 0 t₂ - AA m 0 t₁)) := mul_le_mul_of_nonneg_left this hdA
      _ = _ := by ring
  have qf := frac_diff (α := α) (β := β) hu hu1 ht1 h₁₂ h₂
  have hdiff : E t₂ - E t₁ ≤ 6 * dlt m := by
    have := abs_le.mp he₁; have := abs_le.mp he₂; linarith
  rw [hE t₂ a2, hE t₁ a1] at hdiff
  set br := dB / (5 * uu m) + dA / (5 * vv m) + α - |α| * uu m ^ 2 - |β| * uu m
  have hbr : (t₂ - t₁) * br ≤ 6 * dlt m := by
    have : (t₂ - t₁) * br = (t₂ - t₁) * (dB / (5 * uu m)) + (t₂ - t₁) * (dA / (5 * vv m)) +
      (t₂ - t₁) * (α - |α| * uu m ^ 2 - |β| * uu m) := by simp only [br]; ring
    linarith
  have hT : 0 < 6144 * (cst / n) := by have := cst_pos; positivity
  rcases le_or_gt br 0 with hb | hb
  · linarith
  · have hgap' : n * uu m ^ 3 / 1024 ≤ t₂ - t₁ := by
      have : n * uu m / (1024 * m) = n * uu m ^ 3 / 1024 := by
        rw [show uu m ^ 3 = uu m * uu m ^ 2 by ring, uu_sq hm]
        field_simp
      linarith
    have : n * uu m ^ 3 / 1024 * br ≤ 6 * (cst * uu m ^ 3) := by
      rw [← dlt_eq hm]
      exact (mul_le_mul_of_nonneg_right hgap' hb.le).trans (by linarith)
    have hn0 : 0 < n := by linarith
    rw [show 6144 * (cst / n) = 6 * (cst * uu m ^ 3) / (n * uu m ^ 3 / 1024) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith

def aa0 (m : ℕ) : ℝ := RR m 0 * (2 * vv m ^ 2 / (1 + vv m ^ 2) - eta m)
def bb0 (m : ℕ) : ℝ := RR m 0 * (2 * vv m / (1 + vv m ^ 2))
def aa1 (m : ℕ) : ℝ := RR m 1 * (2 * uu m ^ 2 / (1 + uu m ^ 2) - eta m)
def bb1 (m : ℕ) : ℝ := RR m 1 * (2 * uu m / (1 + uu m ^ 2))

theorem conj_nu_PP {m : ℕ} (hm : 2 ^ 128 ≤ m) (x : Fin 2) :
    (starRingEnd ℂ) (nu m x) * PP m x = (RR m x : ℂ) * (starRingEnd ℂ) (om m x) := by
  have h1 := nu_om_PP hm x
  have h2 := ConstsAux.om_conj_mul m x
  calc (starRingEnd ℂ) (nu m x) * PP m x =
      (starRingEnd ℂ) (nu m x) * (om m x * PP m x) * (starRingEnd ℂ) (om m x) := by
        linear_combination (-((starRingEnd ℂ) (nu m x) * PP m x)) * h2
    _ = _ := by rw [h1]

theorem proj0 {m : ℕ} (hm : 2 ^ 128 ≤ m) (dA dB α β : ℝ) :
    (starRingEnd ℂ) (nu m 0) * lamI m dA dB α β 0 =
      (((1 - eta m) * RR m 0 : ℝ) : ℂ) + (starRingEnd ℂ) (nu m 0) * Zc m dA dB α β := by
  have h1 := nu_om_PP hm 0
  simp only [lamI, Matrix.cons_val_zero]
  push_cast
  linear_combination (1 - (eta m : ℂ)) * h1

theorem proj1 {m : ℕ} (hm : 2 ^ 128 ≤ m) (dA dB α β : ℝ) :
    (starRingEnd ℂ) (nu m 1) * lamI m dA dB α β 1 =
      (((1 - eta m) * RR m 1 : ℝ) : ℂ) - (starRingEnd ℂ) (nu m 1) * Zc m dA dB α β := by
  have h1 := nu_om_PP hm 1
  simp only [lamI, Matrix.cons_val_one, Matrix.cons_val_zero]
  push_cast
  linear_combination (1 - (eta m : ℂ)) * h1

theorem re_proj0 {m : ℕ} (hm : 2 ^ 128 ≤ m) (dA dB α β : ℝ) :
    ((starRingEnd ℂ) (nu m 0) * lamI m dA dB α β 0).re = (1 - eta m) * RR m 0 +
      dB * ((starRingEnd ℂ) (nu m 0) * PP m 1).re - dA * RR m 0 * (om m 0).re +
      (-8 * α) * aa0 m - (8 * β) * bb0 m := by
  rw [proj0 hm]
  have e : (starRingEnd ℂ) (nu m 0) * Zc m dA dB α β =
      (dB : ℂ) * ((starRingEnd ℂ) (nu m 0) * PP m 1) - (dA : ℂ) * ((starRingEnd ℂ) (nu m 0) * PP m 0) +
      (((-8 * α : ℝ) : ℂ) + ((8 * β : ℝ) : ℂ) * I) * ((starRingEnd ℂ) (nu m 0) * th m) := by
    simp only [Zc]; ring
  rw [e, conj_nu_PP hm 0, nu_th0 hm]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im,
    Complex.sub_im, aa0, bb0]
  ring

theorem re_proj1 {m : ℕ} (hm : 2 ^ 128 ≤ m) (dA dB α β : ℝ) :
    ((starRingEnd ℂ) (nu m 1) * lamI m dA dB α β 1).re = (1 - eta m) * RR m 1 -
      dB * RR m 1 * (om m 1).re + dA * ((starRingEnd ℂ) (nu m 1) * PP m 0).re +
      (-8 * α) * aa1 m + (8 * β) * bb1 m := by
  rw [proj1 hm]
  have e : (starRingEnd ℂ) (nu m 1) * Zc m dA dB α β =
      (dB : ℂ) * ((starRingEnd ℂ) (nu m 1) * PP m 1) - (dA : ℂ) * ((starRingEnd ℂ) (nu m 1) * PP m 0) +
      (((-8 * α : ℝ) : ℂ) + ((8 * β : ℝ) : ℂ) * I) * ((starRingEnd ℂ) (nu m 1) * th m) := by
    simp only [Zc]; ring
  rw [e, conj_nu_PP hm 1, nu_th1 hm]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im,
    Complex.sub_im, aa1, bb1]
  ring

theorem im_proj {m : ℕ} (hm : 2 ^ 128 ≤ m) (dA dB α β : ℝ) (y : Fin 2) :
    |((starRingEnd ℂ) (nu m y) * lamI m dA dB α β y).im| ≤ ‖Zc m dA dB α β‖ := by
  have hn : ∀ y, ‖(starRingEnd ℂ) (nu m y)‖ = 1 := fun y => by
    rw [Complex.norm_conj, nu_norm hm]
  revert y
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [proj0 hm, Complex.add_im, Complex.ofReal_im, zero_add]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, hn _, one_mul]
  · rw [proj1 hm, Complex.sub_im, Complex.ofReal_im, zero_sub,
      abs_neg]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, hn _, one_mul]

theorem Zc_norm {m : ℕ} (hm : 2 ^ 128 ≤ m) {dA dB α β : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    ‖Zc m dA dB α β‖ ≤ dB * RR m 1 + dA * RR m 0 + (8 * |α| + 8 * |β|) * (2 * vv m) := by
  unfold Zc
  have h1 : ‖((-8 * α : ℝ) : ℂ) + ((8 * β : ℝ) : ℂ) * I‖ ≤ 8 * |α| + 8 * |β| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    norm_num
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hdA, abs_of_nonneg hdB]
    rfl
  · rw [norm_mul]
    exact mul_le_mul h1 (th_norm hm) (norm_nonneg _) (by positivity)

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem eta_le_T {n : ℝ} (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    eta m ≤ uu m ^ 6 * (cst / n) := by
  rw [eta_eq hm]
  have hu := uu_pos hm
  have hn0 : 0 < n := by linarith
  have : n * uu m ^ 2 ≤ 1 := by
    rw [uu_sq hm]; rw [mul_one_div, div_le_one (m_pos hm)]; exact hnm
  rw [show uu m ^ 6 * (cst / n) = cst * uu m ^ 6 / n by ring, le_div_iff₀ hn0]
  have hc := cst_pos
  calc cst * uu m ^ 8 * n = cst * uu m ^ 6 * (n * uu m ^ 2) := by ring
    _ ≤ cst * uu m ^ 6 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = cst * uu m ^ 6 := by ring

set_option maxHeartbeats 1000000 in
theorem coef_bounds :
    0 ≤ aa0 m ∧ aa0 m ≤ 11 / 10 * vv m ^ 2 ∧ 9 / 10 * vv m ≤ bb0 m ∧ bb0 m ≤ 11 / 10 * vv m ∧
    9 / 10 * uu m ^ 2 ≤ aa1 m ∧ aa1 m ≤ 11 / 10 * uu m ^ 2 ∧
    9 / 10 * uu m ≤ bb1 m ∧ bb1 m ≤ 11 / 10 * uu m := by
  obtain ⟨r0, r0'⟩ := RR_bounds hm 0
  obtain ⟨r1, r1'⟩ := RR_bounds hm 1
  have hu := uu_pos hm
  have hv := vv_pos hm
  have hu1 := uu_small hm
  have hv1 := vv_small hm
  have he := eta_pos hm
  have heu : eta m ≤ uu m ^ 2 / 2 ^ 200 := ConstsAux.eta_small hm
  have huv := uu_lt_vv hm
  have hu2 : uu m ^ 2 ≤ 1 / 2 ^ 128 := by
    have : uu m ^ 2 ≤ (1 / 2 ^ 64) ^ 2 := by gcongr
    linarith [show ((1 : ℝ) / 2 ^ 64) ^ 2 = 1 / 2 ^ 128 by norm_num]
  have hv2 : vv m ^ 2 ≤ 1 / 2 ^ 126 := by
    have : vv m ^ 2 ≤ (1 / 2 ^ 63) ^ 2 := by gcongr
    linarith [show ((1 : ℝ) / 2 ^ 63) ^ 2 = 1 / 2 ^ 126 by norm_num]
  have huv2 : uu m ^ 2 ≤ vv m ^ 2 := by gcongr
  -- the four real factors
  have f0a : 19 / 10 * vv m ^ 2 ≤ 2 * vv m ^ 2 / (1 + vv m ^ 2) - eta m ∧
      2 * vv m ^ 2 / (1 + vv m ^ 2) - eta m ≤ 2 * vv m ^ 2 := by
    have hd : 0 < 1 + vv m ^ 2 := by positivity
    constructor
    · have : 1.95 * vv m ^ 2 ≤ 2 * vv m ^ 2 / (1 + vv m ^ 2) := by
        rw [le_div_iff₀ hd]; nlinarith
      have : eta m ≤ vv m ^ 2 / 100 := by
        have : uu m ^ 2 / 2 ^ 200 ≤ uu m ^ 2 / 100 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
        linarith
      linarith
    · have : 2 * vv m ^ 2 / (1 + vv m ^ 2) ≤ 2 * vv m ^ 2 := by
        rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (vv m)]
      linarith
  have f1a : 19 / 10 * uu m ^ 2 ≤ 2 * uu m ^ 2 / (1 + uu m ^ 2) - eta m ∧
      2 * uu m ^ 2 / (1 + uu m ^ 2) - eta m ≤ 2 * uu m ^ 2 := by
    have hd : 0 < 1 + uu m ^ 2 := by positivity
    constructor
    · have : 1.95 * uu m ^ 2 ≤ 2 * uu m ^ 2 / (1 + uu m ^ 2) := by
        rw [le_div_iff₀ hd]; nlinarith
      have : eta m ≤ uu m ^ 2 / 100 := by
        have : uu m ^ 2 / 2 ^ 200 ≤ uu m ^ 2 / 100 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
        linarith
      linarith
    · have : 2 * uu m ^ 2 / (1 + uu m ^ 2) ≤ 2 * uu m ^ 2 := by
        rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (uu m)]
      linarith
  have f0b : 19 / 10 * vv m ≤ 2 * vv m / (1 + vv m ^ 2) ∧ 2 * vv m / (1 + vv m ^ 2) ≤ 2 * vv m := by
    have hd : 0 < 1 + vv m ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hd]; nlinarith
    · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (vv m)]
  have f1b : 19 / 10 * uu m ≤ 2 * uu m / (1 + uu m ^ 2) ∧ 2 * uu m / (1 + uu m ^ 2) ≤ 2 * uu m := by
    have hd : 0 < 1 + uu m ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ hd]; nlinarith
    · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (uu m)]
  unfold aa0 bb0 aa1 bb1
  have g0a : 0 ≤ 2 * vv m ^ 2 / (1 + vv m ^ 2) - eta m := le_trans (by positivity) f0a.1
  have g1a : 0 ≤ 2 * uu m ^ 2 / (1 + uu m ^ 2) - eta m := le_trans (by positivity) f1a.1
  have g0b : 0 ≤ 2 * vv m / (1 + vv m ^ 2) := le_trans (by positivity) f0b.1
  have g1b : 0 ≤ 2 * uu m / (1 + uu m ^ 2) := le_trans (by positivity) f1b.1
  have hv2' := sq_nonneg (vv m)
  have hu2' := sq_nonneg (uu m)
  refine ⟨mul_nonneg (by linarith) g0a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul r0' f0a.2 g0a (by norm_num); linarith
  · have := mul_le_mul r0 f0b.1 (by positivity) (by linarith); linarith
  · have := mul_le_mul r0' f0b.2 g0b (by norm_num); linarith
  · have := mul_le_mul r1 f1a.1 (by positivity) (by linarith); linarith
  · have := mul_le_mul r1' f1a.2 g1a (by norm_num); linarith
  · have := mul_le_mul r1 f1b.1 (by positivity) (by linarith); linarith
  · have := mul_le_mul r1' f1b.2 g1b (by norm_num); linarith
end

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

/-- Common smallness facts after the LP. -/
theorem post_small {T dA dB α β U : ℝ} (hT0 : 0 < T) (hT : T ≤ 1 / 2 ^ 200)
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (hU : U ≤ 4 + 2 * |α| + 2 * |β|)
    (hb : dB ≤ 2 ^ 20 * uu m * T) (ha : dA ≤ 2 ^ 20 * vv m * T)
    (hH : |-8 * α| ≤ 2 ^ 20 * T) (hJ : |8 * β| ≤ 2 ^ 20 * vv m * T) :
    dA ≤ 1 / 100 ∧ dB ≤ 1 / 100 ∧ U ≤ 5 ∧ |8 * α| ≤ 2 ^ 20 * T ∧
      ‖Zc m dA dB α β‖ ≤ 6 * 2 ^ 20 * uu m * T := by
  have hu := uu_pos hm
  have hv := vv_pos hm
  have hu1 := uu_small hm
  have hv1 := vv_small hm
  have hv2 := vv_le_two hm
  have h8a : |8 * α| = |-8 * α| := by rw [show -8 * α = -(8 * α) by ring, abs_neg]
  have hvT : vv m * T ≤ 1 / 2 ^ 63 * (1 / 2 ^ 200) := mul_le_mul hv1 hT hT0.le (by positivity)
  have huT : uu m * T ≤ 1 / 2 ^ 64 * (1 / 2 ^ 200) := mul_le_mul hu1 hT hT0.le (by positivity)
  have hdA' : dA ≤ 1 / 100 := by
    have : (2 : ℝ) ^ 20 * (1 / 2 ^ 63 * (1 / 2 ^ 200)) ≤ 1 / 100 := by norm_num
    nlinarith
  have hdB' : dB ≤ 1 / 100 := by
    have : (2 : ℝ) ^ 20 * (1 / 2 ^ 64 * (1 / 2 ^ 200)) ≤ 1 / 100 := by norm_num
    nlinarith
  have hαb : |8 * α| ≤ 1 / 10 := by
    have : (2 : ℝ) ^ 20 * (1 / 2 ^ 200) ≤ 1 / 10 := by norm_num
    rw [h8a]; nlinarith
  have hβb : |8 * β| ≤ 1 / 10 := by
    have : (2 : ℝ) ^ 20 * (1 / 2 ^ 63 * (1 / 2 ^ 200)) ≤ 1 / 10 := by norm_num
    nlinarith
  have e1 : |8 * α| = 8 * |α| := by rw [abs_mul]; norm_num
  have e2 : |8 * β| = 8 * |β| := by rw [abs_mul]; norm_num
  refine ⟨hdA', hdB', by linarith, by rw [h8a]; exact hH, ?_⟩
  refine (Zc_norm hm hdA hdB).trans ?_
  obtain ⟨r0, r0'⟩ := RR_bounds hm 0
  obtain ⟨r1, r1'⟩ := RR_bounds hm 1
  have t1 : dB * RR m 1 ≤ 2 ^ 20 * uu m * T * (51 / 100) := mul_le_mul hb r1' (by linarith) (by positivity)
  have t2 : dA * RR m 0 ≤ 2 ^ 20 * vv m * T * (51 / 100) := mul_le_mul ha r0' (by linarith) (by positivity)
  have t3 : (8 * |α| + 8 * |β|) * (2 * vv m) ≤ (2 ^ 20 * T + 2 ^ 20 * vv m * T) * (2 * vv m) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← e1, ← e2, h8a]; linarith
  have t4 : (2 ^ 20 * T + 2 ^ 20 * vv m * T) * (2 * vv m) ≤ 2 ^ 20 * T * 5 * uu m := by
    have : vv m ≤ 1 / 4 := hv1.trans (by norm_num)
    have : (2 ^ 20 * T + 2 ^ 20 * vv m * T) ≤ 2 ^ 20 * T * (5 / 4) := by nlinarith
    calc (2 ^ 20 * T + 2 ^ 20 * vv m * T) * (2 * vv m) ≤ 2 ^ 20 * T * (5 / 4) * (2 * (2 * uu m)) :=
          mul_le_mul this (by linarith) (by positivity) (by positivity)
      _ = 2 ^ 20 * T * 5 * uu m := by ring
  have t5 : 2 ^ 20 * vv m * T * (51 / 100) ≤ 2 ^ 20 * (2 * uu m) * T * (51 / 100) := by
    have : 0 ≤ T := hT0.le
    have := mul_le_mul_of_nonneg_left hv2 (by positivity : (0:ℝ) ≤ 2 ^ 20)
    nlinarith
  nlinarith

theorem kappa_gen {L : ℝ} {z : ℂ} {D Iz : ℝ} (hL : 45 / 100 ≤ L) (hz : ‖z‖ ≤ L)
    (hre : L - D ≤ z.re) (him : |z.im| ≤ Iz) :
    ‖z / (L : ℂ)‖ ≤ 1 ∧ 1 - D / (45 / 100) ≤ (z / (L : ℂ)).re ∧
      |(z / (L : ℂ)).im| ≤ Iz / (45 / 100) := by
  have hL0 : 0 < L := by linarith
  have hD : 0 ≤ D := by
    have := Complex.re_le_norm z; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_one hL0]; exact hz
  · rw [Complex.div_ofReal_re]
    rw [le_div_iff₀ hL0]
    have : D * L / (45 / 100) ≥ D := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]; nlinarith
    have : (1 - D / (45 / 100)) * L = L - D * L / (45 / 100) := by ring
    linarith
  · rw [Complex.div_ofReal_im, abs_div, abs_of_pos hL0]
    have hI : 0 ≤ Iz := (abs_nonneg _).trans him
    calc |z.im| / L ≤ Iz / L := by gcongr
      _ ≤ Iz / (45 / 100) := div_le_div_of_nonneg_left hI (by norm_num) hL

end

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem om_re_le (x : Fin 2) : (om m x).re ≤ 1 := by
  have := Complex.re_le_norm (om m x); rw [om_norm] at this; exact this

theorem deficit0 {dA dB α β U : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    dB * RR m 1 + (1 - dA) * RR m 0 + 128 * eta m * U -
      ((starRingEnd ℂ) (nu m 0) * lamI m dA dB α β 0).re ≤
      eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dB + |8 * α| * aa0 m + |8 * β| * bb0 m := by
  rw [re_proj0 hm]
  have hl := leak0 hm
  have hr := (RR_bounds hm 0).2
  have hr0 := (RR_bounds hm 0).1
  have ho := om_re_le hm 0
  have he := eta_pos hm
  obtain ⟨ha0, -, hb0, -⟩ := coef_bounds hm
  have hb0' : 0 ≤ bb0 m := le_trans (by have := vv_pos hm; positivity) hb0
  have k1 : 8 * α * aa0 m ≤ |8 * α| * aa0 m := mul_le_mul_of_nonneg_right (le_abs_self _) ha0
  have k2 : 8 * β * bb0 m ≤ |8 * β| * bb0 m := mul_le_mul_of_nonneg_right (le_abs_self _) hb0'
  have k3 : dB * (RR m 1 - ((starRingEnd ℂ) (nu m 0) * PP m 1).re) ≤ dB * (64 * vv m ^ 2) :=
    mul_le_mul_of_nonneg_left hl hdB
  have k4 : 0 ≤ dA * RR m 0 * (1 - (om m 0).re) := by
    apply mul_nonneg (mul_nonneg hdA (by linarith)) (by linarith)
  have k5 : eta m * RR m 0 ≤ eta m := by nlinarith
  nlinarith

theorem deficit1 {dA dB α β U : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    (1 - dB) * RR m 1 + dA * RR m 0 + 128 * eta m * U -
      ((starRingEnd ℂ) (nu m 1) * lamI m dA dB α β 1).re ≤
      eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dA + |8 * α| * aa1 m + |8 * β| * bb1 m := by
  rw [re_proj1 hm]
  have hl := leak1 hm
  have hr := (RR_bounds hm 1).2
  have hr0 := (RR_bounds hm 1).1
  have ho := om_re_le hm 1
  have he := eta_pos hm
  obtain ⟨-, -, -, -, ha1, -, hb1, -⟩ := coef_bounds hm
  have ha1' : 0 ≤ aa1 m := le_trans (by have := uu_pos hm; positivity) ha1
  have hb1' : 0 ≤ bb1 m := le_trans (by have := uu_pos hm; positivity) hb1
  have k1 : 8 * α * aa1 m ≤ |8 * α| * aa1 m := mul_le_mul_of_nonneg_right (le_abs_self _) ha1'
  have k2 : -(8 * β * bb1 m) ≤ |8 * β| * bb1 m := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le (8 * β)) hb1'; linarith
  have k3 : dA * (RR m 0 - ((starRingEnd ℂ) (nu m 1) * PP m 0).re) ≤ dA * (64 * vv m ^ 2) :=
    mul_le_mul_of_nonneg_left hl hdA
  have k4 : 0 ≤ dB * RR m 1 * (1 - (om m 1).re) := by
    apply mul_nonneg (mul_nonneg hdB (by linarith)) (by linarith)
  have k5 : eta m * RR m 1 ≤ eta m := by nlinarith
  nlinarith

/-- The deficit is second order. -/
theorem deficit_small {T dA dB α β U a b : ℝ} (hT0 : 0 < T) (hT : T ≤ 1 / 2 ^ 200)
    (heta : eta m ≤ uu m ^ 6 * T) (hU0 : 0 ≤ U) (hU : U ≤ 5) (hd : dA ≤ 2 ^ 20 * vv m * T ∨ dA ≤ 2 ^ 20 * uu m * T)
    (hdA : 0 ≤ dA) (hα : |8 * α| ≤ 2 ^ 20 * T) (hβ : |8 * β| ≤ 2 ^ 20 * vv m * T)
    (ha : 0 ≤ a) (ha' : a ≤ 11 / 10 * vv m ^ 2) (hb : 0 ≤ b) (hb' : b ≤ 11 / 10 * vv m) :
    eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dA + |8 * α| * a + |8 * β| * b ≤
      2 ^ 22 * vv m ^ 2 * T := by
  have hu := uu_pos hm
  have hv := vv_pos hm
  have huv := (uu_lt_vv hm).le
  have hu1 := uu_small hm
  have hv1 := vv_small hm
  have hv2 := vv_le_two hm
  have hu6 : uu m ^ 6 ≤ vv m ^ 2 := by
    have : uu m ^ 6 ≤ uu m ^ 2 := pow_le_pow_of_le_one hu.le (by linarith [show (1:ℝ)/2^64 ≤ 1 by norm_num]) (by norm_num)
    have : uu m ^ 2 ≤ vv m ^ 2 := by gcongr
    linarith
  have s1 : eta m * (1 + 128 * U) ≤ 641 * vv m ^ 2 * T := by
    have : 1 + 128 * U ≤ 641 := by linarith
    have hE : 0 ≤ eta m := (eta_pos hm).le
    calc eta m * (1 + 128 * U) ≤ (vv m ^ 2 * T) * 641 :=
          mul_le_mul (heta.trans (mul_le_mul_of_nonneg_right hu6 hT0.le)) this (by linarith)
            (by positivity)
      _ = 641 * vv m ^ 2 * T := by ring
  have hdA' : dA ≤ 2 ^ 21 * uu m * T := by
    rcases hd with h | h
    · have := mul_le_mul_of_nonneg_left hv2 (by positivity : (0:ℝ) ≤ 2 ^ 20 * T); nlinarith
    · have : 2 ^ 20 * uu m * T ≤ 2 ^ 21 * uu m * T := by nlinarith
      linarith
  have s2 : 64 * vv m ^ 2 * dA ≤ vv m ^ 2 * T := by
    have : 64 * dA ≤ T := by
      have : 64 * (2 ^ 21 * uu m * T) ≤ T := by
        have : 64 * 2 ^ 21 * uu m ≤ 1 := by
          have : (64 : ℝ) * 2 ^ 21 * (1 / 2 ^ 64) ≤ 1 := by norm_num
          nlinarith
        nlinarith
      linarith
    nlinarith [sq_nonneg (vv m)]
  have s3 : |8 * α| * a ≤ 2 ^ 20 * T * (11 / 10 * vv m ^ 2) :=
    mul_le_mul hα ha' ha (by positivity)
  have s4 : |8 * β| * b ≤ 2 ^ 20 * vv m * T * (11 / 10 * vv m) :=
    mul_le_mul hβ hb' hb (by positivity)
  nlinarith

end

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem I0_ineq {dA dB α β U : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB)
    (hl : ‖lamI m dA dB α β 0‖ ≤ dB * RR m 1 + (1 - dA) * RR m 0 + 128 * eta m * U) :
    (-8 * α) * aa0 m - (8 * β) * bb0 m ≤ eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dB := by
  have hre := Complex.re_le_norm ((starRingEnd ℂ) (nu m 0) * lamI m dA dB α β 0)
  rw [norm_mul, Complex.norm_conj, nu_norm hm, one_mul, re_proj0 hm] at hre
  have hl0 := leak0 hm
  have hr := (RR_bounds hm 0).2
  have hr0 := (RR_bounds hm 0).1
  have ho := om_re_le hm 0
  have he := eta_pos hm
  have k3 : dB * (RR m 1 - ((starRingEnd ℂ) (nu m 0) * PP m 1).re) ≤ dB * (64 * vv m ^ 2) :=
    mul_le_mul_of_nonneg_left hl0 hdB
  have k4 : 0 ≤ dA * RR m 0 * (1 - (om m 0).re) := by
    apply mul_nonneg (mul_nonneg hdA (by linarith)) (by linarith)
  have k5 : eta m * RR m 0 ≤ eta m := by nlinarith
  nlinarith

theorem I1_ineq {dA dB α β U : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB)
    (hl : ‖lamI m dA dB α β 1‖ ≤ (1 - dB) * RR m 1 + dA * RR m 0 + 128 * eta m * U) :
    (-8 * α) * aa1 m + (8 * β) * bb1 m ≤ eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dA := by
  have hre := Complex.re_le_norm ((starRingEnd ℂ) (nu m 1) * lamI m dA dB α β 1)
  rw [norm_mul, Complex.norm_conj, nu_norm hm, one_mul, re_proj1 hm] at hre
  have hl0 := leak1 hm
  have hr := (RR_bounds hm 1).2
  have hr0 := (RR_bounds hm 1).1
  have ho := om_re_le hm 1
  have he := eta_pos hm
  have k3 : dA * (RR m 0 - ((starRingEnd ℂ) (nu m 1) * PP m 0).re) ≤ dA * (64 * vv m ^ 2) :=
    mul_le_mul_of_nonneg_left hl0 hdA
  have k4 : 0 ≤ dB * RR m 1 * (1 - (om m 1).re) := by
    apply mul_nonneg (mul_nonneg hdB (by linarith)) (by linarith)
  have k5 : eta m * RR m 1 ≤ eta m := by nlinarith
  nlinarith

theorem tz_pos : 0 < tz := Real.log_pos (by norm_num)

theorem exp_le_of_tz {τ : ℝ} (hτ : |τ| ≤ tz) : Real.exp τ ≤ 4 / 3 ∧ Real.exp (-τ) ≤ 4 / 3 := by
  have h43 : Real.exp tz = 4 / 3 := Real.exp_log (by norm_num)
  have := abs_le.mp hτ
  constructor
  · rw [← h43]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [← h43]; exact Real.exp_le_exp.mpr (by linarith)

end

theorem sigma0_aux {τ dA dB R0 R1 U η : ℝ} (hE2 : Real.exp (-τ) ≤ 4 / 3) (hdB : 0 ≤ dB)
    (hR1 : 0 ≤ R1) (hR1' : R1 ≤ 51 / 100) (hη : 0 ≤ η) (hU0 : 0 ≤ U) (hU : U ≤ 5)
    (hL : 45 / 100 ≤ dB * R1 + (1 - dA) * R0 + 128 * η * U) :
    Real.exp (-τ) * (dB * R1 + (1 - dA) * Real.exp τ * R0 + 128 * η * U) ≤
      (1 + (dB + 640 * η)) * (dB * R1 + (1 - dA) * R0 + 128 * η * U) := by
  have hX : 0 ≤ dB * R1 + 128 * η * U := by positivity
  have e1 : Real.exp (-τ) * (dB * R1 + (1 - dA) * Real.exp τ * R0 + 128 * η * U) =
      Real.exp (-τ) * (dB * R1 + 128 * η * U) + (1 - dA) * R0 := by
    rw [Real.exp_neg]; field_simp; ring
  have e2 : Real.exp (-τ) * (dB * R1 + 128 * η * U) ≤ 4 / 3 * (dB * R1 + 128 * η * U) :=
    mul_le_mul_of_nonneg_right hE2 hX
  have e3 : dB * R1 ≤ dB * (51 / 100) := mul_le_mul_of_nonneg_left hR1' hdB
  have e5 : η * U ≤ η * 5 := mul_le_mul_of_nonneg_left hU hη
  have e4 : 0 ≤ (dB + 640 * η) * (dB * R1 + (1 - dA) * R0 + 128 * η * U - 45 / 100) :=
    mul_nonneg (by positivity) (by linarith)
  rw [e1]
  nlinarith

theorem sigma1_aux {τ dA dB R0 R1 U η : ℝ} (hE1 : Real.exp τ ≤ 4 / 3) (hdA : 0 ≤ dA)
    (hR0 : 0 ≤ R0) (hR0' : R0 ≤ 51 / 100)
    (hL : 45 / 100 ≤ (1 - dB) * R1 + dA * R0 + 128 * η * U) :
    (1 - dB) * R1 + dA * Real.exp τ * R0 + 128 * η * U ≤
      (1 + dA) * ((1 - dB) * R1 + dA * R0 + 128 * η * U) := by
  have e3 : dA * Real.exp τ * R0 ≤ dA * (4 / 3) * R0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hdA) hR0
  have e4 : 0 ≤ dA * ((1 - dB) * R1 + dA * R0 + 128 * η * U - 45 / 100) :=
    mul_nonneg hdA (by linarith)
  have e5 : dA * R0 ≤ dA * (51 / 100) := mul_le_mul_of_nonneg_left hR0' hdA
  nlinarith

set_option maxHeartbeats 4000000 in
theorem continuing_close {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    [Nonempty Z] (hn : Fintype.card Z ≤ m) (K : ContinuingClass m Z)
    {t₁ t₂ : ℝ} (h₁ : uu m / 4 ≤ t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ uu m / 2)
    (he₁ : |K.err t₁| ≤ 3 * dlt m) (he₂ : |K.err t₂| ≤ 3 * dlt m) :
    t₂ - t₁ < (Fintype.card Z : ℝ) * uu m / (1024 * m) := by
  classical
  by_contra hgap
  push_neg at hgap
  have hn1 : (1 : ℝ) ≤ (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnm : (Fintype.card Z : ℝ) ≤ m := by exact_mod_cast hn
  obtain ⟨T, hTdef⟩ : ∃ T, T = cst / (Fintype.card Z : ℝ) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hTdef]; exact div_pos cst_pos (by linarith)
  have hT : T ≤ 1 / 2 ^ 200 := by
    rw [hTdef]; exact (div_le_self cst_pos.le hn1).trans cst_le
  have heta : eta m ≤ uu m ^ 6 * T := by rw [hTdef]; exact eta_le_T hm hn1 hnm
  obtain ⟨q, hqd, hq⟩ := Rem_factor hm K
  obtain ⟨hdA0, hdA1⟩ := dA_mem hm K
  obtain ⟨hdB0, hdB1⟩ := dB_mem hm K
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = q.coeff 2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = q.coeff 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = q.coeff 0 - q.coeff 2 := ⟨_, rfl⟩
  have hu := uu_pos hm
  have hv := vv_pos hm
  have ht1 : 0 ≤ t₁ := le_trans (by positivity) h₁
  have ha1 : |t₁| ≤ uu m := by rw [abs_of_nonneg ht1]; linarith
  have hE : ∀ t, |t| ≤ uu m → K.err t =
      dB K * AA m 1 t - dA K * AA m 0 t + e0 + (α * t + β) / (1 + t ^ 2) := by
    intro t ht; rw [err_formula K hqd hq t (Bp_ne_small hm ht), he0, hα, hβ]
  have he0b : |e0| ≤ 3 + |α| + |β| :=
    e0_bound hm hdA0 hdA1 hdB0 hdB1 ht1 (by linarith) (by rw [← hE t₁ ha1]; exact he₁)
  obtain ⟨U, hUdef⟩ : ∃ U, U = 1 + |e0| + |α| + |β| := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by
    rw [hUdef]; have := abs_nonneg e0; have := abs_nonneg α; have := abs_nonneg β; linarith
  have hU : U ≤ 4 + 2 * |α| + 2 * |β| := by rw [hUdef]; linarith
  -- far tilt
  have hQ0 : ∀ t, (Bp m).eval t ≠ 0 → (K.Q 0).eval t / (Bp m).eval t =
      dB K * AA m 1 t + (1 - dA K) * AA m 0 t + gg 0 t + e0 + (α * t + β) / (1 + t ^ 2) := by
    intro t ht; rw [Q0_real K hqd hq t ht, he0, hα, hβ]
  have hQ1 : ∀ t, (Bp m).eval t ≠ 0 → (K.Q 1).eval t / (Bp m).eval t =
      (1 - dB K) * AA m 1 t + dA K * AA m 0 t +
        (1 - gg 0 t - e0 - (α * t + β) / (1 + t ^ 2)) := by
    intro t ht; rw [Q1_real K hqd hq t ht, he0, hα, hβ]
  obtain ⟨r0b, r0b'⟩ := RR_bounds hm 0
  obtain ⟨r1b, r1b'⟩ := RR_bounds hm 1
  let L : Fin 2 → ℝ → ℝ := ![fun τ => dB K * RR m 1 + (1 - dA K) * Real.exp τ * RR m 0 +
      128 * eta m * U, fun τ => (1 - dB K) * RR m 1 + dA K * Real.exp τ * RR m 0 +
      128 * eta m * U]
  have hsub : ∀ τ : ℝ, |τ| ≤ tz → ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      (∀ j, ∑ k, (RR m 1 * K.B 0 1 j k + Real.exp τ * RR m 0 * K.B 0 0 j k) * r k ≤
        L 0 τ * r j) ∧
      (∀ j, ∑ k, (RR m 1 * K.B 1 1 j k + Real.exp τ * RR m 0 * K.B 1 0 j k) * r k ≤
        L 1 τ * r j) := by
    intro τ hτ
    have := far_tilt hm K.B K.B_nonneg (fun y t => (K.Q y).eval t / (Bp m).eval t) K.far
      hdA0 hdA1 hdB0 hdB1 hQ0 hQ1 r0b r0b' r1b r1b' hτ
    rw [← hUdef] at this
    exact this
  -- eigenvector at `i`
  obtain ⟨w, hw, heig⟩ := eig_I hm K (PP_sum hm) (th_gam0 hm) (th_gam1 hm) hqd hq
  rw [← hα, ← hβ] at heig
  set lam := lamI m (dA K) (dB K) α β with hlam
  -- domination at zero tilt
  obtain ⟨r, hr, hC0, hC1⟩ := hsub 0 (by rw [abs_zero]; exact (tz_pos hm).le)
  have hMC : ∀ y : Fin 2, ∀ j k, ‖PP m 0 * (K.B y 0 j k : ℂ) + PP m 1 * (K.B y 1 j k : ℂ)‖ ≤
      RR m 1 * K.B y 1 j k + Real.exp 0 * RR m 0 * K.B y 0 j k := by
    intro y j k
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (K.B_nonneg _ _ _ _), abs_of_nonneg (K.B_nonneg _ _ _ _),
      Real.exp_zero]
    simp only [RR]
    ring
  have hl0 : ‖lam 0‖ ≤ L 0 0 := dom_bound _ _ (hMC 0) r hr hC0 w hw (heig 0)
  have hl1 : ‖lam 1‖ ≤ L 1 0 := dom_bound _ _ (hMC 1) r hr hC1 w hw (heig 1)
  have hL00 : L 0 0 = dB K * RR m 1 + (1 - dA K) * RR m 0 + 128 * eta m * U := by
    simp [L, Real.exp_zero]
  have hL10 : L 1 0 = (1 - dB K) * RR m 1 + dA K * RR m 0 + 128 * eta m * U := by
    simp [L, Real.exp_zero]
  rw [hL00] at hl0
  rw [hL10] at hl1
  -- the LP
  have hI0 := I0_ineq hm hdA0 hdB0 hl0
  have hI1 := I1_ineq hm hdA0 hdB0 hl1
  have hD := deriv_ineq hm hn1 hdA0 hdB0 h₁ h₁₂ h₂ K.err hE he₁ he₂ hgap
  obtain ⟨ca0, ca0', cb0, cb0', ca1, ca1', cb1, cb1'⟩ := coef_bounds hm
  have e8a : |-8 * α| = 8 * |α| := by rw [abs_mul]; norm_num
  have e8b : |8 * β| = 8 * |β| := by rw [abs_mul]; norm_num
  have hLP := lp_solve hm hn1 hnm (dA := dA K) (dB := dB K) (H := -8 * α) (J := 8 * β) (U := U)
    hdA0 hdB0 (by rw [e8a, e8b]; linarith) ca0 ca0' cb0 cb0' ca1 ca1' cb1 cb1' hI0 hI1
    (by rw [e8a, e8b]; linarith)
  rw [← hTdef] at hLP
  obtain ⟨hb, ha, hH, hJ⟩ := hLP
  obtain ⟨sA, sB, sU, s8a, sZ⟩ := post_small hm hT0 hT hdA0 hdB0 hU hb ha hH hJ
  have hR0 : 0 < RR m 0 := by linarith
  have hR1 : 0 < RR m 1 := by linarith
  have he := eta_pos hm
  have hηU : 0 ≤ 128 * eta m * U := by positivity
  have hL00b : 45 / 100 ≤ L 0 0 := by
    rw [hL00]
    have : (99 / 100) * (49 / 100) ≤ (1 - dA K) * RR m 0 :=
      mul_le_mul (by linarith) r0b (by norm_num) (by linarith)
    have : 0 ≤ dB K * RR m 1 := mul_nonneg hdB0 hR1.le
    linarith
  have hL10b : 45 / 100 ≤ L 1 0 := by
    rw [hL10]
    have : (99 / 100) * (49 / 100) ≤ (1 - dB K) * RR m 1 :=
      mul_le_mul (by linarith) r1b (by norm_num) (by linarith)
    have : 0 ≤ dA K * RR m 0 := mul_nonneg hdA0 hR0.le
    linarith
  have hbb0 : 0 ≤ bb0 m := le_trans (by positivity) cb0
  have hbb1 : 0 ≤ bb1 m := le_trans (by positivity) cb1
  have haa1 : 0 ≤ aa1 m := le_trans (by positivity) ca1
  have huv2 : uu m ^ 2 ≤ vv m ^ 2 := by have := (uu_lt_vv hm).le; gcongr
  have huv1 : uu m ≤ vv m := (uu_lt_vv hm).le
  -- κ bounds
  have hcn : ∀ y, ‖(starRingEnd ℂ) (nu m y)‖ = 1 := fun y => by
    rw [Complex.norm_conj, nu_norm hm]
  obtain ⟨k0n, k0r, k0i⟩ := kappa_gen hm (z := (starRingEnd ℂ) (nu m 0) * lam 0)
    (D := 2 ^ 22 * vv m ^ 2 * T) (Iz := 6 * 2 ^ 20 * uu m * T) hL00b
    (by rw [norm_mul, hcn, one_mul, hL00]; exact hl0)
    (by
      have h1 := deficit0 hm hdA0 hdB0 (α := α) (β := β) (U := U)
      have h2 := deficit_small hm (dB := 0) hT0 hT heta (by linarith) sU (Or.inr hb) hdB0 s8a hJ ca0 ca0'
        hbb0 cb0'
      rw [hL00]; linarith)
    ((im_proj hm _ _ _ _ 0).trans sZ)
  obtain ⟨k1n, k1r, k1i⟩ := kappa_gen hm (z := (starRingEnd ℂ) (nu m 1) * lam 1)
    (D := 2 ^ 22 * vv m ^ 2 * T) (Iz := 6 * 2 ^ 20 * uu m * T) hL10b
    (by rw [norm_mul, hcn, one_mul, hL10]; exact hl1)
    (by
      have h1 := deficit1 hm hdA0 hdB0 (α := α) (β := β) (U := U)
      have h2 := deficit_small hm (dB := 0) hT0 hT heta (by linarith) sU (Or.inl ha) hdA0 s8a hJ haa1
        (by linarith) hbb1 (by linarith)
      rw [hL10]; linarith)
    ((im_proj hm _ _ _ _ 1).trans sZ)
  let κ : Fin 2 → ℂ := ![(starRingEnd ℂ) (nu m 0) * lam 0 / (L 0 0 : ℂ),
    (starRingEnd ℂ) (nu m 1) * lam 1 / (L 1 0 : ℂ)]
  have hT' : T = cst / (Fintype.card Z : ℝ) := hTdef
  have hDle : 2 ^ 22 * vv m ^ 2 * T / (45 / 100) ≤ 2 ^ 24 * vv m ^ 2 * T := by
    have hX : 0 ≤ vv m ^ 2 * T := by positivity
    calc 2 ^ 22 * vv m ^ 2 * T / (45 / 100) = (2 ^ 22 / (45 / 100)) * (vv m ^ 2 * T) := by ring
      _ ≤ 2 ^ 24 * (vv m ^ 2 * T) := mul_le_mul_of_nonneg_right (by norm_num) hX
      _ = _ := by ring
  have hIle : 6 * 2 ^ 20 * uu m * T / (45 / 100) ≤ 2 ^ 24 * uu m * T := by
    have hX : 0 ≤ uu m * T := by positivity
    calc 6 * 2 ^ 20 * uu m * T / (45 / 100) = (6 * 2 ^ 20 / (45 / 100)) * (uu m * T) := by ring
      _ ≤ 2 ^ 24 * (uu m * T) := mul_le_mul_of_nonneg_right (by norm_num) hX
      _ = _ := by ring
  have hκn : ∀ y, ‖κ y‖ ≤ 1 := Fin.forall_fin_two.mpr ⟨k0n, k1n⟩
  have hκre : ∀ y, 1 - 2 ^ 24 * vv m ^ 2 * (cst / Fintype.card Z) ≤ (κ y).re := by
    rw [← hT']
    exact Fin.forall_fin_two.mpr ⟨le_trans (by linarith) k0r, le_trans (by linarith) k1r⟩
  have hκim : ∀ y, |(κ y).im| ≤ 2 ^ 24 * uu m * (cst / Fintype.card Z) := by
    rw [← hT']
    exact Fin.forall_fin_two.mpr ⟨k0i.trans hIle, k1i.trans hIle⟩
  -- σ bounds
  have hL0τ : ∀ τ, L 0 τ = dB K * RR m 1 + (1 - dA K) * Real.exp τ * RR m 0 + 128 * eta m * U :=
    fun τ => rfl
  have hL1τ : ∀ τ, L 1 τ = (1 - dB K) * RR m 1 + dA K * Real.exp τ * RR m 0 + 128 * eta m * U :=
    fun τ => rfl
  have hσ0 : 0 ≤ dB K + 640 * eta m := by positivity
  have hL0 : ∀ τ : ℝ, |τ| ≤ tz → Real.exp (-τ) * L 0 τ ≤ (1 + (dB K + 640 * eta m)) * L 0 0 := by
    intro τ hτ
    rw [hL0τ, hL00]
    exact sigma0_aux (exp_le_of_tz hm hτ).2 hdB0 hR1.le r1b' he.le (by linarith) sU
      (by rw [← hL00]; exact hL00b)
  have hL1 : ∀ τ : ℝ, |τ| ≤ tz → L 1 τ ≤ (1 + dA K) * L 1 0 := by
    intro τ hτ
    rw [hL1τ, hL10]
    exact sigma1_aux (exp_le_of_tz hm hτ).1 hdA0 hR0.le r0b' (by rw [← hL10]; exact hL10b)
  have hσ0' : dB K + 640 * eta m ≤ 2 ^ 22 * uu m * (cst / Fintype.card Z) := by
    rw [← hT']
    have h6 : uu m ^ 6 ≤ uu m := pow_le_of_le_one hu.le
      ((uu_small hm).trans (by norm_num)) (by norm_num)
    have : eta m ≤ uu m * T := heta.trans (mul_le_mul_of_nonneg_right h6 hT0.le)
    have : 0 ≤ uu m * T := by positivity
    linarith
  have hσ1' : dA K ≤ 2 ^ 22 * uu m * (cst / Fintype.card Z) := by
    rw [← hT']
    have := mul_le_mul_of_nonneg_right (vv_le_two hm) hT0.le
    have : 0 ≤ uu m * T := by positivity
    linarith
  -- phase and eigen-equation in the form of the word test
  obtain ⟨φ, hφ, hPP0⟩ := PP_phase hm
  obtain ⟨p, hpdef⟩ : ∃ p, p = PP m 1 / (RR m 1 : ℂ) := ⟨_, rfl⟩
  have hR1c : (RR m 1 : ℂ) ≠ 0 := by exact_mod_cast hR1.ne'
  have hR0c : (RR m 0 : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hPP1 : PP m 1 ≠ 0 := by
    intro h; have : RR m 1 = 0 := by simp [RR, h]
    linarith
  have hp : p ≠ 0 := by rw [hpdef]; exact div_ne_zero hPP1 hR1c
  have hp1 : p * (RR m 1 : ℂ) = PP m 1 := by rw [hpdef]; field_simp
  have hp0 : p * Complex.exp ((φ : ℂ) * I) * (RR m 0 : ℂ) = PP m 0 := by
    rw [hPP0, hpdef]; ring
  have heig' : ∀ y j, ∑ k, (p * (RR m 1 : ℂ) * (K.B y 1 j k : ℂ) +
      p * Complex.exp ((φ : ℂ) * I) * (RR m 0 : ℂ) * (K.B y 0 j k : ℂ)) * w k = lam y * w j := by
    intro y j
    rw [← heig y j]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp1, hp0]
    ring
  have hnn : ∀ y, nu m y * (starRingEnd ℂ) (nu m y) = 1 := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, nu_norm hm]; simp
  have hL0c : ((L 0 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < L 0 0).ne'
  have hL1c : ((L 1 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < L 1 0).ne'
  have hlam1 : lam 1 = om m 1 * p * κ 1 * (L 1 0 : ℂ) := by
    have : om m 1 * p = nu m 1 := by rw [hpdef, nu]; ring
    rw [this]
    simp only [κ, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    linear_combination (-(lam 1)) * hnn 1
  have hlam0 : lam 0 = om m 0 * p * Complex.exp ((φ : ℂ) * I) * κ 0 * (L 0 0 : ℂ) := by
    have : om m 0 * p * Complex.exp ((φ : ℂ) * I) = nu m 0 := by
      rw [nu, ← hp0]; field_simp
    rw [this]
    simp only [κ, Matrix.cons_val_zero]
    field_simp
    linear_combination (-(lam 0)) * hnn 0
  exact word_test hm hn K.B K.B_nonneg hR0 hR1 L
    (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩) hsub hσ0 hdA0 hL0 hL1 hσ0' hσ1' hφ p hp
    w hw lam κ heig' hlam1 hlam0 hκn hκre hκim

end Release010.TwoThirds
