import CatalystSize.PR3CubeRoot.CubicAlg
import CatalystSize.PR3CubeRoot.Tangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # AG1–AG2: the cubic comparison piece on an `N`-gon -/

open scoped Matrix
open Real

noncomputable section
namespace Release010.Approximate.PR3H

/-! ## Polynomial bounds on `[0,1]` -/

section bounds
variable {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
include ht0 ht1

private theorem pw : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 ∧ 0 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 :=
  ⟨by positivity, by nlinarith, by positivity, by nlinarith [pow_le_one₀ ht0 ht1 (n := 2)]⟩

theorem e1_abs (q : ℝ) : |e1 q t| ≤ |q| / 16 := by
  have h : 0 ≤ (1 - t) ^ 3 ∧ (1 - t) ^ 3 ≤ 1 :=
    ⟨pow_nonneg (by linarith) 3, pow_le_one₀ (by linarith) (by linarith)⟩
  unfold e1; rw [mul_div_assoc, abs_mul]
  have : |(1 - t) ^ 3 / 16| ≤ 1 / 16 := by
    rw [abs_of_nonneg (div_nonneg h.1 (by norm_num))]; linarith
  calc |q| * |(1 - t) ^ 3 / 16| ≤ |q| * (1 / 16) := by gcongr
    _ = |q| / 16 := by ring

theorem e2r_abs (q : ℝ) : |e2r q t| ≤ |q| := by
  obtain ⟨a, b, c, d⟩ := pw ht0 ht1
  have : |(19 * t ^ 3 + 15 * t ^ 2 - 75 * t + 25) / 100| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  unfold e2r; rw [neg_mul, neg_div, abs_neg, mul_div_assoc, abs_mul]
  calc |q| * _ ≤ |q| * 1 := by gcongr
    _ = |q| := mul_one _

theorem e2i_abs (q : ℝ) : |e2i q t| ≤ |q| := by
  obtain ⟨a, b, c, d⟩ := pw ht0 ht1
  have : |(41 * t ^ 3 - 165 * t ^ 2 + 75 * t + 25) / 200| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  unfold e2i; rw [mul_div_assoc, abs_mul]
  calc |q| * _ ≤ |q| * 1 := by gcongr
    _ = |q| := mul_one _

theorem M1_abs (i l : Fin 3) : |M1 t i l| ≤ 5 := by
  obtain ⟨a, b, c, d⟩ := pw ht0 ht1
  have h5 : 0 ≤ (t - 1) ^ 2 * (5 * t + 3) ∧ (t - 1) ^ 2 * (5 * t + 3) ≤ 8 := by
    constructor
    · positivity
    · have : (t - 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith
  fin_cases i <;> fin_cases l <;> simp [M1] <;>
    rw [abs_le] <;> constructor <;> nlinarith

end bounds

theorem L0_identity (q t : ℝ) :
    e1 q t - (3 / 5 * e2r q t + 4 / 5 * e2i q t) = q * L0 t := by
  unfold e1 e2r e2i L0; ring

theorem cos_sq_ge {N : ℕ} (hN : 3 ≤ N) : 1 - 16 / (N : ℝ) ^ 2 ≤ Real.cos (π / N) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hc := Real.one_sub_sq_div_two_le_cos (x := π / N)
  have hx : (π / N) ^ 2 ≤ 16 / (N : ℝ) ^ 2 := by
    rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have hx1 : (π / N) ^ 2 ≤ 2 := by
    have : 16 / (N : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have h0 : 0 ≤ 1 - (π / N) ^ 2 / 2 := by linarith
  have := mul_le_mul hc hc h0 (h0.trans hc)
  nlinarith

/-! ## Encodings are nonnegative -/

theorem cs_abs {N : ℕ} (j : Fin N) : |cs j| ≤ 1 := Real.abs_cos_le_one _
theorem sn_abs {N : ℕ} (j : Fin N) : |sn j| ≤ 1 := Real.abs_sin_le_one _

theorem enc_lower {N : ℕ} (hN : 0 < N) (w : Fin 3 → ℝ) (j : Fin N) :
    -(|w 0| + 3 / 2 * (|w 1| + |w 2|)) / N ≤ enc N w j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold enc gain
  apply div_le_div_of_nonneg_right _ hNpos.le
  have h1 : -|w 1| ≤ cs j * w 1 := by
    have := abs_mul (cs j) (w 1)
    have := neg_abs_le (cs j * w 1)
    have : |cs j| * |w 1| ≤ |w 1| := mul_le_of_le_one_left (abs_nonneg _) (cs_abs j)
    linarith
  have h2 : -|w 2| ≤ sn j * w 2 := by
    have := abs_mul (sn j) (w 2)
    have := neg_abs_le (sn j * w 2)
    have : |sn j| * |w 2| ≤ |w 2| := mul_le_of_le_one_left (abs_nonneg _) (sn_abs j)
    linarith
  have h0 := neg_abs_le (w 0)
  nlinarith

theorem dec_abs {N : ℕ} (k : Fin N) (l : Fin 3) : |dec k l| ≤ 4 / 3 := by
  have h1 := cs_abs k
  have h2 := sn_abs k
  have e : |(2:ℝ) / (3 / 2)| = 4 / 3 := by norm_num
  fin_cases l <;> simp [dec, gain, abs_mul, e] <;> linarith

theorem rankOp_nonneg {N : ℕ} (hN : 0 < N) (A R : Matrix (Fin 3) (Fin 3) ℝ) {δ : ℝ}
    (hδ : 384 * δ ≤ 1) (hAR : ∀ i l, |A i l - R i l| ≤ δ)
    (hR : ∀ (j k : Fin N), 1 / (24 * N) ≤ enc N (R *ᵥ dec k) j) (j k : Fin N) :
    0 ≤ rankOp N A j k := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : A *ᵥ dec k = R *ᵥ dec k + (A - R) *ᵥ dec k := by
    rw [Matrix.sub_mulVec]; abel
  have hw : ∀ i, |((A - R) *ᵥ dec k) i| ≤ 4 * δ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply]
    have b0 := mul_le_mul (hAR i 0) (dec_abs k 0) (abs_nonneg _) ((abs_nonneg _).trans (hAR i 0))
    have b1 := mul_le_mul (hAR i 1) (dec_abs k 1) (abs_nonneg _) ((abs_nonneg _).trans (hAR i 1))
    have b2 := mul_le_mul (hAR i 2) (dec_abs k 2) (abs_nonneg _) ((abs_nonneg _).trans (hAR i 2))
    rw [← abs_mul] at b0 b1 b2
    calc _ ≤ |(A i 0 - R i 0) * dec k 0| + |(A i 1 - R i 1) * dec k 1|
          + |(A i 2 - R i 2) * dec k 2| := abs_add_three _ _ _
      _ ≤ 4 * δ := by linarith
  have hlow := enc_lower hN ((A - R) *ᵥ dec k) j
  have h1 := hR j k
  simp only [rankOp, Matrix.of_apply]
  rw [hsplit, enc_add, Pi.add_apply]
  have : -(|((A - R) *ᵥ dec k) 0| + 3 / 2 * (|((A - R) *ᵥ dec k) 1| + |((A - R) *ᵥ dec k) 2|))
      / N ≥ -(1 / (24 * N)) := by
    rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_div_iff₀ hNpos (by positivity)]
    have := hw 0; have := hw 1; have := hw 2
    nlinarith
  linarith

theorem RE_enc {N : ℕ} (hN : 0 < N) (j k : Fin N) : 1 / (24 * N) ≤ enc N (RE *ᵥ dec k) j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e : enc N (RE *ᵥ dec k) j = (1 / 2 + cs k / 3) * (1 + 3 / 4 * cs j) / N := by
    simp [enc, gain, RE, dec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [e, div_le_div_iff₀ (by positivity) hNpos]
  have h1 := abs_le.mp (cs_abs j); have h2 := abs_le.mp (cs_abs k)
  have ha : 1 / 6 ≤ 1 / 2 + cs k / 3 := by linarith
  have hb : 1 / 4 ≤ 1 + 3 / 4 * cs j := by linarith
  have := mul_le_mul ha hb (by norm_num) (by linarith)
  nlinarith

theorem RIE_enc {N : ℕ} (hN : 0 < N) (j k : Fin N) : 1 / (24 * N) ≤ enc N (RIE *ᵥ dec k) j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e : enc N (RIE *ᵥ dec k) j = (1 / 2 - cs k / 3) * (1 + 3 / 4 * cs j) / N := by
    simp [enc, gain, RIE, dec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [e, div_le_div_iff₀ (by positivity) hNpos]
  have h1 := abs_le.mp (cs_abs j); have h2 := abs_le.mp (cs_abs k)
  have ha : 1 / 6 ≤ 1 / 2 - cs k / 3 := by linarith
  have hb : 1 / 4 ≤ 1 + 3 / 4 * cs j := by linarith
  have := mul_le_mul ha hb (by norm_num) (by linarith)
  nlinarith

end Release010.Approximate.PR3H
