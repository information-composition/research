import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! # A positive polynomial concentrated near zero on `[0,2]` -/

open Set Polynomial intervalIntegral
noncomputable section
namespace Release010.Approximate

/-- At `h = 2 sin² α`, these polynomials are the squared normalized
sine ratios at the frequencies `2^m`. -/
def sineRatio : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => (1 - C (1 / 2) * X) * (sineRatio m).comp (C 2 * X * (C 2 - X))

private theorem sineRatio_eval (m : ℕ) (h : ℝ) :
    (sineRatio (m + 1)).eval h = (1 - h / 2) * (sineRatio m).eval (2 * h * (2 - h)) := by
  simp [sineRatio, eval_comp]
  left
  ring

private theorem sineRatio_degree (m : ℕ) : (sineRatio m).natDegree + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp [sineRatio]
  | succ m ih =>
    have h₁ : (1 - C (1 / 2 : ℝ) * X).natDegree ≤ 1 := by
      have ha : (1 : Polynomial ℝ).natDegree ≤ 1 := by simp
      have hb : (C (1 / 2 : ℝ) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      simpa only [max_self] using natDegree_sub_le_of_le ha hb
    have h₂ : (C (2 : ℝ) * X * (C 2 - X)).natDegree ≤ 2 := by
      have ha : (C (2 : ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      have hc : (C (2 : ℝ)).natDegree ≤ 1 := by simp
      have hb : (C (2 : ℝ) - X).natDegree ≤ 1 := by
        simpa only [max_self] using natDegree_sub_le_of_le hc natDegree_X_le
      exact natDegree_mul_le.trans (by omega)
    have hcomp := natDegree_comp_le (p := sineRatio m) (q := C (2 : ℝ) * X * (C 2 - X))
    have hmul := natDegree_mul_le (p := (1 - C (1 / 2) * X : Polynomial ℝ))
      (q := (sineRatio m).comp (C 2 * X * (C 2 - X)))
    have hbound := Nat.mul_le_mul_left (sineRatio m).natDegree h₂
    rw [sineRatio, pow_succ]
    omega

private theorem sineRatio_bounds (m : ℕ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 2) :
    (sineRatio m).eval h ∈ Icc (0 : ℝ) 1 := by
  induction m generalizing h with
  | zero => simp [sineRatio]
  | succ m ih =>
    have hh' : 2 * h * (2 - h) ∈ Icc (0 : ℝ) 2 :=
      ⟨by positivity [sub_nonneg.mpr hh.2, hh.1], by nlinarith [sq_nonneg (h - 1)]⟩
    have hi := ih hh'
    rw [sineRatio_eval]
    exact ⟨mul_nonneg (by linarith [hh.2]) hi.1,
      mul_le_one₀ (by linarith [hh.1]) hi.1 hi.2⟩

private theorem sineRatio_zero (m : ℕ) : (sineRatio m).eval 0 = 1 := by
  induction m with
  | zero => simp [sineRatio]
  | succ m ih => simp [sineRatio_eval, ih]

private theorem sineRatio_trig (m : ℕ) (a : ℝ) :
    (sineRatio m).eval (2 * Real.sin a ^ 2) * ((2 : ℝ) ^ m * Real.sin a) ^ 2 =
      Real.sin ((2 : ℝ) ^ m * a) ^ 2 := by
  induction m generalizing a with
  | zero => simp [sineRatio]
  | succ m ih =>
    have hcos := Real.sin_sq_add_cos_sq a
    have h₁ : 1 - 2 * Real.sin a ^ 2 / 2 = Real.cos a ^ 2 := by linarith
    have h₂ : 2 * (2 * Real.sin a ^ 2) * (2 - 2 * Real.sin a ^ 2) =
        2 * Real.sin (2 * a) ^ 2 := by
      rw [Real.sin_two_mul]
      linear_combination (norm := ring_nf) -8 * Real.sin a ^ 2 * hcos
    rw [sineRatio_eval, h₁, h₂, show (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 from pow_succ _ _,
      mul_assoc ((2 : ℝ) ^ m) 2 a, ← ih (2 * a),
      Real.sin_two_mul]
    ring

private theorem sineRatio_times (m : ℕ) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 2) :
    (sineRatio m).eval h * ((2 : ℝ) ^ m) ^ 2 * h ≤ 2 := by
  let a := Real.arcsin (Real.sqrt (h / 2))
  have hs : Real.sin a = Real.sqrt (h / 2) := Real.sin_arcsin (by linarith [Real.sqrt_nonneg (h / 2)])
    (Real.sqrt_le_one.mpr (by linarith [hh.2]))
  have hh' : h = 2 * Real.sin a ^ 2 := by rw [hs, Real.sq_sqrt (by positivity [hh.1])]; ring
  rw [hh']
  have h := sineRatio_trig m a
  nlinarith only [h, Real.sin_sq_le_one ((2 : ℝ) ^ m * a)]

private theorem sineRatio_near (m : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hn : h ≤ 1 / (2 * ((2 : ℝ) ^ m) ^ 2)) : 1 / 4 ≤ (sineRatio m).eval h := by
  by_cases hz : h = 0
  · norm_num [hz, sineRatio_zero]
  let L := (2 : ℝ) ^ m
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hn' : h * (2 * L ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hn
  have hsmall : h ≤ 2 := by
    have hs : 1 ≤ L ^ 2 := one_le_pow₀ hL
    nlinarith [mul_nonneg hh (show 0 ≤ L ^ 2 - 1 by linarith)]
  let a := Real.arcsin (Real.sqrt (h / 2))
  have ha : 0 ≤ a := Real.arcsin_nonneg.mpr (by positivity)
  have hb : a ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hs : Real.sin a = Real.sqrt (h / 2) := Real.sin_arcsin (by linarith [Real.sqrt_nonneg (h / 2)])
    (Real.sqrt_le_one.mpr (by linarith))
  have hs₁ : 0 < Real.sin a := by rw [hs]; positivity [lt_of_le_of_ne hh (Ne.symm hz)]
  have hh' : h = 2 * Real.sin a ^ 2 := by rw [hs, Real.sq_sqrt (by positivity)]; ring
  have hsL : L * Real.sin a ≤ 1 / 2 := by
    apply le_of_not_gt
    intro he
    have hsq := pow_lt_pow_left₀ he (by norm_num : (0 : ℝ) ≤ 1 / 2) (by decide : (2 : ℕ) ≠ 0)
    rw [hh'] at hn'
    nlinarith only [hsq, hn']
  have hj (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ Real.pi / 2) : b / 2 ≤ Real.sin b := by
    have hp : (1 / 2 : ℝ) ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    linarith [Real.mul_le_sin hb₀ hb₁, mul_le_mul_of_nonneg_right hp hb₀]
  have hLa : L * a ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_left (hj a ha hb) (show 0 ≤ L by linarith)
    linarith
  have hsin : (L * Real.sin a) / 2 ≤ Real.sin (L * a) := by
    have hp := mul_le_mul_of_nonneg_left (Real.sin_le ha) (show 0 ≤ L by linarith)
    linarith [hj (L * a) (by positivity) (by linarith [Real.two_le_pi])]
  have hsq := pow_le_pow_left₀ (show 0 ≤ L * Real.sin a / 2 by positivity) hsin 2
  have hid := sineRatio_trig m a
  rw [← hh'] at hid
  have hp : 0 < (L * Real.sin a) ^ 2 := by positivity
  apply (le_of_mul_le_mul_right ?_ hp)
  change 1 / 4 * (L * Real.sin a) ^ 2 ≤ (sineRatio m).eval h * (L * Real.sin a) ^ 2
  rw [show (sineRatio m).eval h * (L * Real.sin a) ^ 2 = Real.sin (L * a) ^ 2 from hid]
  nlinarith only [hsq]


private def mass (m : ℕ) : ℝ := ∫ h in (0 : ℝ)..2, (sineRatio m).eval h ^ 3

private def first (m : ℕ) : ℝ := ∫ h in (0 : ℝ)..2, h * (sineRatio m).eval h ^ 3

private theorem poly_cont (m : ℕ) : Continuous (fun h : ℝ => (sineRatio m).eval h ^ 3) :=
  (sineRatio m).continuous.pow 3

private theorem mass_lower (m : ℕ) :
    1 / (128 * ((2 : ℝ) ^ m) ^ 2) ≤ mass m := by
  let L := (2 : ℝ) ^ m
  let b := 1 / (2 * L ^ 2)
  have hL : 0 < L := by positivity
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hb : 0 ≤ b := by positivity
  have hb₂ : b ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [one_le_pow₀ hL₁ (n := 2)]
  have hl : ∫ h in (0 : ℝ)..b, (1 / 64 : ℝ) ≤ ∫ h in (0 : ℝ)..b, (sineRatio m).eval h ^ 3 := by
    apply integral_mono_on hb (continuous_const.intervalIntegrable _ _) ((poly_cont m).intervalIntegrable _ _)
    intro h hh
    have hi := sineRatio_near m hh.1 hh.2
    calc
      1 / 64 = (1 / 4 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hi 3
  rw [integral_const] at hl
  have hr : 0 ≤ ∫ h in b..2, (sineRatio m).eval h ^ 3 := by
    apply integral_nonneg hb₂
    intro h hh
    exact pow_nonneg (sineRatio_bounds m ⟨hb.trans hh.1, hh.2⟩).1 _
  rw [mass, ← integral_add_adjacent_intervals (b := b) ((poly_cont m).intervalIntegrable _ _)
    ((poly_cont m).intervalIntegrable _ _)]
  calc
    _ = (b - 0) • (1 / 64 : ℝ) := by change 1 / (128 * L ^ 2) = (b - 0) * (1 / 64); dsimp [b]; ring
    _ ≤ _ := by linarith

private theorem first_bounds (m : ℕ) :
    0 ≤ first m ∧ first m ≤ 9 / (((2 : ℝ) ^ m) ^ 4) := by
  let L := (2 : ℝ) ^ m
  let b := 1 / L ^ 2
  have hL : 0 < L := by positivity
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hb : 0 < b := by positivity
  have hb₂ : b ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [one_le_pow₀ hL₁ (n := 2)]
  have hi : Continuous (fun h : ℝ => h * (sineRatio m).eval h ^ 3) :=
    continuous_id.mul (poly_cont m)
  refine ⟨integral_nonneg (by norm_num) (fun h hh => mul_nonneg hh.1
    (pow_nonneg (sineRatio_bounds m hh).1 _)), ?_⟩
  have hleft : (∫ h in (0 : ℝ)..b, h * (sineRatio m).eval h ^ 3) ≤ b ^ 2 / 2 := by
    have h := integral_mono_on (μ := MeasureTheory.volume) hb.le (hi.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
      (fun h hh => mul_le_of_le_one_right hh.1
        (pow_le_one₀ (sineRatio_bounds m ⟨hh.1, hh.2.trans hb₂⟩).1
          (sineRatio_bounds m ⟨hh.1, hh.2.trans hb₂⟩).2))
    simp only [id_eq] at h
    rw [integral_id] at h
    simpa using h
  have hcont : ContinuousOn (fun h : ℝ => (h ^ 2)⁻¹) (Icc b 2) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun h hh => pow_ne_zero _ (hb.trans_le hh.1).ne')
  have hin : IntervalIntegrable (fun h : ℝ => (h ^ 2)⁻¹) MeasureTheory.volume b 2 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le hb₂] using hcont
  have hright : (∫ h in b..2, h * (sineRatio m).eval h ^ 3) ≤
      (8 / L ^ 6) * (b⁻¹ - (2 : ℝ)⁻¹) := by
    calc
      _ ≤ ∫ h in b..(2 : ℝ), (8 / L ^ 6) * (h ^ 2)⁻¹ := by
        apply integral_mono_on hb₂ (hi.intervalIntegrable _ _) (hin.const_mul _)
        intro h hh
        have hp : 0 < h := hb.trans_le hh.1
        have hmem : h ∈ Icc 0 2 := ⟨hp.le, hh.2⟩
        have hpt : (sineRatio m).eval h ≤ 2 / (L ^ 2 * h) := by
          apply (le_div_iff₀ (by positivity)).mpr
          simpa only [mul_assoc] using sineRatio_times m hmem
        calc
          _ ≤ h * (2 / (L ^ 2 * h)) ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sineRatio_bounds m hmem).1 hpt 3) hp.le
          _ = _ := by field_simp; ring
      _ = _ := by
        rw [integral_const_mul]
        have hh (x : ℝ) : (x ^ 2)⁻¹ = x ^ (-2 : ℤ) := by simp <;> rfl
        simp_rw [hh]
        rw [integral_zpow (n := -2) (Or.inr ⟨by decide, by simp [uIcc_of_le hb₂, hb.not_ge]⟩)]
        norm_num [hL.ne']
        ring
  rw [first, ← integral_add_adjacent_intervals (b := b) (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  apply (add_le_add hleft hright).trans
  have hB : b⁻¹ = L ^ 2 := by simp [b]
  rw [hB]
  dsimp only [b]
  change (1 / L ^ 2) ^ 2 / 2 + (8 / L ^ 6) * (L ^ 2 - (2 : ℝ)⁻¹) ≤ 9 / L ^ 4
  field_simp
  nlinarith [sq_nonneg L]

/-- One copy of the polynomial on `[0,2]` has average one. Its
first moment is bounded by `1152/4^m`, while its degree is below `3·2^m`. -/
theorem concentratedPolynomial (m : ℕ) :
    ∃ (P : Polynomial ℝ) (η : ℝ), P.natDegree ≤ 3 * 2 ^ m ∧
      (∀ h ∈ Icc (0 : ℝ) 2, 0 ≤ P.eval h) ∧
      (∫ h in (0 : ℝ)..2, P.eval h) / 2 = 1 ∧
      (∫ h in (0 : ℝ)..2, h * P.eval h) / 2 = η ∧
      0 ≤ η ∧ η ≤ 1152 / ((2 : ℝ) ^ m) ^ 2 := by
  let L := (2 : ℝ) ^ m
  have hL : 0 < L := by positivity
  have hpos : 0 < mass m := lt_of_lt_of_le (by positivity) (mass_lower m)
  let P := C (2 / mass m) * sineRatio m ^ 3
  refine ⟨P, first m / mass m, ?_, ?_, ?_, ?_, div_nonneg (first_bounds m).1 hpos.le, ?_⟩
  · have h := natDegree_mul_le (p := C (2 / mass m)) (q := sineRatio m ^ 3)
    have h' := natDegree_pow_le (p := sineRatio m) (n := 3)
    simp only [natDegree_C, zero_add] at h
    have hm := sineRatio_degree m
    exact h.trans (h'.trans (by omega))
  · intro h hh
    simp only [P, eval_mul, eval_C, eval_pow]
    exact mul_nonneg (by positivity) (pow_nonneg (sineRatio_bounds m hh).1 _)
  · simp only [P, eval_mul, eval_C, eval_pow, integral_const_mul]
    change (2 / mass m * mass m) / 2 = 1
    field_simp
  · simp only [P, eval_mul, eval_C, eval_pow, mul_left_comm _ (2 / mass m), integral_const_mul]
    change (2 / mass m * first m) / 2 = first m / mass m
    ring
  · apply (div_le_iff₀ hpos).mpr
    have hmul := mul_le_mul_of_nonneg_left (mass_lower m)
      (show 0 ≤ 1152 / L ^ 2 by positivity)
    have hscale : (1152 / L ^ 2) * (1 / (128 * L ^ 2)) = 9 / L ^ 4 := by ring
    rw [hscale] at hmul
    exact (first_bounds m).2.trans hmul

#print axioms concentratedPolynomial

end Release010.Approximate
