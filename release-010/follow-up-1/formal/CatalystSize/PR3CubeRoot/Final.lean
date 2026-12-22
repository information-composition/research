import CatalystSize.PR3CubeRoot.ArmCover

/-! # The three arms, the full interval, and the cube-root bound -/

noncomputable section
namespace Release010.Approximate.PR3H

/-- The root of `3t² - 22t + 3` in `(1/8, 1/7)`. -/
def r1 : ℝ := (11 - 4 * Real.sqrt 7) / 3

theorem r1_root : 3 * r1 ^ 2 - 22 * r1 + 3 = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  unfold r1; nlinarith

theorem r1_gt : 1 / 8 < r1 := by
  have : Real.sqrt 7 < 85 / 32 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold r1; linarith

theorem r1_lt : r1 < 1 / 7 := by
  have : 37 / 14 < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold r1; linarith

theorem armA : ArmHyp r1 (-1) r1 := by
  have h1 := r1_gt; have h2 := r1_lt; have h3 := r1_root
  refine ⟨by norm_num, h1.le, by linarith, fun x hx0 hx1 => ⟨by linarith, by linarith⟩, ?_⟩
  intro x hx0 hx1
  have e : L0 (r1 + -1 * x) = 3 * (1 - r1 + x) * (x * (22 - 6 * r1 + 3 * x)) / 80 := by
    unfold L0; linear_combination (3 * (1 - r1 + x) / 80) * h3
  rw [e]
  have ha : 6 / 7 ≤ 1 - r1 + x := by linarith
  have hb : 21 ≤ 22 - 6 * r1 + 3 * x := by linarith
  have hc := mul_le_mul ha hb (by norm_num) (by linarith)
  have : 0 ≤ 3 * (1 - r1 + x) * (x * (22 - 6 * r1 + 3 * x)) / 80 := by
    apply div_nonneg _ (by norm_num)
    have : 0 ≤ x * (22 - 6 * r1 + 3 * x) := mul_nonneg hx0 (by linarith)
    nlinarith
  rw [abs_of_nonneg this]
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hc)]

theorem armB : ArmHyp r1 1 (1 / 2 - r1) := by
  have h1 := r1_gt; have h2 := r1_lt; have h3 := r1_root
  refine ⟨by norm_num, by linarith, by linarith, fun x hx0 hx1 => ⟨by linarith, by linarith⟩, ?_⟩
  intro x hx0 hx1
  have e : L0 (r1 + 1 * x) = -(3 * (1 - r1 - x) * (x * (22 - 6 * r1 - 3 * x)) / 80) := by
    unfold L0; linear_combination (3 * (1 - r1 - x) / 80) * h3
  rw [e, abs_neg]
  have ha : 1 / 2 ≤ 1 - r1 - x := by linarith
  have hb : 19 ≤ 22 - 6 * r1 - 3 * x := by linarith
  have hc := mul_le_mul ha hb (by norm_num) (by linarith)
  have : 0 ≤ 3 * (1 - r1 - x) * (x * (22 - 6 * r1 - 3 * x)) / 80 := by
    apply div_nonneg _ (by norm_num)
    have : 0 ≤ x * (22 - 6 * r1 - 3 * x) := mul_nonneg hx0 (by linarith)
    nlinarith
  rw [abs_of_nonneg this]
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hc)]

theorem armC : ArmHyp 1 (-1) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x hx0 hx1 => ⟨by linarith, by linarith⟩, ?_⟩
  intro x hx0 hx1
  have e : L0 (1 + -1 * x) = -(3 * x * (16 - 16 * x - 3 * x ^ 2) / 80) := by
    unfold L0; ring
  rw [e, abs_neg]
  have hb : 7 ≤ 16 - 16 * x - 3 * x ^ 2 := by nlinarith
  have : 0 ≤ 3 * x * (16 - 16 * x - 3 * x ^ 2) / 80 := by
    apply div_nonneg _ (by norm_num); nlinarith
  rw [abs_of_nonneg this]
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hb)]

theorem good_all {M : ℕ} (hM : 1 ≤ M) :
    Good (1 / (M : ℝ) ^ 3) (Set.Icc 0 1) (2 ^ 49 * M + 2 ^ 49 * M + 2 ^ 49 * M) := by
  have hA := good_arm armA hM
  have hB := good_arm armB hM
  have hC := good_arm armC hM
  refine ((hA.union hB).union hC).mono_set ?_
  intro z hz
  have h1 := r1_gt; have h2 := r1_lt
  by_cases hz1 : z ≤ r1
  · left; left
    exact ⟨⟨r1 - z, ⟨by linarith, by linarith [hz.1]⟩, by ring⟩, hz⟩
  by_cases hz2 : z ≤ 1 / 2
  · left; right
    exact ⟨⟨z - r1, ⟨by linarith, by linarith⟩, by ring⟩, hz⟩
  · right
    exact ⟨⟨1 - z, ⟨by linarith [hz.2], by linarith⟩, by ring⟩, hz⟩

theorem cost_le_cube_root {k : ℕ} (z : Fin k → ℝ)
    (hz : ∀ i, 0 < z i ∧ z i < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Mε (fun i => row (z i)) (fun i => out (z i)) ε ≤
      ((⌈(2:ℝ)^(120:ℕ) * ε ^ (-(1/3 : ℝ))⌉₊ : ℕ) : ℕ∞) := by
  set X : ℝ := ε ^ (-(1/3 : ℝ)) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by norm_num)
  set M : ℕ := ⌈X⌉₊ with hMdef
  have hMX : X ≤ M := Nat.le_ceil X
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := hX1.trans hMX
    exact_mod_cast this
  have hMlt : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hX3 : X ^ 3 = 1 / ε := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
    exact Real.rpow_neg_one ε
  have heps : 1 / (M : ℝ) ^ 3 ≤ ε := by
    have hX0 : 0 < X := by linarith
    have : X ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ hX0.le hMX 3
    rw [div_le_iff₀ (by positivity)]
    rw [hX3] at this
    rw [div_le_iff₀ hε] at this
    nlinarith
  have hgood := (good_all hM1).mono_eps heps
  refine (cost_le_of_good z hz hgood).trans ?_
  have hcount : 2 ^ 49 * M + 2 ^ 49 * M + 2 ^ 49 * M ≤ ⌈(2:ℝ)^(120:ℕ) * X⌉₊ := by
    have hr : ((2 ^ 49 * M + 2 ^ 49 * M + 2 ^ 49 * M : ℕ) : ℝ) ≤ (2:ℝ)^(120:ℕ) * X := by
      push_cast
      nlinarith
    exact_mod_cast hr.trans (Nat.le_ceil _)
  exact_mod_cast hcount

end Release010.Approximate.PR3H
