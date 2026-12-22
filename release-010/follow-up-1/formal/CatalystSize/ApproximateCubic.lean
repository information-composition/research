import CatalystSize.ApproximateSeparation

/-! # The local cubic approximation on the conic arc -/

open Set
noncomputable section
namespace Release010.Approximate

def signal₃ (x : ℝ) : ℝ := 6 * x / height x ^ 5
def control₃ (x : ℝ) : ℝ :=
  8 * x / height x ^ 5 + 10 * x * (2 * x ^ 2 + 5) / height x ^ 7

theorem signal₂_deriv {x : ℝ} (hx : Bias x) : HasDerivAt signal₂ (signal₃ x) x := by
  have hn : height x ≠ 0 := by linarith [(height_bounds hx).1]
  convert (hasDerivAt_const x (2 : ℝ)).div ((height_deriv hx).pow 3) (pow_ne_zero _ hn) using 1
  simp only [signal₃, Pi.pow_apply]
  field_simp <;> ring

theorem control₂_deriv {x : ℝ} (hx : Bias x) : HasDerivAt control₂ (control₃ x) x := by
  have hn : height x ≠ 0 := by linarith [(height_bounds hx).1]
  have hc := ((((hasDerivAt_id x).pow 2).const_mul 2).add_const 5).const_mul 2
  convert hc.div ((height_deriv hx).pow 5) (pow_ne_zero _ hn) using 1
  simp only [control₃, Pi.pow_apply, id_eq]
  field_simp <;> ring

private theorem bounds {x : ℝ} (hx : Bias x) :
    |signal x| ≤ 3 / 2 ∧ |control x| ≤ 2 ∧ |signal₁ x| ≤ 1 ∧ |control₁ x| ≤ 3 ∧
      |signal₃ x| ≤ 4 ∧ |control₃ x| ≤ 50 ∧ 0 < ratio x ∧ ratio x ≤ 2 / 5 := by
  have hw := height_bounds hx
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have h₁ : |signal x| ≤ 3 / 2 := by
    rw [signal, abs_neg, abs_of_nonneg (hw.1.le.trans' zero_le_one)]
    exact hw.2
  have hd₀ : 0 < height x := by linarith
  have hp (n : ℕ) : 1 ≤ height x ^ n := one_le_pow₀ hw.1.le
  have hdiv (v : ℝ) (n : ℕ) (hv : 0 ≤ v) : v / height x ^ n ≤ v := by
    apply (div_le_iff₀ (pow_pos hd₀ _)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp n) hv
  have hctl : |control x| ≤ 2 := by
    have h := (le_div_iff₀ hd₀).mpr (show height x * height x ≤ 3 by
      rw [← pow_two, height_sq hx]
      nlinarith [sq_nonneg x])
    rw [control, abs_of_nonneg (sub_nonneg.mpr h)]
    have h' : 3 / height x ≤ 3 := by simpa only [pow_one] using hdiv 3 1 (by norm_num)
    linarith [hw.1]
  have hs₁ : |signal₁ x| ≤ 1 := by
    rw [signal₁, abs_of_nonneg (div_nonneg hx₀ hd₀.le)]
    simpa only [pow_one] using (hdiv x 1 hx₀).trans (by linarith [hx.2])
  have hc₁ : |control₁ x| ≤ 3 := by
    unfold control₁
    rw [abs_of_nonneg (by positivity)]
    have h := hdiv x 1 hx₀
    rw [pow_one] at h
    linarith [hdiv (3 * x) 3 (by positivity), hx.2]
  have hs₃ : |signal₃ x| ≤ 4 := by
    unfold signal₃
    rw [abs_of_nonneg (by positivity)]
    linarith [hdiv (6 * x) 5 (by positivity), hx.2]
  have hc₃ : |control₃ x| ≤ 50 := by
    unfold control₃
    rw [abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul (show 10 * x ≤ 6 by linarith [hx.2])
      (show 2 * x ^ 2 + 5 ≤ 6 by linarith [bias_sq hx]) (by positivity) (by norm_num)
    linarith [hdiv (8 * x) 5 (by positivity), hdiv (10 * x * (2 * x ^ 2 + 5)) 7 (by positivity), hx.2]
  have hd : 0 < 2 * x ^ 2 + 5 := by positivity
  refine ⟨h₁, hctl, hs₁, hc₁, hs₃, hc₃, div_pos (by linarith [bias_sq hx]) hd, ?_⟩
  apply (div_le_iff₀ hd).mpr
  nlinarith [sq_nonneg x]

/-- Taylor's third-order remainder for a function whose first three coefficients
vanish at the left endpoint. This form needs only the stated scalar derivatives. -/
private theorem cubic_remainder {f f₁ f₂ f₃ : ℝ → ℝ} {M : ℝ}
    (h₀ : f 0 = 0) (h₁ : f₁ 0 = 0) (h₂ : f₂ 0 = 0)
    (hd₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (hd₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (hd₃ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f₃ t| ≤ M) : |f 1| ≤ M / 6 := by
  let g (t : ℝ) := f t - f 1 * t ^ 3
  let g₁ (t : ℝ) := f₁ t - 3 * f 1 * t ^ 2
  let g₂ (t : ℝ) := f₂ t - 6 * f 1 * t
  have hg₁ (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g₁ t) t := by
    convert (hd₁ t ht).sub (((hasDerivAt_id t).pow 3).const_mul (f 1)) using 1
    simp [g₁]
    ring
  have hg₂ (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g₁ (g₂ t) t := by
    convert (hd₂ t ht).sub (((hasDerivAt_id t).pow 2).const_mul (3 * f 1)) using 1
    simp [g₂]
    ring
  have hg₃ (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g₂ (f₃ t - 6 * f 1) t := by
    simpa [g₂] using (hd₃ t ht).sub ((hasDerivAt_id t).const_mul (6 * f 1))
  have h'₀ : g 0 = 0 := by simp [g, h₀]
  have h'₁ : g 1 = 0 := by simp [g]
  have h₁₀ : g₁ 0 = 0 := by simp [g₁, h₁]
  have h₂₀ : g₂ 0 = 0 := by simp [g₂, h₂]
  have hc₁ : ContinuousOn g (Icc 0 1) := fun t ht => (hg₁ t ht).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn g₁ (Icc 0 1) := fun t ht => (hg₂ t ht).continuousAt.continuousWithinAt
  have hc₃ : ContinuousOn g₂ (Icc 0 1) := fun t ht => (hg₃ t ht).continuousAt.continuousWithinAt
  obtain ⟨a, ha, ha'⟩ := exists_hasDerivAt_eq_slope g g₁ (by norm_num : (0 : ℝ) < 1) hc₁
    (fun t ht => hg₁ t (Ioo_subset_Icc_self ht))
  simp only [h'₀, h'₁, sub_self, zero_div] at ha'
  obtain ⟨b, hb', hb''⟩ := exists_hasDerivAt_eq_slope g₁ g₂ ha.1
    (hc₂.mono (Icc_subset_Icc_right ha.2.le))
    (fun t ht => hg₂ t ⟨ht.1.le, ht.2.le.trans ha.2.le⟩)
  simp only [h₁₀, ha', sub_self, zero_div] at hb''
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g₂ (fun t => f₃ t - 6 * f 1) hb'.1
    (hc₃.mono (Icc_subset_Icc_right (hb'.2.trans ha.2).le))
    (fun t ht => hg₃ t ⟨ht.1.le, (ht.2.trans (hb'.2.trans ha.2)).le⟩)
  have h := hb c ⟨hc.1.le, (hc.2.trans (hb'.2.trans ha.2)).le⟩
  simp only [h₂₀, hb'', sub_self, zero_div, sub_eq_zero] at hc'
  rw [hc', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at h
  linarith

/-- The osculating affine function in the two controls has uniform cubic error. -/
theorem local_cubic_fit (x₀ : ℝ) (hx₀ : Bias x₀) :
    ∃ a b d : ℝ, |a| ≤ 6 ∧ |b| ≤ 3 ∧ |d| ≤ 2 / 5 ∧
      ∀ x, Bias x →
        |signal x - (a + b * x + d * control x)| ≤ 4 * |x - x₀| ^ 3 := by
  let d := ratio x₀
  let b := signal₁ x₀ - d * control₁ x₀
  let a := signal x₀ - b * x₀ - d * control x₀
  obtain ⟨hs, hc, hs₁, hc₁, _, _, hd₀, hd₁⟩ := bounds hx₀
  have hd : |d| ≤ 2 / 5 := by simpa only [d, abs_of_pos hd₀] using hd₁
  have hb : |b| ≤ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hd hc₁ (abs_nonneg _) (by norm_num)]
  have ha : |a| ≤ 6 := by
    refine (abs_sub _ _).trans ?_
    have h := abs_sub (signal x₀) (b * x₀)
    rw [abs_mul] at h ⊢
    have hx : |x₀| ≤ 3 / 5 := by rw [abs_of_nonneg (by linarith [hx₀.1])]; exact hx₀.2
    linarith [mul_le_mul hb hx (abs_nonneg _) (by norm_num),
      mul_le_mul hd hc (abs_nonneg _) (by norm_num)]
  refine ⟨a, b, d, ha, hb, hd, ?_⟩
  intro x hx
  let h := x - x₀
  let u (t : ℝ) := x₀ + t * h
  have hu (t) (ht : t ∈ Icc (0 : ℝ) 1) : Bias (u t) := by
    have he : u t = (1 - t) * x₀ + t * x := by dsimp [u, h]; ring
    rw [he]
    apply convex_Icc (2 / 5 : ℝ) (3 / 5) hx₀ hx (sub_nonneg.mpr ht.2) ht.1
    ring
  have u' (t : ℝ) : HasDerivAt u h t := by
    simpa [u] using (((hasDerivAt_id t).mul_const h).const_add x₀)
  let f (t : ℝ) := signal (u t) - (a + b * u t + d * control (u t))
  let f₁ (t : ℝ) := (signal₁ (u t) - b - d * control₁ (u t)) * h
  let f₂ (t : ℝ) := (signal₂ (u t) - d * control₂ (u t)) * h ^ 2
  let f₃ (t : ℝ) := (signal₃ (u t) - d * control₃ (u t)) * h ^ 3
  have hf₀ : f 0 = 0 := by simp [f, u, a]; ring
  have hf₁ : f₁ 0 = 0 := by simp [f₁, u, b]
  have hf₂ : f₂ 0 = 0 := by simp [f₂, u, d, ratio_identity hx₀]
  have hf₁' (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (f₁ t) t := by
    have hs := (signal_deriv (hu t ht)).comp t (u' t)
    have hc := (control_deriv (hu t ht)).comp t (u' t)
    convert hs.sub ((((u' t).const_mul b).const_add a).add (hc.const_mul d)) using 1
    dsimp [f₁]
    ring
  have hf₂' (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f₁ (f₂ t) t := by
    have hs := (signal₁_deriv (hu t ht)).comp t (u' t)
    have hc := (control₁_deriv (hu t ht)).comp t (u' t)
    convert (((hs.sub_const b).sub (hc.const_mul d)).mul_const h) using 1
    dsimp [f₂]
    ring
  have hf₃' (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f₂ (f₃ t) t := by
    have hs := (signal₂_deriv (hu t ht)).comp t (u' t)
    have hc := (control₂_deriv (hu t ht)).comp t (u' t)
    convert ((hs.sub (hc.const_mul d)).mul_const (h ^ 2)) using 1
    dsimp [f₃]
    ring
  have hf₃b (t) (ht : t ∈ Icc (0 : ℝ) 1) : |f₃ t| ≤ 24 * |h| ^ 3 := by
    obtain ⟨_, _, _, _, hs, hc, _, _⟩ := bounds (hu t ht)
    dsimp only [f₃]
    rw [abs_mul, abs_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh := abs_sub (signal₃ (u t)) (d * control₃ (u t))
    rw [abs_mul] at hh
    linarith [mul_le_mul hd hc (abs_nonneg _) (by norm_num)]
  have hf := cubic_remainder hf₀ hf₁ hf₂ hf₁' hf₂' hf₃' hf₃b
  have hu₁ : u 1 = x := by dsimp [u, h]; ring
  simp only [f, hu₁] at hf
  linarith

#print axioms local_cubic_fit

end Release010.Approximate
