import CatalystSize.ApproximateFamily
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Quantitative separation on the real conic arc -/

open Set
noncomputable section
namespace Release010.Approximate

abbrev Bias (x : ℝ) := x ∈ Icc (2 / 5 : ℝ) (3 / 5)
def height (x : ℝ) : ℝ := Real.sqrt (2 - x ^ 2)
def control (x : ℝ) : ℝ := 3 / height x - height x
def signal (x : ℝ) : ℝ := -height x

theorem bias_sq {x : ℝ} (hx : Bias x) : x ^ 2 ≤ 9 / 25 := by
  nlinarith [mul_nonneg (show 0 ≤ 3 / 5 - x by linarith [hx.2])
    (show 0 ≤ 3 / 5 + x by linarith [hx.1])]

theorem height_sq {x : ℝ} (hx : Bias x) : height x ^ 2 = 2 - x ^ 2 :=
  Real.sq_sqrt (by linarith [bias_sq hx])

theorem height_bounds {x : ℝ} (hx : Bias x) : 1 < height x ∧ height x ≤ 3 / 2 := by
  have hp : 0 ≤ height x := Real.sqrt_nonneg _
  constructor <;> nlinarith [height_sq hx, bias_sq hx, sq_nonneg x]

theorem t_mem_bias {u : ℝ} (hu : Arc u) : Bias (t u) := ⟨(arc_bounds hu).1, (arc_bounds hu).2.1⟩

theorem height_t {u : ℝ} (hu : Arc u) : height (t u) = w u := by
  have he : 2 - t u ^ 2 = w u ^ 2 := by linarith [conic u (by positivity)]
  unfold height
  rw [he, Real.sqrt_sq (by linarith [(arc_bounds hu).2.2.1])]

theorem control_t {u : ℝ} (hu : Arc u) : control (t u) = c u := by
  rw [control, height_t hu]
  have hw : 0 < w u := by linarith [(arc_bounds hu).2.2.1]
  rw [c, eq_div_iff hw.ne']
  field_simp
  linarith [conic u (by positivity)]

theorem signal_t {u : ℝ} (hu : Arc u) : signal (t u) = -w u := by
  rw [signal, height_t hu]

/-- Spacing is preserved by the real conic parameterization, with reversed order. -/
theorem t_gap {a b : ℝ} (ha : Arc a) (hb : Arc b) (hab : a ≤ b) :
    b - a ≤ t a - t b := by
  have hA : 0 < 1 + a ^ 2 := by positivity
  have hB : 0 < 1 + b ^ 2 := by positivity
  have ha₂ : a ^ 2 ≤ 4 / 9 := by
    nlinarith [mul_nonneg (show 0 ≤ a + 2 / 3 by linarith [ha.1])
      (show 0 ≤ 2 / 3 - a by linarith [ha.2])]
  have hb₂ : b ^ 2 ≤ 4 / 9 := by
    nlinarith [mul_nonneg (show 0 ≤ b + 2 / 3 by linarith [hb.1])
      (show 0 ≤ 2 / 3 - b by linarith [hb.2])]
  have hab' : a * b ≤ 4 / 9 := by nlinarith [sq_nonneg (a - b)]
  have h := mul_le_mul (show 1 + a ^ 2 ≤ 13 / 9 by linarith)
    (show 1 + b ^ 2 ≤ 13 / 9 by linarith) hB.le (by norm_num)
  have hbound : (1 + a ^ 2) * (1 + b ^ 2) ≤ 2 * (1 - a - b - a * b) := by
    linarith [ha.2, hb.2]
  rw [t, t, div_sub_div _ _ hA.ne' hB.ne', le_div_iff₀ (mul_pos hA hB)]
  convert mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hab) using 1 <;> ring

def signal₁ (x : ℝ) : ℝ := x / height x
def control₁ (x : ℝ) : ℝ := 3 * x / height x ^ 3 + x / height x
def signal₂ (x : ℝ) : ℝ := 2 / height x ^ 3
def control₂ (x : ℝ) : ℝ := 2 * (2 * x ^ 2 + 5) / height x ^ 5
def ratio (x : ℝ) : ℝ := (2 - x ^ 2) / (2 * x ^ 2 + 5)

theorem height_deriv {x : ℝ} (hx : Bias x) :
    HasDerivAt height (-x / height x) x := by
  have h : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_sub 2 using 1 <;> simp <;> ring
  convert h.sqrt (by linarith [bias_sq hx] : 2 - x ^ 2 ≠ 0) using 1
  simp only [height]
  ring

theorem signal_deriv {x : ℝ} (hx : Bias x) : HasDerivAt signal (signal₁ x) x := by
  convert (height_deriv hx).neg using 1 <;> simp [signal₁, neg_div]

theorem control_deriv {x : ℝ} (hx : Bias x) : HasDerivAt control (control₁ x) x := by
  have hn : height x ≠ 0 := by linarith [(height_bounds hx).1]
  convert (((hasDerivAt_const x (3 : ℝ)).div (height_deriv hx) hn).sub (height_deriv hx)) using 1
  unfold control₁
  field_simp
  ring

theorem signal₁_deriv {x : ℝ} (hx : Bias x) : HasDerivAt signal₁ (signal₂ x) x := by
  have hn : height x ≠ 0 := by linarith [(height_bounds hx).1]
  convert (hasDerivAt_id x).div (height_deriv hx) hn using 1
  simp only [signal₂, id_eq]
  field_simp
  linear_combination -(height_sq hx)

theorem control₁_deriv {x : ℝ} (hx : Bias x) : HasDerivAt control₁ (control₂ x) x := by
  have hn : height x ≠ 0 := by linarith [(height_bounds hx).1]
  have h := (((hasDerivAt_id x).const_mul 3).div ((height_deriv hx).pow 3) (pow_ne_zero _ hn)).add
    (signal₁_deriv hx)
  convert h using 1
  simp only [control₂, signal₂, id_eq, Pi.pow_apply]
  field_simp
  linear_combination -5 * height x ^ 2 * height_sq hx

theorem ratio_identity {x : ℝ} (hx : Bias x) :
    signal₂ x = ratio x * control₂ x := by
  have hn : height x ≠ 0 := by linarith [(height_bounds hx).1]
  have hd : 2 * x ^ 2 + 5 ≠ 0 := by positivity
  unfold signal₂ ratio control₂
  field_simp
  linear_combination height_sq hx

theorem control₂_one_le {x : ℝ} (hx : Bias x) : 1 ≤ control₂ x := by
  have hw : 0 < height x := by linarith [(height_bounds hx).1]
  have hw4 : height x ^ 4 ≤ 4 := by
    rw [show height x ^ 4 = (height x ^ 2) ^ 2 by ring]
    rw [height_sq hx]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 4 - x ^ 2 by linarith [bias_sq hx])]
  apply (le_div_iff₀ (pow_pos hw _)).mpr
  have hw5 : height x ^ 5 ≤ 6 := by
    rw [show height x ^ 5 = height x ^ 4 * height x by ring]
    exact (mul_le_mul hw4 (height_bounds hx).2 hw.le (by norm_num)).trans (by norm_num)
  nlinarith [sq_nonneg x]

theorem ratio_gap {x y : ℝ} (hx : Bias x) (hy : Bias y) (hxy : x ≤ y) :
    (y - x) / 5 ≤ ratio x - ratio y := by
  have hdx : 0 < 2 * x ^ 2 + 5 := by positivity
  have hdy : 0 < 2 * y ^ 2 + 5 := by positivity
  have hprod : (2 * x ^ 2 + 5) * (2 * y ^ 2 + 5) ≤ 36 :=
    (mul_le_mul (show 2 * x ^ 2 + 5 ≤ 6 by linarith [bias_sq hx])
      (show 2 * y ^ 2 + 5 ≤ 6 by linarith [bias_sq hy]) hdy.le (by norm_num)).trans (by norm_num)
  have hspan : (2 * x ^ 2 + 5) * (2 * y ^ 2 + 5) ≤ 45 * (x + y) := by
    linarith [hx.1, hy.1]
  unfold ratio
  rw [div_sub_div _ _ hdx.ne' hdy.ne', le_div_iff₀ (mul_pos hdx hdy)]
  convert mul_le_mul_of_nonneg_left hspan (div_nonneg (sub_nonneg.mpr hxy) (by norm_num : (0 : ℝ) ≤ 5)) using 1 <;> ring

def divided (f : ℝ → ℝ) (a b d : ℝ) : ℝ :=
  ((f d - f b) / (d - b) - (f b - f a) / (b - a)) / (d - a)

private theorem divided_lagrange (f : ℝ → ℝ) {a b d : ℝ} (hab : a < b) (hbd : b < d) :
    divided f a b d =
      f a / ((b - a) * (d - a)) - f b / ((b - a) * (d - b)) + f d / ((d - b) * (d - a)) := by
  have hda := sub_pos.mpr (hab.trans hbd)
  have hab' := sub_pos.mpr hab
  have hbd' := sub_pos.mpr hbd
  unfold divided
  field_simp
  ring

private theorem divided_error (f : ℝ → ℝ) {a b d Δ η : ℝ} (hΔ : 0 < Δ)
    (hab : Δ ≤ b - a) (hbd : Δ ≤ d - b) (ha : |f a| ≤ η) (hb : |f b| ≤ η) (hd : |f d| ≤ η) :
    |divided f a b d| ≤ 3 * η / Δ ^ 2 := by
  have hab' : 0 < b - a := hΔ.trans_le hab
  have hbd' : 0 < d - b := hΔ.trans_le hbd
  have had : Δ ≤ d - a := by linarith
  have hd₀ : 0 ≤ d - a := hΔ.le.trans had
  have harr (x y z : ℝ) (hy : Δ ≤ y) (hz : Δ ≤ z) (hx : |x| ≤ η) :
      |x / (y * z)| ≤ η / Δ ^ 2 := by
    have hyz : 0 < y * z := mul_pos (hΔ.trans_le hy) (hΔ.trans_le hz)
    rw [abs_div, abs_of_pos hyz]
    exact div_le_div₀ ((abs_nonneg _).trans hx) hx (sq_pos_of_pos hΔ)
      (by simpa [pow_two] using mul_le_mul hy hz hΔ.le (hΔ.le.trans hy))
  rw [divided_lagrange f (sub_pos.mp hab') (sub_pos.mp hbd')]
  refine (abs_add_le _ _).trans ?_
  have hs := (abs_add_le (f a / ((b - a) * (d - a))) (-(f b / ((b - a) * (d - b)))))
  rw [← sub_eq_add_neg, abs_neg] at hs
  rw [mul_div_assoc]
  linarith [harr _ _ _ hab had ha, harr _ _ _ hab hbd hb, harr _ _ _ hbd had hd]

/-- Applying the mean value theorem twice to the residual after quadratic
interpolation realizes twice the divided difference as a second derivative. -/
private theorem divided_second {f f₁ f₂ : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hbd : b < d)
    (h₁ : ∀ x ∈ Icc a d, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Icc a d, HasDerivAt f₁ (f₂ x) x) :
    ∃ x ∈ Ioo a d, f₂ x = 2 * divided f a b d := by
  let L := (f b - f a) / (b - a)
  let D := divided f a b d
  let g (x : ℝ) := f x - (f a + L * (x - a) + D * (x - a) * (x - b))
  let g₁ (x : ℝ) := f₁ x - (L + D * (2 * x - a - b))
  have hg₁ (x) (hx : x ∈ Icc a d) : HasDerivAt g (g₁ x) x := by
    have h := (((hasDerivAt_id x).sub_const a).const_mul D).mul ((hasDerivAt_id x).sub_const b)
    convert (h₁ x hx).sub (((((hasDerivAt_id x).sub_const a).const_mul L).const_add (f a)).add h) using 1
    simp [g₁]
    ring
  have hg₂ (x) (hx : x ∈ Icc a d) : HasDerivAt g₁ (f₂ x - 2 * D) x := by
    convert (h₂ x hx).sub ((((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b |>.const_mul D |>.const_add L) using 1
    ring
  have hcont : ContinuousOn g (Icc a d) := fun x hx => (hg₁ x hx).continuousAt.continuousWithinAt
  have hcont₁ : ContinuousOn g₁ (Icc a d) := fun x hx => (hg₂ x hx).continuousAt.continuousWithinAt
  have hba := sub_pos.mpr hab
  have hdb := sub_pos.mpr hbd
  have hda := sub_pos.mpr (hab.trans hbd)
  have ha : g a = 0 := by simp [g]
  have hb : g b = 0 := by
    simp [g, L]
    field_simp
    ring
  have hd : g d = 0 := by
    dsimp [g, L, D, divided]
    field_simp
    ring
  obtain ⟨x, hx, hx₁⟩ := exists_hasDerivAt_eq_slope g g₁ hab
    (hcont.mono (Icc_subset_Icc_right hbd.le))
    (fun z hz => hg₁ z ⟨hz.1.le, hz.2.le.trans hbd.le⟩)
  obtain ⟨y, hy, hy₁⟩ := exists_hasDerivAt_eq_slope g g₁ hbd
    (hcont.mono (Icc_subset_Icc_left hab.le))
    (fun z hz => hg₁ z ⟨hab.le.trans hz.1.le, hz.2.le⟩)
  have hxy := hx.2.trans hy.1
  obtain ⟨z, hz, hz₂⟩ := exists_hasDerivAt_eq_slope g₁ (fun z => f₂ z - 2 * D) hxy
    (hcont₁.mono (Icc_subset_Icc hx.1.le hy.2.le))
    (fun z hz => hg₂ z ⟨hx.1.le.trans hz.1.le, hz.2.le.trans hy.2.le⟩)
  refine ⟨z, ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, ?_⟩
  simp [ha, hb] at hx₁
  simp [hb, hd] at hy₁
  simpa [hx₁, hy₁, sub_eq_zero] using hz₂

#print axioms t_gap
#print axioms divided_second

private theorem divided_affine_sub (f g : ℝ → ℝ) (A B C : ℝ) {a b d : ℝ}
    (hab : a < b) (hbd : b < d) :
    divided (fun x => f x - (A + B * x + C * g x)) a b d =
      divided f a b d - C * divided g a b d := by
  have hba := sub_pos.mpr hab
  have hdb := sub_pos.mpr hbd
  have hda := sub_pos.mpr (hab.trans hbd)
  unfold divided
  dsimp
  field_simp
  ring

private theorem triple_ratio {a b d Δ η A B C : ℝ} (ha : Bias a) (hd : Bias d)
    (hΔ : 0 < Δ) (hab : Δ ≤ b - a) (hbd : Δ ≤ d - b)
    (h₁ : |signal a - (A + B * a + C * control a)| ≤ η)
    (h₂ : |signal b - (A + B * b + C * control b)| ≤ η)
    (h₃ : |signal d - (A + B * d + C * control d)| ≤ η) :
    ∃ x ∈ Ioo a d, |ratio x - C| ≤ 6 * η / Δ ^ 2 := by
  have hab' := sub_pos.mp (hΔ.trans_le hab)
  have hbd' := sub_pos.mp (hΔ.trans_le hbd)
  have hmem : Icc a d ⊆ Icc (2 / 5 : ℝ) (3 / 5) := Icc_subset_Icc ha.1 hd.2
  obtain ⟨z, hz, hzc⟩ := divided_second hab' hbd'
    (fun x hx => control_deriv (hmem hx)) (fun x hx => control₁_deriv (hmem hx))
  let E := divided control a b d
  have hE : 1 / 2 ≤ E := by
    have h := control₂_one_le (hmem (Ioo_subset_Icc_self hz))
    change control₂ z = 2 * E at hzc
    linarith
  have hEpos : 0 < E := by linarith
  let R := divided signal a b d / E
  have hR : divided signal a b d = R * E := (div_mul_cancel₀ _ hEpos.ne').symm
  have hzero : divided (fun x => signal x - (0 + 0 * x + R * control x)) a b d = 0 := by
    rw [divided_affine_sub signal control 0 0 R hab' hbd', hR]
    exact sub_self _
  obtain ⟨x, hx, hx₂⟩ := divided_second (f := fun x => signal x - R * control x)
    (f₁ := fun x => signal₁ x - R * control₁ x) (f₂ := fun x => signal₂ x - R * control₂ x) hab' hbd'
    (fun x hx => by
      simpa using (signal_deriv (hmem hx)).sub ((control_deriv (hmem hx)).const_mul R))
    (fun x hx => (signal₁_deriv (hmem hx)).sub ((control₁_deriv (hmem hx)).const_mul R))
  have hx' : Bias x := hmem (Ioo_subset_Icc_self hx)
  have hratio : ratio x = R := by
    have hxD : signal₂ x - R * control₂ x = 0 := by
      have he : divided (fun x => signal x - R * control x) a b d = 0 := by simpa using hzero
      simpa only [he, mul_zero] using hx₂
    rw [ratio_identity hx', ← sub_mul, mul_eq_zero] at hxD
    exact sub_eq_zero.mp (hxD.resolve_right (by linarith [control₂_one_le hx']))
  refine ⟨x, hx, ?_⟩
  have herror := divided_error (fun x => signal x - (A + B * x + C * control x))
    hΔ hab hbd h₁ h₂ h₃
  rw [divided_affine_sub signal control A B C hab' hbd', hR, ← sub_mul, abs_mul,
    abs_of_pos hEpos] at herror
  rw [hratio]
  have hb := mul_le_mul_of_nonneg_left hE (abs_nonneg (R - C))
  rw [mul_div_assoc] at herror ⊢
  linarith

/-- Two separated triples force a cubic error for every affine combination. -/
theorem six_bias_error (x : Fin 6 → ℝ) (hx : ∀ i, Bias (x i))
    {Δ η A B C : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ i j, i < j → Δ ≤ x j - x i)
    (herr : ∀ i, |signal (x i) - (A + B * x i + C * control (x i))| ≤ η) :
    Δ ^ 3 / 60 ≤ η := by
  obtain ⟨z, hz, hzE⟩ := triple_ratio (hx 0) (hx 2) hΔ (hgap 0 1 (by decide))
    (hgap 1 2 (by decide)) (herr 0) (herr 1) (herr 2)
  obtain ⟨v, hv, hvE⟩ := triple_ratio (hx 3) (hx 5) hΔ (hgap 3 4 (by decide))
    (hgap 4 5 (by decide)) (herr 3) (herr 4) (herr 5)
  have hgap' : Δ ≤ v - z := by linarith [hgap 2 3 (by decide), hz.2, hv.1]
  have horder : z ≤ v := by linarith
  have hz' : Bias z := Icc_subset_Icc (hx 0).1 (hx 2).2 (Ioo_subset_Icc_self hz)
  have hv' : Bias v := Icc_subset_Icc (hx 3).1 (hx 5).2 (Ioo_subset_Icc_self hv)
  have hr := ratio_gap hz' hv' horder
  have herr' : Δ / 5 ≤ 12 * η / Δ ^ 2 := by
    rw [mul_div_assoc] at hzE hvE ⊢
    linarith [(abs_le.mp hzE).2, (abs_le.mp hvE).1]
  have h := (le_div_iff₀ (sq_pos_of_pos hΔ)).mp herr'
  nlinarith

#print axioms six_bias_error

end Release010.Approximate
