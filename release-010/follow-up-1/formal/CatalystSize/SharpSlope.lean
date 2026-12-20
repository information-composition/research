import CatalystSize.SharpFamily

/-! # Bounds from two real pairs of positive rows -/

noncomputable section
namespace Release010.Sharp

private theorem D_neg (z : ℝ) : D (-z) = D z := by simp [D]
private theorem u_neg (z : ℝ) : u (-z) = -u z := by simp [u, D_neg, neg_div]
private theorem v_neg (z : ℝ) : v (-z) = v z := by simp [v, D_neg]

private theorem input_neg (δ z : ℝ) :
    input δ (-z) 0 = input δ z 1 ∧ input δ (-z) 1 = input δ z 0 ∧
      input δ (-z) 2 = input δ z 2 := by
  simp [input, u_neg, v_neg, sub_eq_add_neg, neg_div]

private theorem far_bounds {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ d) :
    let z : ℝ := (M : ℝ)*δ
    0 < D z ∧ 0 < u z ∧ δ*u z ≤ 3/(M : ℝ) ∧
      1/(M : ℝ)^2 ≤ δ^2*v z ∧ δ^2*v z ≤ 3/(M : ℝ)^2 := by
  dsimp only
  let z : ℝ := (M : ℝ)*δ
  have hz : 0 < z := by dsimp [z, M]; positivity
  have hz' : z ≤ 1/10 := by dsimp [z, M]; norm_num [d] at hδ' ⊢; linarith
  have hz₂ : z^2 ≤ (1/10)^2 := pow_le_pow_left₀ hz.le hz' 2
  have hden : 0 < 1-2*z^2 := by linarith
  have hD : 0 < D z := by unfold D; positivity
  have he : δ*u z = (2*(1+z^2)/(1-2*z^2))/(M : ℝ) := by
    unfold u D
    have hM : (M : ℝ) ≠ 0 := by norm_num [M]
    field_simp [hden.ne', hz.ne', hM]
    dsimp only [z]
    ring
  have hv : δ^2*v z = ((2-z^2)/(1-2*z^2))/(M : ℝ)^2 := by
    unfold v D
    have hM : (M : ℝ) ≠ 0 := by norm_num [M]
    field_simp [hden.ne', hz.ne', hM]
    dsimp only [z]
    ring
  refine ⟨hD, div_pos (by positivity) hD, ?_, ?_, ?_⟩
  · rw [he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hden]
    linarith
  · rw [hv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hden]
    linarith [sq_nonneg z]
  · rw [hv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hden]
    linarith

private theorem far_positive {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ d) (j : Fin 3) :
    0 < input δ ((M : ℝ)*δ) j := by
  obtain ⟨_, hu, hu', hv, hv'⟩ := far_bounds hδ hδ'
  have hpos := mul_pos hδ hu
  fin_cases j <;> simp [input, μ] <;> norm_num [M] at hv hv' hu' hpos ⊢ <;> linarith

/-- Averaging the response at each pair removes the odd control. The difference
of the resulting two probabilities bounds the slope in the rare input. -/
theorem rare_slope_bound {δ a b c : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ d)
    (hprob : ∀ z : ℝ, D z ≠ 0 → (∀ j, 0 < input δ z j) →
      a+b*u z+c*v z ∈ Set.Icc (0 : ℝ) 1) :
    |c| ≤ 2*(M : ℝ)^2*δ^2 := by
  let zf : ℝ := (M : ℝ)*δ
  have hcenter : (1/4 : ℝ) ∈ J₀ := by constructor <;> norm_num
  obtain ⟨hf, _, _, hvf, _⟩ := far_bounds hδ hδ'
  have hpair (z : ℝ) (hz : 0 < D z) (hp : ∀ j, 0 < input δ z j) :
      a+c*v z ∈ Set.Icc (0 : ℝ) 1 := by
    have hp' (j : Fin 3) : 0 < input δ (-z) j := by
      obtain ⟨h₀,h₁,h₂⟩ := input_neg δ z
      fin_cases j
      · change 0 < input δ (-z) 0
        rw [h₀]
        exact hp 1
      · change 0 < input δ (-z) 1
        rw [h₁]
        exact hp 0
      · change 0 < input δ (-z) 2
        rw [h₂]
        exact hp 2
    have h₁ := hprob z hz.ne' hp
    have h₂ := hprob (-z) (D_neg z ▸ hz.ne') hp'
    rw [u_neg, v_neg] at h₂
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  have h₁ := hpair (1/4) (D_pos hcenter) (input_pos hδ hδ' hcenter)
  have h₂ := hpair zf hf (far_positive hδ hδ')
  have hv : v (1/4 : ℝ) ≤ 62 := (arc_bounds hcenter).2.2.2.1.le
  have hδ₂ : δ^2 ≤ (d : ℝ)^2 := pow_le_pow_left₀ hδ.le hδ' 2
  have hgap : 1/(2*(M : ℝ)^2) ≤ δ^2*(v zf-v (1/4)) := by
    have hh := mul_le_mul_of_nonneg_left hv (sq_nonneg δ)
    have hbound : 62*δ^2 ≤ 1/(2*(M : ℝ)^2) := by
      norm_num [M, d] at hδ₂ ⊢
      linarith
    dsimp only [zf]
    norm_num [M] at hvf hbound ⊢
    linarith
  have hgap' : 0 < v zf-v (1/4) := by
    by_contra! hh
    have hneg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hh
    have hpos : (0 : ℝ) < 1/(2*(M : ℝ)^2) := by norm_num [M]
    linarith
  have habs : |c| * (v zf-v (1/4)) ≤ 1 := by
    rw [← abs_of_pos hgap', ← abs_mul, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  apply le_of_mul_le_mul_right _ hgap'
  calc
    _ ≤ 1 := habs
    _ = (2*(M : ℝ)^2)*(1/(2*(M : ℝ)^2)) := by norm_num [M]
    _ ≤ (2*(M : ℝ)^2)*(δ^2*(v zf-v (1/4))) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = _ := by ring

#print axioms rare_slope_bound

end Release010.Sharp
