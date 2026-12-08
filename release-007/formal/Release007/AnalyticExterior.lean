import Release007.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Basic
/-! # Uniform exterior domination in the two cutoffs of Release 007, §4.3 -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace BigOperators
namespace Release007.Analytic

/-- A single cutoff controls all smaller exponential perturbations and arbitrary common base
scores.  No dependence of that cutoff on the common base, the perturbation, or a Bernstein
degree is permitted. -/
theorem poly_exp_uniform (D : ℕ) {C c g : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t ≥ T, ∀ H q : ℝ, q ≤ g / 2 →
      C * (1 + t)^D * Real.exp (t * (H + q)) < c * Real.exp (t * (H + g)) := by
  have h : Tendsto (fun t : ℝ => (C * (2:ℝ)^D) * (t^D * Real.exp (-(g/2)*t)))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D:ℝ) (g/2) (by linarith)).const_mul
       (C*(2:ℝ)^D)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually_lt_const hc)
  refine ⟨max T 1, le_max_right _ _, ?_⟩
  intro t ht H q hq
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  have hsmall := hT t ((le_max_left _ _).trans ht)
  have hpoly : (1+t)^D ≤ (2*t)^D := by gcongr; linarith
  have hdiff : t*(q-g) ≤ -(g/2)*t := by nlinarith [mul_nonneg ht0 (sub_nonneg.2 hq)]
  have hred : C*(1+t)^D*Real.exp (t*(q-g)) < c := calc
    _ ≤ C*(2*t)^D*Real.exp (-(g/2)*t) := by
      gcongr
    _ = C*2^D*(t^D*Real.exp (-(g/2)*t)) := by rw [mul_pow]; ring
    _ < c := hsmall
  calc
    _ = (C*(1+t)^D*Real.exp (t*(q-g)))*Real.exp (t*(H+g)) := by
      rw [show t*(H+q)=t*(q-g)+t*(H+g) by ring, Real.exp_add]; ring
    _ < _ := mul_lt_mul_of_pos_right hred (Real.exp_pos _)

/-- The rare weight cancels on BOTH sides before the first cutoff is chosen, uniformly
over arbitrarily tiny positive rare weights. -/
theorem rare_weight_cutoff (D : ℕ) {C c g c' ε₀ : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g) (hc' : 0 ≤ c') (hs : c'*ε₀ ≤ g/2) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t ≥ T, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ H : ℝ,
      ε * (C*(1+t)^D * Real.exp (t*(H+c'*ε))) <
      ε * (c * Real.exp (t*(H+g))) := by
  obtain ⟨T,hT,h⟩ := poly_exp_uniform D hC hc hg
  exact ⟨T,hT,fun t ht ε hε hs' H => mul_lt_mul_of_pos_left
    (h t ht H (c'*ε) ((mul_le_mul_of_nonneg_left hs' hc').trans hs)) hε⟩

/-- Choose the outer cutoff only AFTER the rare weight. The bound has no dependence on the
degree or approximation accuracy. δB also stays uniform over all cutoffs beyond the threshold. -/
theorem realized_cutoff (D : ℕ) {C c g ε δ q : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hgap : q+δ ≤ g/2) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ t ≥ B, ∀ H : ℝ,
      C*(1+B)^D * Real.exp (δ*B) * Real.exp (t*(H+q)) <
      ε*c * Real.exp (t*(H+g)) := by
  obtain ⟨b,hb,h⟩ := poly_exp_uniform D hC (mul_pos hε hc) hg
  refine ⟨b,hb,?_⟩
  intro B hB t ht H
  have hB0 : 0 ≤ B := by linarith
  calc
    _ = C*(1+B)^D * Real.exp (δ*B+t*(H+q)) := by rw [mul_assoc,← Real.exp_add]
    _ ≤ C*(1+t)^D * Real.exp (t*(H+(q+δ))) := by
      have ht0 : 0 ≤ t := hB0.trans ht
      have hd : δ*B+t*(H+q) ≤ t*(H+(q+δ)) := by nlinarith [mul_nonneg hδ (sub_nonneg.2 ht)]
      gcongr
    _ < _ := h t (hB.trans ht) H _ hgap

/-- Good centers leave a uniform margin on the enlarged-radius construction. -/
theorem covering_center_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) {r : ℝ} (hr : 0 < r) (hr' : r < 1/4)
    (hd : dist u v ≤ r) :
    1+r^2/4 < ⟪u,(1+r^2) • v⟫_ℝ := by
  have id := norm_sub_sq_real u v
  rw [hu,hv] at id
  have hdist : ‖u-v‖ ≤ r := by simpa [dist_eq_norm] using hd
  have hsq := pow_le_pow_left₀ (norm_nonneg (u-v)) hdist 2
  have dot : 1-r^2/2 ≤ ⟪u,v⟫_ℝ := by nlinarith
  rw [real_inner_smul_right]
  have rr : r^2 < 1/2 := by nlinarith [sq_nonneg (r-1/4), mul_nonneg hr.le (by linarith : 0≤1/4-r)]
  have ha := mul_le_mul_of_nonneg_left dot (by positivity : 0 ≤ 1+r^2)
  nlinarith [mul_pos (sq_pos_of_pos hr) (sub_pos.2 rr)]

/-- Bad centers cannot approach the covering center's score, even at the boundary. -/
theorem outside_center_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) {r : ℝ} (hr : 0 < r)
    (hd : 2*r ≤ dist u v) :
    ⟪u,(1+r^2) • v⟫_ℝ < 1-r^2 := by
  have id := norm_sub_sq_real u v
  rw [hu,hv] at id
  have hdist : 2*r ≤ ‖u-v‖ := by simpa [dist_eq_norm] using hd
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 2*r) hdist 2
  have dot : ⟪u,v⟫_ℝ ≤ 1-2*r^2 := by nlinarith
  rw [real_inner_smul_right]
  have ha := mul_le_mul_of_nonneg_left dot (by positivity : 0 ≤ 1+r^2)
  nlinarith [sq_pos_of_pos (sq_pos_of_pos hr)]

#print axioms rare_weight_cutoff
#print axioms realized_cutoff
#print axioms covering_center_margin
#print axioms outside_center_margin
end Release007.Analytic
