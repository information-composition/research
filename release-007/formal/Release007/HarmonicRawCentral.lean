import Release007.HarmonicRawSignal
/-! # Explicit linear loss from the nearest simplex vertex, including arbitrarily close approaches -/
noncomputable section
open scoped Pointwise BigOperators
namespace Release007.StrictRaw
open Harmonic
variable {I:Type} [Fintype I] [DecidableEq I]

theorem exp_signal_chord (x:ℝ) (hx:0≤x) (hx':x≤1) : Real.exp (x*tiltLen) ≤ 1+2*x+x^2:=by
  have h:=convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hx') hx (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have l:tiltLen=Real.log 2+Real.log 2:=by
    rw [←Real.log_mul (by norm_num:(2:ℝ)≠0) (by norm_num:(2:ℝ)≠0)]
    norm_num [tiltLen]
  rw [l,mul_add,Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (x*Real.log 2)),Real.exp_pos (x*Real.log 2),
    mul_nonneg (sub_nonneg.mpr h) (by linarith [Real.exp_pos (x*Real.log 2)] : 0≤1-x+x*2+Real.exp (x*Real.log 2))]

lemma simplex_complement (α:I→ℝ) (h:α∈stdSimplex ℝ I) (a i:I) (hi:i≠a):α i≤1-α a:=by
  have hb:=Finset.add_sum_erase Finset.univ α (Finset.mem_univ a)
  have hc:=Finset.single_le_sum (s:=(Finset.univ.erase a)) (f:=α) (fun x _=>h.1 x)
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
  rw [h.2] at hb;linarith

lemma simplex_dist_vertex (α:I→ℝ) (h:α∈stdSimplex ℝ I) (a:I):dist α (Analytic.vertex a)≤1-α a:=by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (mem_Icc_of_mem_stdSimplex h a).2)]
  intro i
  by_cases e:i=a
  · subst i
    simp [Analytic.vertex,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (mem_Icc_of_mem_stdSimplex h a).2)]
  · simp [Analytic.vertex,e,Real.norm_eq_abs,abs_of_nonneg (h.1 i),simplex_complement α h a i e]

theorem simplex_gap_pos (α:I→ℝ) (h:Central α) (a:I):0<1-α a:=by
  have ha:α a≤1:=(mem_Icc_of_mem_stdSimplex h.1 a).2
  by_contra! e
  have ea:α a=1:=by linarith
  apply h.2 a
  funext i;by_cases ei:i=a
  · simp [Analytic.vertex,ei,ea]
  · have hi:=simplex_complement α h.1 a i ei
    have z:α i=0:=by linarith [h.1.1 i]
    simp [Analytic.vertex,ei,z]

theorem signal_central (α:I→ℝ) (h:α∈stdSimplex ℝ I) (a:I) (hm:∀i,α i≤α a):
    Analytic.moment signal α≤Real.exp (-(1-α a)/cost I):=by
  rw [signal_moment α h.2]
  have cap:∑i,(α i)^2≤α a:=by
    calc
      _ ≤ ∑i,α a*α i:=Finset.sum_le_sum (fun i _=>by nlinarith [mul_nonneg (sub_nonneg.mpr (hm i)) (h.1 i)])
      _ = _:=by rw [←Finset.mul_sum,h.2,mul_one]
  have bound:(∑i,Real.exp (α i*tiltLen))≤(Fintype.card I:ℝ)+2+α a:=by
    calc
      _ ≤ ∑i,(1+2*(α i)+(α i)^2):=Finset.sum_le_sum (fun i _=>exp_signal_chord _ (h.1 i) (mem_Icc_of_mem_stdSimplex h i).2)
      _ ≤ _:=by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
                  ←Finset.mul_sum,h.2];linarith
  calc
    _ ≤ 1+(-(1-α a)/cost I):=by
      rw [neg_div,←sub_eq_add_neg]
      apply (div_le_iff₀ cost_pos).mpr
      rw [sub_mul,div_mul_cancel₀ _ cost_pos.ne',one_mul]
      unfold cost;linarith
    _ ≤ _:=by linarith [Real.add_one_le_exp (-(1-α a)/cost I)]

end Release007.StrictRaw

