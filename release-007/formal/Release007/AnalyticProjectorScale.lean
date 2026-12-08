import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Release 007 §3.1: scale identification of nonconstant projector families
Instead of choosing the first nonzero Taylor coefficient, iterate a contracting
positive dilation towards 0. Continuity at 0 and unitary isometry suffice once the
intertwining relation holds along the line. No differentiability at 0 is needed.
-/
noncomputable section
open Filter Set Matrix Unitary
open scoped Topology Matrix.Norms.L2Operator
namespace Release007.Analytic.ProjectorScale

theorem analytic_interval_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ→E) (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    {a b : ℝ} (hab : a<b) (he : EqOn f g (Ioo a b)) : f=g := by
  let z := (a+b)/2
  have hz : z∈Ioo a b := ⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩
  exact hf.eq_of_eventuallyEq hg (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo a b,isOpen_Ioo.mem_nhds hz,he⟩)

/-- A continuous scalar invariant under one nontrivial positive dilation is constant. -/
theorem dilation_constant (h : ℝ→ℝ) (hc : ContinuousAt h 0) {γ : ℝ}
    (hγ : 0<γ) (hn : γ≠1) (hs : ∀t, h t=h (γ*t)) : ∀t,h t=h 0 := by
  have core (β : ℝ) (hb : 0≤β) (hb' : β<1) (hstep : ∀t,h t=h (β*t)) (t : ℝ) :
      h t=h 0 := by
    have hit (n : ℕ) : h (β^n*t)=h t := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',mul_assoc,←hstep,ih]
    have hlim : Tendsto (fun n : ℕ => β^n*t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const t
    have hv : Tendsto (fun _ : ℕ => h t) atTop (𝓝 (h 0)) := by
      exact (hc.tendsto.comp hlim).congr (fun n => hit n)
    exact tendsto_nhds_unique tendsto_const_nhds hv
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact core γ hγ.le hlt hs
  · apply core γ⁻¹ (inv_pos.2 hγ).le ((inv_lt_one₀ hγ).2 hgt)
    intro t
    simpa [←mul_assoc,hγ.ne'] using (hs (γ⁻¹*t)).symm

/-- If two rescalings match a common isometry orbit, their positive scales
coincide unless the second family is constant. -/
theorem unique_scale {E F : Type*} [MetricSpace E] [MetricSpace F]
    (P : ℝ→E) (Q : ℝ→F) (hQ : ContinuousAt Q 0) (hnc : ∃t,Q t≠Q 0)
    (u v : F→E) (hu : Isometry u) (hv : Isometry v) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (he₁ : ∀t,P t=u (Q (t/r))) (he₂ : ∀t,P t=v (Q (t/s))) : r=s := by
  by_contra hne
  let h (t:ℝ) := dist (Q t) (Q 0)
  have heq (t : ℝ) : h t=h ((r/s)*t) := by
    have h₁ (z : ℝ) : dist (P z) (P 0) = h (z/r) := by rw [he₁ z,he₁ 0,zero_div,hu.dist_eq]
    have h₂ (z : ℝ) : dist (P z) (P 0) = h (z/s) := by rw [he₂ z,he₂ 0,zero_div,hv.dist_eq]
    have e := (h₁ (r*t)).symm.trans (h₂ (r*t))
    rwa [mul_div_cancel_left₀ _ hr.ne',show r*t/s=(r/s)*t by ring] at e
  obtain ⟨t,ht⟩ := hnc
  have e := dilation_constant h (hQ.dist continuousAt_const) (div_pos hr hs)
    (fun h => hne ((div_eq_one_iff_eq hs.ne').mp h)) heq t
  have : dist (Q t) (Q 0)=0 := by simpa [h] using e
  exact ht (dist_eq_zero.1 this)

theorem unitary_isometry {I : Type*} [Fintype I] [DecidableEq I] (U : unitary (Matrix I I ℂ)) :
    Isometry (conjStarAlgAut ℂ _ U) := by
  apply Isometry.of_dist_eq
  intro X Y
  rw [dist_eq_norm,dist_eq_norm,←map_sub,conjStarAlgAut_apply]
  change ‖(U : Matrix I I ℂ)*(X-Y)*((star U : unitary (Matrix I I ℂ)) : Matrix I I ℂ)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

/-- The exact uniqueness of scale asserted in §3.1 for unitary-conjugate complex
matrix families. Applied to projector families via their global analytic continuations. -/
theorem unique_unitary_scale {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : ℝ→Matrix I I ℂ) (hQ : ContinuousAt Q 0) (hnc : ∃t,Q t≠Q 0)
    (U V : unitary (Matrix I I ℂ)) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (h₁ : ∀t,P t=conjStarAlgAut ℂ _ U (Q (t/r)))
    (h₂ : ∀t,P t=conjStarAlgAut ℂ _ V (Q (t/s))) : r=s :=
  unique_scale P Q hQ hnc _ _ (unitary_isometry U) (unitary_isometry V) hr hs h₁ h₂

#print axioms analytic_interval_id
#print axioms unique_unitary_scale
end Release007.Analytic.ProjectorScale
