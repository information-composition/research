import Release007.AnalyticConvergence
import Release007.AnalyticBudget
/-! # Exact vertex normalization survives uniform positive-table approximation (§4.3)
The independently constructed numerator rows are tilted by their ACTUAL trace correction,
not by a formal proxy. On bounded exponent sets the corrected raw moment ratios converge
uniformly; on the entire exponent plane they obey the logarithmic tail estimate.
-/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace Release007.Analytic
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev sampledProfile (n : ℕ) (F : C(Cube D,ℝ)) :=
  sampledTable n (fun m => F (nodes n m))

abbrev rowTilt (n : ℕ) (F : C(Cube D,ℝ)) :=
  shift (denominatorTable n) (sampledProfile n F)

theorem vertex_sum {I : Type*} [Fintype I] [DecidableEq I] (i : I) : ∑ j, vertex i j = 1 := by
  classical
  simp [vertex]

theorem tilt_tendsto_zero (F : C(Cube D,ℝ)) (hF : ∀x,0<F x)
    (hvertex : ∀i : Option D, F (fun j => logisticUnit (vertex i (some j))) = 1)
    (i : Option D) : Tendsto (fun n => rowTilt n F i) atTop (𝓝 0) := by
  have h : Tendsto (fun n => mass (sampledProfile n F) i / mass (denominatorTable n) i)
      atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [common_positive_uniform (fun _ : Unit => F) (fun _ => hF) ε hε] with n hn
    have he := hn () (vertex i) (vertex_sum i)
    rw [hvertex i,moment_vertex _ (positive_sampledTable _ _ fun m => hF (nodes _ m)),
      moment_vertex _ (positive_denominatorTable _)] at he
    exact he
  have hl := ((Real.continuousAt_log one_ne_zero).tendsto.comp h).neg
  convert hl using 1
  · funext n
    unfold rowTilt shift
    simp only [Function.comp_apply]
    rw [←Real.log_inv, inv_div]
  · simp

theorem tilt_total_tendsto (F : C(Cube D,ℝ)) (hF : ∀x,0<F x)
    (hv : ∀i : Option D, F (fun j => logisticUnit (vertex i (some j))) = 1) :
    Tendsto (fun n => ∑i, |rowTilt n F i|) atTop (𝓝 0) := by
  have hi (i : Option D) := (tilt_tendsto_zero F hF hv i).abs
  simpa only [abs_zero, Finset.sum_const_zero] using tendsto_finset_sum
    (Finset.univ : Finset (Option D)) (fun i _ => hi i)

theorem ratio_sample_norm (F : C(Cube D,ℝ)) (hF : ∀x,0<F x) (n : ℕ)
    (α : Option D→ℝ) (hα : ∑i,α i=1) :
    |moment (sampledProfile n F) α / moment (denominatorTable n) α| ≤ ‖F‖ := by
  rw [abs_of_pos (div_pos (moment_pos _ _) (moment_pos _ _))]
  exact (eq14_global_bounds n _ (fun m => hF (nodes n m)) α hα 0 ‖F‖
    (fun m => (hF _).le) (fun m => (le_abs_self (F (nodes n m))).trans (F.norm_coe_le_norm _))).2

/-- Exact vertices AND uniform approximation for the actual row-corrected tables.
Uniform over all exponents with bounded ℓ¹ norm; the index set of flags can
be any finite type. -/
theorem corrected_uniform {Flag : Type*} [Fintype Flag]
    (F : Flag→C(Cube D,ℝ)) (hF : ∀c x,0<F c x)
    (hv : ∀c (i : Option D), F c (fun j => logisticUnit (vertex i (some j)))=1)
    (A : ℝ) (hA : 0≤A) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Flag, ∀ α : Option D→ℝ,
      (∑i,α i=1) → (∑i,|α i|)≤A →
      |moment (corrected (denominatorTable n) (sampledProfile n (F c))) α /
       moment (denominatorTable n) α - F c (fun i => logisticUnit (α (some i)))| < ε := by
  classical
  have hc (c : Flag) : ∀ᶠ n : ℕ in atTop,
      (A*(∑i,|rowTilt n (F c) i|))*Real.exp (A*(∑i,|rowTilt n (F c) i|))*‖F c‖ < ε/2 := by
    have ht : Tendsto (fun n => A*(∑i,|rowTilt n (F c) i|)) atTop (𝓝 0) := by
      simpa using (tilt_total_tendsto (F c) (hF c) (hv c)).const_mul A
    have ht' := (ht.mul (Real.continuous_exp.continuousAt.tendsto.comp ht)).mul_const ‖F c‖
    apply ht'.eventually_lt_const
    simpa using half_pos hε
  filter_upwards [Filter.eventually_all.2 hc,common_positive_uniform F hF (ε/2) (half_pos hε)]
    with n hsmall hval c α hα hl₁
  let R := moment (sampledProfile n (F c)) α / moment (denominatorTable n) α
  let f := F c (fun i => logisticUnit (α (some i)))
  let u := ∑i,α i*rowTilt n (F c) i
  let b := ∑i, |rowTilt n (F c) i|
  have hb : 0≤b := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hbi (i) : |rowTilt n (F c) i|≤b :=
    Finset.single_le_sum (fun j (_:j∈Finset.univ) => abs_nonneg (rowTilt n (F c) j)) (Finset.mem_univ i)
  have hu : |u|≤A*b := (abs_dot_le α _ b hbi).trans (mul_le_mul_of_nonneg_right hl₁ hb)
  have he : |Real.exp u-1|≤(A*b)*Real.exp (A*b) := (exp_sub_one_abs u).trans <|
    mul_le_mul hu (Real.exp_le_exp.2 hu) (Real.exp_pos _).le (mul_nonneg hA hb)
  rw [corrected_ratio _ _ (positive_sampledTable _ _ fun m => hF c (nodes _ m))]
  change |Real.exp u*R-f|<ε
  calc
    _ = |(Real.exp u-1)*R+(R-f)| := by congr 1; ring
    _ ≤ |Real.exp u-1| * |R|+|R-f| := by simpa only [abs_mul] using abs_add_le ((Real.exp u-1)*R) (R-f)
    _ ≤ (A*b)*Real.exp (A*b)*‖F c‖+|R-f| := by
      gcongr
      exact ratio_sample_norm (F c) (hF c) n α hα
    _ < ε := by linarith [hsmall c,hval c α hα]

/-- Exact corrected logarithmic bound valid uniformly on the UNBOUNDED exponent
plane. Only the sum of absolute exponents appears, not the Bernstein degree. -/
theorem corrected_global_log (F : C(Cube D,ℝ)) (hF : ∀x,0<F x) (K : ℝ)
    (hK : ∀x,|Real.log (F x)|≤K) (n : ℕ)
    (α : Option D→ℝ) (hα : ∑i,α i=1) (η : ℝ) (hb : ∀i,|rowTilt n F i|≤η) :
    |Real.log (moment (corrected (denominatorTable n) (sampledProfile n F)) α /
              moment (denominatorTable n) α)| ≤ K+(∑i,|α i|)*η := by
  let r := moment (sampledProfile n F) α / moment (denominatorTable n) α
  have hr : 0 < r := div_pos (moment_pos _ _) (moment_pos _ _)
  have hl (x) : Real.exp (-K)≤F x := by
    rw [←Real.exp_log (hF x)]
    exact Real.exp_le_exp.2 (abs_le.1 (hK x)).1
  have hh (x) : F x≤Real.exp K := by
    rw [←Real.exp_log (hF x)]
    exact Real.exp_le_exp.2 (abs_le.1 (hK x)).2
  have z := eq14_global_bounds n _ (fun m => hF (nodes n m)) α hα (Real.exp (-K)) (Real.exp K)
    (fun m => hl (nodes n m)) (fun m => hh (nodes n m))
  have hlog : |Real.log r|≤K := abs_le.2
    ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-K)) z.1,
     by simpa only [Real.log_exp] using Real.log_le_log hr z.2⟩
  rw [corrected_ratio _ _ (positive_sampledTable _ _ fun m => hF (nodes _ m)),
    Real.log_mul (Real.exp_pos _).ne' hr.ne',Real.log_exp]
  exact (abs_add_le ..).trans (by linarith [abs_dot_le α (rowTilt n F) η hb])

#print axioms tilt_tendsto_zero
#print axioms corrected_uniform
#print axioms corrected_global_log
end Release007.Analytic
