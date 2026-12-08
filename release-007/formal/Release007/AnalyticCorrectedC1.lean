import Release007.AnalyticCorrectedCalc
/-! # The corrected positive tables approximate first derivatives as well as values (§4.3)
Uniformly for every affine exponent slice in a bounded ℓ¹ set. The tilted
factor is differentiated, not tacitly discarded. -/
noncomputable section
open Filter Polynomial
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem rawSlice_bound (F : C(Cube (Option D),ℝ)) (f : ℝ→Cube D→ℝ)
    (he : ∀x y,F (cubePair x y)=f x y) (hp : ∀x,0<F x) (n : ℕ)
    (v : D→ℝ) (t : ℝ) : |(rectPoly n f (sliceCube v)).eval (logistic t)|≤‖F‖ := by
  have z := ratio_sample_norm F hp n (sliceAlpha v t) (slice_sum v t)
  rw [←eq14 n _ (fun m => hp (nodes n m)) _ (slice_sum v t),samples_of_slice F f he] at z
  have h : (fun i : Option D => logistic (sliceAlpha v t (some i))) = coordinates (logistic t) (sliceCube v) := by
    funext i;cases i <;> rfl
  rwa [h,tensor_eq_rectPoly] at z

private theorem deriv_error_scalar (E a R d g L : ℝ) :
    |E*(a*R+d*L)-g*L| ≤ |E| * |a| * |R| + |E| * |d-g| * |L| + |E-1| * |g| * |L| := by
  calc
    _ = |(E*a*R+E*(d-g)*L)+(E-1)*g*L| := by congr 1;ring
    _ ≤ |E*a*R+E*(d-g)*L| + |(E-1)*g*L| := abs_add_le _ _
    _ ≤ (|E*a*R|+|E*(d-g)*L|)+|(E-1)*g*L| := add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by simp only [abs_mul]

/-- Genuine uniform partial-derivative convergence of the strictly positive
denominator and its ACTUAL independently mass-corrected numerator. The degree
is not allowed to depend on the other exponent coordinates or on the slice
parameter. `f` is a smooth-in-this-coordinate presentation of `F`. -/
theorem corrected_slice_derivative_uniform
    (F : C(Cube (Option D),ℝ)) (f g : ℝ→Cube D→ℝ)
    (he : ∀x y,F (cubePair x y)=f x y) (hp : ∀x,0<F x)
    (hv : ∀i : Option (Option D), F (fun j => logisticUnit (vertex i (some j)))=1)
    (hd : ∀t y,HasDerivAt (fun s=>f s y) (g t y) t)
    (hc : Continuous (fun p : unitInterval×Cube D => g p.1 p.2))
    (A : ℝ) (hA : 0≤A) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : D→ℝ) (t : ℝ),
      (∑i,|sliceAlpha v t i|)≤A →
      |deriv (correctedSlice (n+1) F v) t -
       deriv (fun s => f (logistic s) (sliceCube v)) t|<ε := by
  classical
  let G : C(unitInterval×Cube D,ℝ) := ⟨_,hc⟩
  let B (n : ℕ) := ∑i,|rowTilt (n+1) F i|
  have hb : Tendsto B atTop (𝓝 0) := (tilt_total_tendsto F hp hv).comp (tendsto_add_atTop_nat 1)
  have hu₀ : Tendsto (fun n=>A*B n) atTop (𝓝 0) := by simpa only [mul_zero] using hb.const_mul A
  have hexp : Tendsto (fun n=>Real.exp (A*B n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hu₀
  have hs₁ : ∀ᶠ n : ℕ in atTop, Real.exp (A*B n)*(2*B n)*‖F‖ < ε/4 := by
    apply ((hexp.mul (hb.const_mul 2)).mul_const ‖F‖).eventually_lt_const
    simpa using (by linarith : 0<ε/4)
  have hs₂ : ∀ᶠ n : ℕ in atTop, (A*B n)*Real.exp (A*B n)*‖G‖ < ε/4 := by
    apply ((hu₀.mul hexp).mul_const ‖G‖).eventually_lt_const
    simpa using (by linarith : 0<ε/4)
  have htwo : ∀ᶠ n : ℕ in atTop, Real.exp (A*B n)<2 := hexp.eventually_lt_const (by norm_num)
  have hraw := tensor_derivative_uniform f g hd hc (ε/4) (by linarith)
  filter_upwards [hs₁,hs₂,htwo,hraw] with n h₁ h₂ ht hr v t hα
  let i₀ : Option (Option D) := none
  let i₁ : Option (Option D) := some none
  let u := dotSlice (rowTilt (n+1) F) v t
  let P := rectPoly (n+1) f (sliceCube v)
  let x := logisticUnit t
  let y := sliceCube v
  let a := rowTilt (n+1) F i₁-rowTilt (n+1) F i₀
  have hB : 0≤B n := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hBi (i) : |rowTilt (n+1) F i|≤B n :=
    Finset.single_le_sum (fun j (_:j∈Finset.univ) => abs_nonneg (rowTilt (n+1) F j)) (Finset.mem_univ i)
  have hu : |u|≤A*B n := (abs_dot_le (sliceAlpha v t) _ _ hBi).trans (mul_le_mul_of_nonneg_right hα hB)
  have ha : |a|≤2*B n := (abs_sub _ _).trans (by linarith [hBi i₁,hBi i₀])
  have hE : |Real.exp u| ≤ Real.exp (A*B n) := by rw [abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.2 ((le_abs_self u).trans hu)
  have hE' : |Real.exp u-1|≤(A*B n)*Real.exp (A*B n) := (exp_sub_one_abs u).trans <|
    mul_le_mul hu (Real.exp_le_exp.2 hu) (Real.exp_pos _).le (mul_nonneg hA hB)
  have hL : |logisticSlope t|≤1 := by rw [abs_of_nonneg (logisticSlope_bounds t).1];exact (logisticSlope_bounds t).2
  have hR : |P.eval (logistic t)|≤‖F‖ := rawSlice_bound F f he hp _ _ _
  have hG : |g (logistic t) y|≤‖G‖ := G.norm_coe_le_norm (x,y)
  have hpol := hr x y
  simp_rw [tensor_eq_rectPoly] at hpol
  rw [((rectPoly (n+1) f y).hasDerivAt _).deriv] at hpol
  have hP : |P.derivative.eval (logistic t)-g (logistic t) y|≤ε/4 := hpol.le
  have htgt : HasDerivAt (fun s => f (logistic s) (sliceCube v)) (g (logistic t) y * logisticSlope t) t := (hd (logistic t) y).comp t (logistic_hasDerivAt t)
  rw [(correctedSlice_hasDerivAt _ F f he hp v t).deriv,htgt.deriv]
  change |Real.exp u*(a*P.eval (logistic t)+P.derivative.eval (logistic t)*logisticSlope t)-
    g (logistic t) y*logisticSlope t|<ε
  apply lt_of_le_of_lt (deriv_error_scalar ..)
  have h₃ : |Real.exp u| * |a| * |P.eval (logistic t)|≤Real.exp (A*B n)*(2*B n)*‖F‖ := by gcongr
  have h₄ : |Real.exp u| * |P.derivative.eval (logistic t)-g (logistic t) y| * |logisticSlope t|≤2*(ε/4)*1 := by
    gcongr
    exact hE.trans ht.le
  have h₅ : |Real.exp u-1| * |g (logistic t) y| * |logisticSlope t|≤(A*B n)*Real.exp (A*B n)*‖G‖*1 := by gcongr
  linarith

/-- All flags use one common polynomial degree and denominator, including after
row normalization. Evaluation, first partial derivative, positivity and
row-mass conservation refer to the same actual tables. -/
theorem corrected_family_C1 {J : Type*} [Fintype J]
    (F : J→C(Cube (Option D),ℝ)) (f g : J→ℝ→Cube D→ℝ)
    (he : ∀j x y,F j (cubePair x y)=f j x y) (hp : ∀j x,0<F j x)
    (hv : ∀j (i : Option (Option D)), F j (fun k => logisticUnit (vertex i (some k)))=1)
    (hd : ∀j t y,HasDerivAt (fun s=>f j s y) (g j t y) t)
    (hc : ∀j,Continuous (fun p : unitInterval×Cube D => g j p.1 p.2))
    (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : J,
      (∀i l,0<corrected (denominatorTable (n+1)) (sampledProfile (n+1) (F j)) i l) ∧
      (∀i,mass (corrected (denominatorTable (n+1)) (sampledProfile (n+1) (F j))) i =
         mass (denominatorTable (n+1)) i) ∧
      ∀ (v : D→ℝ) (t : ℝ), (∑i,|sliceAlpha v t i|)≤A →
        |correctedSlice (n+1) (F j) v t - f j (logistic t) (sliceCube v)|<ε ∧
        |deriv (correctedSlice (n+1) (F j) v) t -
          deriv (fun s => f j (logistic s) (sliceCube v)) t|<ε := by
  have HH := (tendsto_add_atTop_nat 1).eventually (corrected_uniform F hp hv A hA ε hε)
  have HD := Filter.eventually_all.2 (fun j : J => corrected_slice_derivative_uniform (F j) (f j) (g j)
    (he j) (hp j) (hv j) (hd j) (hc j) A hA ε hε)
  filter_upwards [HH,HD] with n h₀ h₁ j
  have hpos := positive_sampledTable (n+1) _ (fun m => hp j (nodes _ m))
  refine ⟨corrected_pos _ _ hpos,mass_corrected _ _ (positive_denominatorTable _) hpos,?_⟩
  intro v t hvt
  refine ⟨?_,h₁ j v t hvt⟩
  have hz := h₀ j (sliceAlpha v t) (slice_sum v t) hvt
  have hr : (fun i => logisticUnit (sliceAlpha v t (some i))) = cubePair (logisticUnit t) (sliceCube v) := by
    funext i;cases i <;> rfl
  rw [hr,he j] at hz;exact hz

#print axioms corrected_slice_derivative_uniform
#print axioms corrected_family_C1
end Release007.Analytic