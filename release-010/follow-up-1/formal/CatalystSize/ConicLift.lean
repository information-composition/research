import CatalystSize.ApproximateLift
import CatalystSize.ApproximatePolynomialKernel
import CatalystSize.ApproximateSphereMoments

/-! # Finite stochastic rotations and the unconditional conic upper bound -/

open Set MeasureTheory
open scoped InnerProductSpace Matrix
noncomputable section
namespace Release010.Approximate

private abbrev Vec := Fin 3 → ℝ

private def euclidean (v : Vec) : SphereSpace := WithLp.toLp 2 v

private theorem inner_euclidean (a b : Vec) : ⟪euclidean a, euclidean b⟫_ℝ = b ⬝ᵥ a := by
  rw [euclidean, euclidean, EuclideanSpace.inner_toLp_toLp]
  simp

private theorem inner_sphere (v : Vec) (x : UnitSphere) :
    ⟪euclidean v, x.val⟫_ℝ = sphereCoord x ⬝ᵥ v :=
  inner_euclidean v (sphereCoord x)

private theorem euclidean_unit {v : Vec} (hv : v ⬝ᵥ v = 1) : ‖euclidean v‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (euclidean v)
  rw [inner_euclidean, hv] at h
  apply (sq_eq_sq₀ (norm_nonneg (euclidean v)) zero_le_one).mp
  simpa using h.symm

private theorem unit_dot_bounds {a b : Vec} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    1 - a ⬝ᵥ b ∈ Icc (0 : ℝ) 2 := by
  have h := abs_real_inner_le_norm (euclidean b) (euclidean a)
  rw [inner_euclidean, euclidean_unit hb, euclidean_unit ha, one_mul] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

private def axisVec (i : Fin 3) : Vec := Pi.single i 1

private theorem dot_axis (v : Vec) (i : Fin 3) : v ⬝ᵥ axisVec i = v i := by
  simp [dotProduct, axisVec, Pi.single_apply]

private theorem axis_unit (i : Fin 3) : axisVec i ⬝ᵥ axisVec i = 1 := by
  rw [dot_axis]
  simp [axisVec]

private theorem sphere_coord_integral (i : Fin 3) :
    ∫ x : UnitSphere, sphereCoord x i ∂sphereProbability = 0 := by
  have h := spherePolynomial (euclidean (axisVec i)) (euclidean_unit (axis_unit i)) Polynomial.X
  simp only [Polynomial.eval_X, inner_sphere, dot_axis, integral_id] at h
  norm_num at h
  exact h

private theorem sphere_covariance (i j : Fin 3) :
    ∫ x : UnitSphere, sphereCoord x i * sphereCoord x j ∂sphereProbability =
      if i = j then 1 / 3 else 0 := by
  have hg := sphereAxialMoment (euclidean (axisVec i)) (euclidean (axisVec j))
    (euclidean_unit (axis_unit i)) id continuous_id
  have hm := spherePolynomial (euclidean (axisVec i)) (euclidean_unit (axis_unit i))
    (Polynomial.X ^ 2)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, inner_sphere, dot_axis, integral_pow] at hm
  norm_num at hm
  simp only [id_eq, inner_sphere, inner_euclidean, dot_axis, ← pow_two] at hg
  rw [hg, hm]
  by_cases hij : i = j
  · subst j
    simp [axisVec]
  · simp [axisVec, hij]

private def shifted (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (1 - Polynomial.X)

private theorem shifted_degree (P : Polynomial ℝ) : (shifted P).natDegree ≤ P.natDegree := by
  have h : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
    by
      have h₁ : (1 : Polynomial ℝ).natDegree ≤ 1 := by simp
      simpa only [max_self] using Polynomial.natDegree_sub_le_of_le h₁
        (Polynomial.natDegree_X_le (R := ℝ))
  exact Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left P.natDegree h)

private theorem shifted_eval (P : Polynomial ℝ) (t : ℝ) :
    (shifted P).eval t = P.eval (1 - t) := by simp [shifted, Polynomial.eval_comp]

private theorem sphere_kernel_mass (P : Polynomial ℝ) (v : Vec) (hv : v ⬝ᵥ v = 1)
    (hm : (∫ h in (0 : ℝ)..2, P.eval h) / 2 = 1) :
    ∫ x : UnitSphere, (shifted P).eval (sphereCoord x ⬝ᵥ v) ∂sphereProbability = 1 := by
  simpa only [shifted_eval, inner_sphere, hm] using
    spherePolynomial_sub (euclidean v) (euclidean_unit hv) P

private theorem sphere_kernel_linear (P : Polynomial ℝ) (v r : Vec) (hv : v ⬝ᵥ v = 1)
    (hm : (∫ h in (0 : ℝ)..2, P.eval h) / 2 = 1)
    (η : ℝ) (he : (∫ h in (0 : ℝ)..2, h * P.eval h) / 2 = η) :
    ∫ x : UnitSphere, (sphereCoord x ⬝ᵥ r) * (shifted P).eval (sphereCoord x ⬝ᵥ v)
        ∂sphereProbability = (1 - η) * (v ⬝ᵥ r) := by
  have hi := sphereAxialMoment (euclidean v) (euclidean r) (euclidean_unit hv)
    (fun t => (shifted P).eval t) (shifted P).continuous
  simp only [inner_sphere, inner_euclidean] at hi
  simp_rw [mul_comm (sphereCoord _ ⬝ᵥ r), hi]
  have ha := spherePolynomial_sub (euclidean v) (euclidean_unit hv) ((1 - Polynomial.X) * P)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    inner_sphere, sub_sub_cancel] at ha
  have hb : (∫ h in (0 : ℝ)..2, (1 - h) * P.eval h) / 2 = 1 - η := by
    simp only [sub_mul, one_mul]
    have hcont : Continuous (fun h : ℝ => h * P.eval h) := continuous_id.mul P.continuous
    rw [intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    rw [sub_div, hm, he]
  rw [hb] at ha
  have hval : (∫ x : UnitSphere, (shifted P).eval (sphereCoord x ⬝ᵥ v) *
      (sphereCoord x ⬝ᵥ v) ∂sphereProbability) = 1 - η := by
    simp_rw [shifted_eval, mul_comm (P.eval _)]
    exact ha
  rw [hval, dotProduct_comm v r, mul_comm]

/-- Applying exact cubature to the axial polynomial gives six stochastic
kernels with identical contraction and common positive weights. -/
def SphereCubature.rotationKernels {d n : ℕ} (G : SphereCubature sphereProbability d n)
    (δ : ℝ) (P : Polynomial ℝ) (η : ℝ) (hd : P.natDegree + 1 ≤ d) (h₂ : 2 ≤ d)
    (hp : ∀ h ∈ Icc (0 : ℝ) 2, 0 ≤ P.eval h)
    (hm : (∫ h in (0 : ℝ)..2, P.eval h) / 2 = 1)
    (he : (∫ h in (0 : ℝ)..2, h * P.eval h) / 2 = η)
    (hη : 0 ≤ η) (hη' : η ≤ δ ^ 2 / 64) : ConicRotationKernels n δ where
  direction j := sphereCoord (G.node j)
  weight := G.weight
  weight_pos := G.pos
  weight_sum := G.sum_one
  unit j := sphereCoord_unit (G.node j)
  center i := by
    simpa only [Polynomial.eval_one, mul_one, sphere_coord_integral] using
      G.exact_coordinate_polynomial 0 1 (by simpa using (show 1 ≤ d by omega)) i
  covariance i j := by
    have h := G.exact_coordinate_polynomial (axisVec j) Polynomial.X
      (by simpa using h₂) i
    simpa only [Polynomial.eval_X, dot_axis, ← mul_assoc, sphere_covariance] using h
  ρ := 1 - η
  loss_nonneg := by linarith
  loss_le := by linarith
  kernel i y j k := G.weight j *
    (shifted P).eval (sphereCoord (G.node j) ⬝ᵥ rotationAt δ i y (sphereCoord (G.node k)))
  kernel_nonneg i y j k := by
    rw [shifted_eval]
    refine mul_nonneg (G.pos j).le (hp _ (unit_dot_bounds (sphereCoord_unit _) ?_))
    rw [rotationAt_unit, sphereCoord_unit]
  kernel_sum i y k := by
    let v := rotationAt δ i y (sphereCoord (G.node k))
    have hv : v ⬝ᵥ v = 1 := by dsimp only [v]; rw [rotationAt_unit, sphereCoord_unit]
    rw [G.exact_projected_polynomial v (shifted P) (by have := shifted_degree P; omega)]
    exact sphere_kernel_mass P v hv hm
  kernel_action i y t r j := by
    let v := rotationAt δ i (1 - y) (sphereCoord (G.node j))
    have hv : v ⬝ᵥ v = 1 := by dsimp only [v]; rw [rotationAt_unit, sphereCoord_unit]
    have htranspose (k : Fin n) :
        sphereCoord (G.node j) ⬝ᵥ rotationAt δ i y (sphereCoord (G.node k)) =
          sphereCoord (G.node k) ⬝ᵥ v :=
      (rotationAt_dot δ i y _ _).trans (dotProduct_comm _ _)
    change (∑ k, G.weight j * (shifted P).eval
      (sphereCoord (G.node j) ⬝ᵥ rotationAt δ i y (sphereCoord (G.node k))) *
      (G.weight k * (t + sphereCoord (G.node k) ⬝ᵥ r))) =
      G.weight j * (t + (1 - η) * (sphereCoord (G.node j) ⬝ᵥ rotationAt δ i y r))
    simp_rw [htranspose]
    have hform (k : Fin n) :
        G.weight j * (shifted P).eval (sphereCoord (G.node k) ⬝ᵥ v) *
          (G.weight k * (t + sphereCoord (G.node k) ⬝ᵥ r)) =
        G.weight j * (t * (G.weight k * (shifted P).eval (sphereCoord (G.node k) ⬝ᵥ v)) +
          G.weight k * ((sphereCoord (G.node k) ⬝ᵥ r) *
            (shifted P).eval (sphereCoord (G.node k) ⬝ᵥ v))) := by ring
    have hdeg : (shifted P).natDegree + 1 ≤ d := by have := shifted_degree P; omega
    simp only [hform, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [G.exact_projected_polynomial v (shifted P) (by omega), sphere_kernel_mass P v hv hm,
      G.exact_linear_polynomial v r (shifted P) hdeg, sphere_kernel_linear P v r hv hm η he,
      mul_one, rotationAt_dot]

/-- All six stochastic rotations use at most `2^26 / δ²` common labels. -/
theorem conicRotationKernels_exists (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1536) :
    ∃ n : ℕ, (n : ℝ) ≤ 2 ^ 26 / δ ^ 2 ∧ Nonempty (ConicRotationKernels n δ) := by
  have htarget : 1 ≤ 512 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  obtain ⟨k, hk₀, hk₁⟩ := exists_nat_pow_near htarget (by norm_num : (1 : ℝ) < 2)
  let m := k + 1
  let L : ℝ := 2 ^ m
  have hL : 0 < L := by positivity
  have hL₀ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL₁ : 512 / δ ≤ L := hk₁.le
  have hL₂ : L ≤ 1024 / δ := by
    dsimp only [L, m]
    rw [pow_succ]
    linarith only [hk₀, show (1024 : ℝ) / δ = 2 * (512 / δ) by ring]
  obtain ⟨P, η, hdeg, hp, hm, he, hη, hη'⟩ := concentratedPolynomial m
  let d := 3 * 2 ^ m + 1
  obtain ⟨n, hn, ⟨G⟩⟩ := sphereCubature_exists sphereProbability d
  have hcount : (n : ℝ) ≤ 2 * (3 * L + 2) ^ 2 + 1 := by
    have hcast : (n : ℝ) ≤ ((2 * (d + 1) ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast [d] at hcast
    convert hcast using 1
    dsimp only [L]
    ring
  have hs : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL₀
  have hsq : (3 * L + 2) ^ 2 ≤ (5 * L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hqs : L ^ 2 ≤ (1024 / δ) ^ 2 := pow_le_pow_left₀ hL.le hL₂ 2
  have htwo : 2 ≤ d := by
    have hpow : 0 < (2 : ℕ) ^ m := by positivity
    dsimp only [d]
    omega
  refine ⟨n, ?_, ⟨G.rotationKernels δ P η (by dsimp [d]; omega) htwo hp hm he hη ?_⟩⟩
  · calc
      (n : ℝ) ≤ 51 * L ^ 2 := by nlinarith only [hcount, hs, hsq]
      _ ≤ 64 * (1024 / δ) ^ 2 := by nlinarith only [hqs, hs]
      _ = 2 ^ 26 / δ ^ 2 := by rw [div_pow]; norm_num; ring
  · have hlower : (512 / δ) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by positivity) hL₁ 2
    have hlower' : 512 ^ 2 ≤ L ^ 2 * δ ^ 2 := by
      rw [div_pow] at hlower
      exact (div_le_iff₀ (by positivity)).mp hlower
    apply hη'.trans
    change 1152 / L ^ 2 ≤ δ ^ 2 / 64
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hlower']

theorem conicRotationKernelBound : ConicRotationKernelBound :=
  ⟨2 ^ 26, by norm_num, conicRotationKernels_exists⟩

/-- The exact witness has positive state columns and positive entries in all
six physical branches. -/
theorem conicExactWitness_exists (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1536) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ 2 ^ 26 / δ ^ 2 ∧
      ∃ W : ClassicalWitness (Fin n)
          (fun u : {u : ℝ // Arc u} => input δ u.val)
          (fun u : {u : ℝ // Arc u} => output δ u.val),
        (∀ u j, 0 < W.state u j) ∧ (∀ y x j k, 0 < W.outcome y x j k) := by
  obtain ⟨n, hn, ⟨G⟩⟩ := conicRotationKernels_exists δ hδ hδ'
  have hn' : 1 ≤ n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    simpa using G.weight_sum
  exact ⟨n, hn', hn, G.exactWitness hδ hδ', G.exactWitness_state_pos hδ hδ',
    G.exactWitness_outcome_pos hδ hδ'⟩

/-- A single exact classical witness works on the whole conic arc at every
allowed tuning. -/
theorem exactConicLift : ExactConicLift :=
  exactConicLift_of_rotationKernels conicRotationKernelBound

/-- The uniform `O(ε^(-1/4))` classical label bound on the conic family. -/
theorem approxFamilyUpper : ApproxFamilyUpper :=
  approxFamilyUpper_of_exactConicLift exactConicLift

#print axioms conicRotationKernels_exists
#print axioms conicRotationKernelBound
#print axioms conicExactWitness_exists
#print axioms exactConicLift
#print axioms approxFamilyUpper

end Release010.Approximate
