import CatalystSize.ApproximateCubature
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! # Rotation invariant moments of the unit sphere -/

open Set MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Pointwise
noncomputable section
namespace Release010.Approximate

private def rawSphere : Measure UnitSphere := (volume : Measure SphereSpace).toSphere

/-- Surface measure with total mass one. -/
def sphereProbability : Measure UnitSphere := (rawSphere Set.univ)⁻¹ • rawSphere

instance : IsProbabilityMeasure sphereProbability where
  measure_univ := by
    have hn : rawSphere Set.univ ≠ 0 := by
      rw [ne_eq, Measure.measure_univ_eq_zero]
      exact Measure.toSphere_ne_zero _
    have ht : rawSphere Set.univ ≠ ⊤ := by unfold rawSphere; exact measure_ne_top _ _
    simp [sphereProbability, ENNReal.inv_mul_cancel hn ht]

private def sphereEquiv (T : SphereSpace ≃ₗᵢ[ℝ] SphereSpace) : UnitSphere ≃ᵐ UnitSphere where
  toFun x := ⟨T x.val, mem_sphere_zero_iff_norm.mpr (by rw [T.norm_map]; exact mem_sphere_zero_iff_norm.mp x.property)⟩
  invFun x := ⟨T.symm x.val, mem_sphere_zero_iff_norm.mpr (by rw [T.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp x.property)⟩
  left_inv x := Subtype.ext (T.symm_apply_apply x.val)
  right_inv x := Subtype.ext (T.apply_symm_apply x.val)
  measurable_toFun := (T.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (T.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem volume_preserved (T : SphereSpace ≃ₗᵢ[ℝ] SphereSpace) :
    MeasurePreserving T volume volume := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := (b.map T).measurePreserving_repr_symm.comp b.measurePreserving_repr
  convert h using 1

private theorem sphere_preserved (T : SphereSpace ≃ₗᵢ[ℝ] SphereSpace) :
    MeasurePreserving (sphereEquiv T) sphereProbability sphereProbability := by
  let E := sphereEquiv T
  refine ⟨E.measurable, ?_⟩
  rw [sphereProbability, Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply E.measurable hs, rawSphere,
    Measure.toSphere_apply' _ (E.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let A : Set SphereSpace := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have hA : (volume : Measure SphereSpace) (T ⁻¹' A) = volume A := by
    have h := (volume_preserved T).map_eq
    change volume (T.toHomeomorph ⁻¹' A) = volume A
    rw [← T.toHomeomorph.measurableEmbedding.map_apply]
    exact congrArg (fun μ : Measure SphereSpace => μ A) h
  have heq : (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (E ⁻¹' s))) = T ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, rfl⟩
      change T (r • z.val) ∈ A
      rw [map_smul]
      exact ⟨r, hr, T z.val, ⟨E z, hz, rfl⟩, rfl⟩
    · intro hx
      change T x ∈ A at hx
      obtain ⟨r, hr, y, ⟨z, hz, rfl⟩, he⟩ := hx
      refine ⟨r, hr, T.symm z.val, ⟨E.symm z, ?_, rfl⟩, ?_⟩
      · simpa using hz
      · exact T.injective (by simpa only [map_smul, T.apply_symm_apply] using he)
  rw [heq, hA]

private theorem sphere_integral_iso (T : SphereSpace ≃ₗᵢ[ℝ] SphereSpace)
    (f : UnitSphere → ℝ) :
    ∫ x, f (sphereEquiv T x) ∂sphereProbability = ∫ x, f x ∂sphereProbability :=
  (sphere_preserved T).integral_comp' f

private def axis (i : Fin 3) : SphereSpace := EuclideanSpace.single i 1

private theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

private theorem coord_inner (i : Fin 3) (x : UnitSphere) :
    ⟪axis i, x.val⟫_ℝ = sphereCoord x i := by
  simp [axis, sphereCoord, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]

private theorem unit_marginal (a b : SphereSpace) (ha : ‖a‖ = ‖b‖) (f : ℝ → ℝ) :
    (∫ x : UnitSphere, f ⟪a, x.val⟫_ℝ ∂sphereProbability) =
      ∫ x : UnitSphere, f ⟪b, x.val⟫_ℝ ∂sphereProbability := by
  let T := (ℝ ∙ (a - b))ᗮ.reflection
  have hT : T a = b := Submodule.reflection_sub ha
  rw [← sphere_integral_iso T (fun x => f ⟪b, x.val⟫_ℝ)]
  apply integral_congr_ae
  filter_upwards [] with x
  change f ⟪a, x.val⟫_ℝ = f ⟪b, T x.val⟫_ℝ
  rw [← hT, T.inner_map_map]

private theorem continuous_proj (a : SphereSpace) :
    Continuous (fun x : UnitSphere => ⟪a, x.val⟫_ℝ) :=
  continuous_const.inner continuous_subtype_val

private theorem integrable_coord_pow_mul (a b : SphereSpace) (i j : ℕ) :
    Integrable (fun x : UnitSphere => ⟪a, x.val⟫_ℝ ^ i * ⟪b, x.val⟫_ℝ ^ j)
      sphereProbability :=
  (((continuous_proj a).pow i).mul ((continuous_proj b).pow j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

#print axioms sphere_preserved
#print axioms unit_marginal


private def spherePower (k : ℕ) : ℝ := ∫ x, sphereCoord x 0 ^ k ∂sphereProbability

private theorem spherePower_scale (v : SphereSpace) (k : ℕ) :
    (∫ x : UnitSphere, ⟪v, x.val⟫_ℝ ^ k ∂sphereProbability) = ‖v‖ ^ k * spherePower k := by
  by_cases hv : v = 0
  · subst v
    cases k <;> simp [spherePower]
  let a := ‖v‖⁻¹ • v
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ha : ‖a‖ = ‖axis 0‖ := by simp [a, norm_smul, hp.ne', axis_norm]
  have h : v = ‖v‖ • a := by simp [a, smul_smul, hp.ne']
  conv_lhs => rw [h]
  simp only [real_inner_smul_left, mul_pow, integral_const_mul]
  rw [unit_marginal a (axis 0) ha (fun t => t ^ k)]
  simp only [coord_inner, spherePower]

private theorem axis_orthogonal (a b : Fin 3) (h : a ≠ b) :
    ⟪axis a, axis b⟫_ℝ = 0 := by
  simp [axis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Ne.symm h]

private theorem norm_axis_add (s : ℝ) :
    ‖axis 0 + s • axis 1‖ ^ 2 = 1 + s ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, axis_orthogonal 0 1 (by decide),
    axis_orthogonal 1 0 (by decide)]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, axis_norm, axis_norm]
  ring

private def mixedMoment (a b : ℕ) : ℝ :=
  ∫ x, sphereCoord x 0 ^ a * sphereCoord x 1 ^ b ∂sphereProbability

private def mixedPoly (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((k.choose j : ℝ) * mixedMoment (k - j) j) * Polynomial.X ^ j

private theorem mixedPoly_eval (k : ℕ) (s : ℝ) :
    (mixedPoly k).eval s = ∫ x : UnitSphere, ⟪axis 0 + s • axis 1, x.val⟫_ℝ ^ k ∂sphereProbability := by
  simp only [mixedPoly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, inner_add_left, real_inner_smul_left, coord_inner]
  have hbin (x : UnitSphere) :
      (sphereCoord x 0 + s * sphereCoord x 1) ^ k =
        ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * s ^ j) *
          (sphereCoord x 0 ^ (k - j) * sphereCoord x 1 ^ j) := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  simp_rw [hbin]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    unfold mixedMoment
    ring
  · intro j _
    simpa only [coord_inner] using
      (integrable_coord_pow_mul (axis 0) (axis 1) (k - j) j).const_mul ((k.choose j : ℝ) * s ^ j)

private theorem mixedPoly_even (k : ℕ) :
    mixedPoly (2 * k) = Polynomial.C (spherePower (2 * k)) *
      (1 + Polynomial.X ^ 2) ^ k := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro s _
  change (mixedPoly (2 * k)).eval s = _
  rw [mixedPoly_eval, spherePower_scale, pow_mul, norm_axis_add]
  simp [mul_comm]

private theorem coeff_even (k : ℕ) :
    ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ k).coeff 2 = k := by
  induction k with
  | zero => norm_num [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow, ih, Polynomial.coeff_zero_eq_eval_zero]
    simp

private theorem spherePower_mixed (m : ℕ) :
    spherePower (2 * m + 2) = (2 * (m : ℝ) + 1) * mixedMoment (2 * m) 2 := by
  have hn : 2 * (m + 1) - 2 = 2 * m := by omega
  have he := congrArg (fun P : Polynomial ℝ => P.coeff 2) (mixedPoly_even (m + 1))
  have hcoef : (mixedPoly (2 * (m + 1))).coeff 2 =
      ((2 * (m + 1)).choose 2 : ℝ) * mixedMoment (2 * m) 2 := by
    change Polynomial.lcoeff ℝ 2 (∑ j ∈ Finset.range (2 * (m + 1) + 1), _) = _
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 2]
    · simp [hn]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  dsimp only at he
  rw [hcoef, Polynomial.coeff_C_mul, coeff_even] at he
  have hc : ((2 * (m + 1)).choose 2 : ℝ) = ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
    have hc' := Nat.add_one_mul_choose_eq (2 * m + 1) 1
    simp only [Nat.choose_one_right] at hc'
    have hc'' : (2 * (m + 1)).choose 2 * 2 = (2 * m + 2) * (2 * m + 1) := by
      convert hc'.symm using 2
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hc''
    push_cast at hcast
    linarith
  rw [hc, show 2 * (m + 1) = 2 * m + 2 by omega] at he
  push_cast at he
  have hmon : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfactor : ((m : ℝ) + 1) * ((2 * (m : ℝ) + 1) * mixedMoment (2 * m) 2) =
      ((m : ℝ) + 1) * spherePower (2 * m + 2) := by linear_combination he
  exact (mul_left_cancel₀ hmon.ne' hfactor).symm

private theorem mixed_symm (m : ℕ) :
    ∫ x, sphereCoord x 0 ^ m * sphereCoord x 2 ^ 2 ∂sphereProbability = mixedMoment m 2 := by
  let T := (ℝ ∙ (axis 1 - axis 2))ᗮ.reflection
  have h₁ : T (axis 1) = axis 2 := Submodule.reflection_sub (by simp [axis_norm])
  have h₀ : T (axis 0) = axis 0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_left, axis_orthogonal 1 0 (by decide), axis_orthogonal 2 0 (by decide), sub_zero]
  rw [mixedMoment, ← sphere_integral_iso T (fun x => sphereCoord x 0 ^ m * sphereCoord x 2 ^ 2)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [← coord_inner]
  change ⟪axis 0, T x.val⟫_ℝ ^ m * ⟪axis 2, T x.val⟫_ℝ ^ 2 =
    ⟪axis 0, x.val⟫_ℝ ^ m * ⟪axis 1, x.val⟫_ℝ ^ 2
  rw [← h₁, ← T.inner_map_map (axis 0) x.val, h₀, T.inner_map_map]

private theorem spherePower_split (m : ℕ) :
    spherePower m = spherePower (m + 2) + 2 * mixedMoment m 2 := by
  have h (x : UnitSphere) :
      sphereCoord x 0 ^ m = sphereCoord x 0 ^ (m + 2) +
        sphereCoord x 0 ^ m * sphereCoord x 1 ^ 2 +
        sphereCoord x 0 ^ m * sphereCoord x 2 ^ 2 := by
    have hu := sphereCoord_unit x
    simp only [dotProduct, Fin.sum_univ_three, ← pow_two] at hu
    rw [pow_add]
    linear_combination -(sphereCoord x 0 ^ m) * hu
  have hi (d : Fin 3) :
      Integrable (fun x : UnitSphere => sphereCoord x 0 ^ m * sphereCoord x d ^ 2)
        sphereProbability := by
    simpa only [coord_inner] using integrable_coord_pow_mul (axis 0) (axis d) m 2
  have h0 : Integrable (fun x : UnitSphere => sphereCoord x 0 ^ (m + 2)) sphereProbability :=
    ((continuous_sphereCoord 0).pow (m + 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    spherePower m = ∫ x : UnitSphere, sphereCoord x 0 ^ (m + 2) +
        sphereCoord x 0 ^ m * sphereCoord x 1 ^ 2 +
        sphereCoord x 0 ^ m * sphereCoord x 2 ^ 2 ∂sphereProbability :=
      integral_congr_ae (Filter.Eventually.of_forall h)
    _ = _ := by
      have h01 : Integrable (fun x : UnitSphere => sphereCoord x 0 ^ (m + 2) +
          sphereCoord x 0 ^ m * sphereCoord x 1 ^ 2) sphereProbability := h0.add (hi 1)
      rw [integral_add h01 (hi 2), integral_add h0 (hi 1), mixed_symm]
      change spherePower (m + 2) + mixedMoment m 2 + mixedMoment m 2 = _
      ring

private theorem spherePower_even (m : ℕ) : spherePower (2 * m) = 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp [spherePower]
  | succ m ih =>
    have hs := spherePower_split (2 * m)
    have hm := spherePower_mixed m
    have ha : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [ha, Nat.cast_succ]
    have hb : (2 * (m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1) * mixedMoment (2 * m) 2 = 1 := by
      calc
        _ = (2 * (m : ℝ) + 1) * spherePower (2 * m) := by rw [hs, hm]; ring
        _ = 1 := by rw [ih]; field_simp
    apply (eq_div_iff (by positivity : 2 * ((m : ℝ) + 1) + 1 ≠ 0)).mpr
    rw [hm]
    linear_combination hb

private theorem spherePower_odd (m : ℕ) : spherePower (2 * m + 1) = 0 := by
  let a := axis 0
  let T := (ℝ ∙ a)ᗮ.reflection
  have hT : T a = -a := Submodule.reflection_orthogonalComplement_singleton_eq_neg a
  have h (x : UnitSphere) : sphereCoord (sphereEquiv T x) 0 = -sphereCoord x 0 := by
    simp only [← coord_inner]
    change ⟪a, T x.val⟫_ℝ = -⟪a, x.val⟫_ℝ
    rw [← neg_inj, ← inner_neg_left, ← show T a = -a from hT, T.inner_map_map, neg_neg]
  have hi := sphere_integral_iso T (fun x => sphereCoord x 0 ^ (2 * m + 1))
  have hpow (t : ℝ) : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
    simp only [pow_succ (-t) (2 * m), pow_succ t (2 * m), pow_mul _ 2 m, neg_sq, mul_neg]
  have he : -spherePower (2 * m + 1) = spherePower (2 * m + 1) := by
    simpa only [spherePower, h, hpow, integral_neg] using hi
  linarith

private theorem spherePower_interval (k : ℕ) :
    spherePower k = (∫ t in (-1 : ℝ)..1, t ^ k) / 2 := by
  rw [integral_pow]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [spherePower_even, show 2 * m + 1 = (2 * m) + 1 from rfl, pow_succ, pow_mul]
    norm_num [Nat.cast_mul]
    ring
  · rw [spherePower_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
    norm_num

private theorem axisPolynomial (P : Polynomial ℝ) :
    (∫ x : UnitSphere, P.eval (sphereCoord x 0) ∂sphereProbability) =
      (∫ t in (-1 : ℝ)..1, P.eval t) / 2 := by
  simp_rw [Polynomial.eval_eq_sum_range]
  have hi (k : ℕ) : IntervalIntegrable (fun t : ℝ => P.coeff k * t ^ k) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
  rw [integral_finset_sum, intervalIntegral.integral_finset_sum]
  · simp only [integral_const_mul, intervalIntegral.integral_const_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_div_assoc, ← spherePower_interval]
    rfl
  · exact fun k _ => hi k
  · intro k _
    exact ((continuous_const.mul ((continuous_sphereCoord 0).pow k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The polynomial marginal of any unit direction is uniform on `[-1,1]`. -/
theorem spherePolynomial (a : SphereSpace) (ha : ‖a‖ = 1) (P : Polynomial ℝ) :
    (∫ x : UnitSphere, P.eval ⟪a, x.val⟫_ℝ ∂sphereProbability) =
      (∫ t in (-1 : ℝ)..1, P.eval t) / 2 := by
  rw [unit_marginal a (axis 0) (ha.trans (axis_norm 0).symm) (fun t => P.eval t), ← axisPolynomial]
  simp only [coord_inner]

/-- The same marginal in the distance coordinate `h = 1 - a · x`. -/
theorem spherePolynomial_sub (a : SphereSpace) (ha : ‖a‖ = 1) (P : Polynomial ℝ) :
    (∫ x : UnitSphere, P.eval (1 - ⟪a, x.val⟫_ℝ) ∂sphereProbability) =
      (∫ h in (0 : ℝ)..2, P.eval h) / 2 := by
  have h := spherePolynomial a ha (P.comp (1 - Polynomial.X))
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at h
  rw [intervalIntegral.integral_comp_sub_left (fun t => P.eval t)] at h
  norm_num at h
  exact h

/-- Integrating a linear projection against an axial weight keeps only its
component along the axis. -/
theorem sphereAxialMoment (a b : SphereSpace) (ha : ‖a‖ = 1) (f : ℝ → ℝ)
    (hf : Continuous f) :
    (∫ x : UnitSphere, f ⟪a, x.val⟫_ℝ * ⟪b, x.val⟫_ℝ ∂sphereProbability) =
      ⟪a, b⟫_ℝ * ∫ x : UnitSphere, f ⟪a, x.val⟫_ℝ * ⟪a, x.val⟫_ℝ ∂sphereProbability := by
  let c := b - ⟪a, b⟫_ℝ • a
  let T := (ℝ ∙ a).reflection
  have hA : T a = a := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self a)
  have hc : c ∈ (ℝ ∙ a)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [c, inner_sub_right, real_inner_smul_right, ha]
  have hC : T c = -c := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hc
  have hfix (x : UnitSphere) : ⟪a, (sphereEquiv T x).val⟫_ℝ = ⟪a, x.val⟫_ℝ := by
    change ⟪a, T x.val⟫_ℝ = _
    rw [← T.inner_map_map a x.val, hA]
  have hflip (x : UnitSphere) : ⟪c, (sphereEquiv T x).val⟫_ℝ = -⟪c, x.val⟫_ℝ := by
    change ⟪c, T x.val⟫_ℝ = _
    rw [← neg_inj, ← inner_neg_left, ← hC, T.inner_map_map, neg_neg]
  have hz : (∫ x : UnitSphere, f ⟪a, x.val⟫_ℝ * ⟪c, x.val⟫_ℝ ∂sphereProbability) = 0 := by
    have h := sphere_integral_iso T (fun x : UnitSphere => f ⟪a, x.val⟫_ℝ * ⟪c, x.val⟫_ℝ)
    simp only [hfix, hflip, mul_neg, integral_neg] at h
    linarith
  have hi (v : SphereSpace) :
      Integrable (fun x : UnitSphere => f ⟪a, x.val⟫_ℝ * ⟪v, x.val⟫_ℝ) sphereProbability :=
    ((hf.comp (continuous_proj a)).mul (continuous_proj v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hform (x : UnitSphere) : f ⟪a, x.val⟫_ℝ * ⟪b, x.val⟫_ℝ =
      f ⟪a, x.val⟫_ℝ * ⟪c, x.val⟫_ℝ + ⟪a, b⟫_ℝ * (f ⟪a, x.val⟫_ℝ * ⟪a, x.val⟫_ℝ) := by
    simp only [c, inner_sub_left, real_inner_smul_left]
    ring
  simp_rw [hform]
  rw [integral_add (hi c) ((hi a).const_mul _), hz, zero_add, integral_const_mul]

end Release010.Approximate
