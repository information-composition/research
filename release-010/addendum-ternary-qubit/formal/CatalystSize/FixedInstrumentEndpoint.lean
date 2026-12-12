import CatalystSize.FixedInstrumentPolynomial
import CatalystSize.FixedInstrumentSpectral
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Endpoint specializations of the fixed instrument -/

open Polynomial Filter
open scoped Matrix Polynomial Topology

noncomputable section
namespace Release010.FixedInstrument

section
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

def plusPencil (B : Fin 3 → Matrix Z Z ℝ) (u : ℝ) : Matrix Z Z ℝ :=
  B 0 + v u • B 1 + w u • B 2

omit [Fintype Z] [DecidableEq Z] in
theorem plusPencil_eq (B : Fin 3 → Matrix Z Z ℝ) {u : ℝ} (hu : (a : ℝ) < u) :
    plusPencil B u = weight u • inputAverage B (input u) := by
  ext j k
  simp [plusPencil, inputAverage, input, Fin.sum_univ_three, mul_add]
  field_simp [(weight_pos hu).ne']

private def intersectionMatrix (B : Fin 3 → Matrix Z Z ℝ) : Matrix Z Z ℝ[X] :=
  plusNumerator • 1 - cleared B

private theorem intersection_zero (B : Fin 3 → Matrix Z Z ℝ)
    (hEigen : ∀ u : ℝ, (a : ℝ) < u →
      ∃ r : Z → ℝ, r ≠ 0 ∧ plusPencil B u *ᵥ r = u • r) :
    (intersectionMatrix B).det = 0 := by
  apply eq_zero_of_infinite_isRoot
  apply (Set.Ioi_infinite (a : ℝ)).mono
  intro u hu
  obtain ⟨r, hr, he⟩ := hEigen u hu
  have hM : (evalRingHom u).mapMatrix (intersectionMatrix B) =
      (p1.eval u) • (u • (1 : Matrix Z Z ℝ) - plusPencil B u) := by
    ext j k
    have h := congrFun (congrFun (eval_cleared B hu) j) k
    simp only [Matrix.map_apply, coe_evalRingHom, Matrix.smul_apply, smul_eq_mul] at h
    have hp := congrFun (congrFun (plusPencil_eq B hu) j) k
    simp only [Matrix.smul_apply, smul_eq_mul] at hp
    rw [eval_rowDenominator hu, mul_assoc, ← hp] at h
    change (intersectionMatrix B j k).eval u = _
    by_cases hjk : j = k
    · subst k
      simp [intersectionMatrix, plusNumerator, h, mul_sub, mul_comm u]
    · simp [intersectionMatrix, plusNumerator, hjk, h, mul_comm u]
  change evalRingHom u (intersectionMatrix B).det = 0
  rw [RingHom.map_det, hM, Matrix.det_smul]
  suffices hd : (u • (1 : Matrix Z Z ℝ) - plusPencil B u).det = 0 by rw [hd, mul_zero]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨r, hr, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]⟩

def endpoint : ℂ := (1 / 4 : ℂ) * rawPhase

private def endpointEval : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom endpoint

private theorem endpoint_d : endpointEval d = 0 := by
  change eval₂ Complex.ofRealHom endpoint d = 0
  simp only [d, eval₂_add, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, Complex.ofRealHom_eq_coe]
  apply Complex.ext <;>
    norm_num [endpoint, rawPhase, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

private theorem endpoint_p1 : endpointEval p1 ≠ 0 := by
  have h : (endpointEval p1).re = -(1 / 200 : ℝ) := by
    rw [p1, map_add, map_mul, endpoint_d, mul_zero, zero_add]
    norm_num [endpointEval, endpoint, rawPhase, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.sub_re, Complex.sub_im]
  intro hz
  rw [hz, Complex.zero_re] at h
  norm_num at h

private theorem endpoint_numerator (x : Fin 3) :
    endpointEval (inputNumerator x) =
      (![endpointEval p1, 0, -(1 / 4 : ℂ) * endpointEval p1] : Fin 3 → ℂ) x := by
  fin_cases x
  · rfl
  · change endpointEval ((X - C (1 / 4)) * d) = 0
    rw [map_mul, endpoint_d, mul_zero]
  · change endpointEval (C (1 / 4) * (d - p1)) = -(1 / 4 : ℂ) * endpointEval p1
    rw [map_mul, map_sub, endpoint_d, zero_sub]
    have h : endpointEval (C (1 / 4)) = (1 / 4 : ℂ) := by norm_num [endpointEval]
    rw [h]
    ring

private def signedEndpoint (B : Fin 3 → Matrix Z Z ℝ) : Matrix Z Z ℝ :=
  (4 : ℝ) • B 0 - B 2

private theorem signedEndpoint_det (B : Fin 3 → Matrix Z Z ℝ)
    (h : (intersectionMatrix B).det = 0) :
    (rawPhase • (1 : Matrix Z Z ℂ) - (signedEndpoint B).map Complex.ofReal).det = 0 := by
  have hs := congrArg endpointEval h
  rw [RingHom.map_det, map_zero] at hs
  have hm : endpointEval.mapMatrix (intersectionMatrix B) =
      (endpointEval p1 * (1 / 4 : ℂ)) •
        (rawPhase • (1 : Matrix Z Z ℂ) - (signedEndpoint B).map Complex.ofReal) := by
    ext j k
    change endpointEval (intersectionMatrix B j k) = _
    simp only [intersectionMatrix, cleared, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, map_sub, map_mul, map_sum, endpoint_numerator]
    rw [Fin.sum_univ_three]
    by_cases hjk : j = k <;>
      simp [Matrix.one_apply, hjk, plusNumerator, endpointEval, endpoint, signedEndpoint] <;> ring
  rw [hm, Matrix.det_smul] at hs
  exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (mul_ne_zero endpoint_p1 (by norm_num)))

private def rescale (A : Matrix Z Z ℝ) (r : Z → ℝ) : Matrix Z Z ℝ :=
  fun i j => (r i)⁻¹ * A i j * r j

private theorem rescale_det (A : Matrix Z Z ℝ) (r : Z → ℝ) (hr : ∀ i, 0 < r i)
    (h : (rawPhase • (1 : Matrix Z Z ℂ) - A.map Complex.ofReal).det = 0) :
    (rawPhase • (1 : Matrix Z Z ℂ) - (rescale A r).map Complex.ofReal).det = 0 := by
  let D := Matrix.diagonal (fun i => (r i : ℂ))
  let Di := Matrix.diagonal (fun i => (r i : ℂ)⁻¹)
  have hm : rawPhase • (1 : Matrix Z Z ℂ) - (rescale A r).map Complex.ofReal =
      Di * (rawPhase • (1 : Matrix Z Z ℂ) - A.map Complex.ofReal) * D := by
    ext i j
    have hi : (r i : ℂ) ≠ 0 := by exact_mod_cast (hr i).ne'
    by_cases hij : i = j
    · subst j
      simp [D, Di, Matrix.diagonal_mul, Matrix.mul_diagonal, rescale, hi, mul_sub, sub_mul]
    · simp [D, Di, Matrix.diagonal_mul, Matrix.mul_diagonal, rescale, hij]
  rw [hm, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]

omit [DecidableEq Z] in
private theorem rescale_bound (B : Fin 3 → Matrix Z Z ℝ)
    (hB : ∀ x i j, 0 ≤ B x i j) {u : ℝ} (hu : (a : ℝ) < u)
    (r : Z → ℝ) (hr : ∀ i, 0 < r i) (he : plusPencil B u *ᵥ r = u • r) (i : Z) :
    ∑ j, |rescale (signedEndpoint B) r i j| ≤ max 4 (w u)⁻¹ * u := by
  let t := max 4 (w u)⁻¹
  have ht : 0 ≤ t := by exact (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hw : 1 ≤ t * w u := by
    calc
      1 = (w u)⁻¹ * w u := (inv_mul_cancel₀ (w_pos hu).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (w_pos hu).le
  have hterm (j : Z) : |signedEndpoint B i j| ≤ t * plusPencil B u i j := by
    calc
      _ ≤ 4 * B 0 i j + B 2 i j := by
        simpa [signedEndpoint, Matrix.sub_apply, Matrix.smul_apply,
          abs_of_nonneg (hB 2 i j), abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hB 0 i j))] using
          abs_sub (4 * B 0 i j) (B 2 i j)
      _ ≤ t * plusPencil B u i j := by
        simp only [plusPencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, ← mul_assoc]
        exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB 0 i j))
          (by simpa using mul_le_mul_of_nonneg_right hw (hB 2 i j))).trans
          (by linarith [mul_nonneg (mul_nonneg ht (v_pos hu).le) (hB 1 i j)])
  calc
    _ ≤ ∑ j, (r i)⁻¹ * (t * plusPencil B u i j) * r j := by
      apply Finset.sum_le_sum
      intro j _
      simpa [rescale, abs_mul, abs_of_pos (hr i), abs_of_pos (hr j)] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hterm j) (inv_nonneg.mpr (hr i).le)) (hr j).le
    _ = t * u := by
      have h := congrFun he i
      change ∑ j, plusPencil B u i j * r j = u * r i at h
      simp only [mul_assoc, ← Finset.mul_sum, h]
      field_simp [(hr i).ne']

/-- A nonnegative classical plus pencil cannot have a positive returned eigenvector
at every real parameter above the endpoint. -/
theorem plusPencil_positive_excluded (B : Fin 3 → Matrix Z Z ℝ)
    (hB : ∀ x i j, 0 ≤ B x i j)
    (he : ∀ u : ℝ, (a : ℝ) < u →
        ∃ r : Z → ℝ, (∀ i, 0 < r i) ∧ r ≠ 0 ∧ plusPencil B u *ᵥ r = u • r) : False := by
  have hd := signedEndpoint_det B (intersection_zero B (fun u hu => by
    obtain ⟨r, _, hr, h⟩ := he u hu
    exact ⟨r, hr, h⟩))
  let u (n : ℕ) : ℝ := (a : ℝ) + 1 / (↑n + 1)
  have hu (n : ℕ) : (a : ℝ) < u n := lt_add_of_pos_right _ (by positivity)
  have hlim : Tendsto u atTop (𝓝 (a : ℝ)) := by
    simpa [u] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw : Tendsto (fun n => w (u n)) atTop (𝓝 (a : ℝ)) := by
    have hf : response (a : ℝ) = 1 / 2 := by norm_num [response, e]
    have hcont : ContinuousAt (w : ℝ → ℝ) (a : ℝ) := by
      unfold w response denominator
      fun_prop (disch := norm_num [a, e])
    have hw' : w (a : ℝ) = (a : ℝ) := by norm_num [w, hf]
    simpa only [hw'] using hcont.tendsto.comp hlim
  have ht : Tendsto (fun n => max 4 (w (u n))⁻¹ * u n) atTop (𝓝 (1 : ℝ)) := by
    have hfour : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
    have hh := (hfour.max (hw.inv₀ (by norm_num [a]))).mul hlim
    norm_num [a] at hh
    exact hh
  choose r hr _ hret using fun n => he (u n) (hu n)
  exact signed_phase_limit_excluded (fun n => rescale (signedEndpoint B) (r n))
    (fun n => max 4 (w (u n))⁻¹ * u n) ht
    (fun n => rescale_bound B hB (hu n) (r n) (hr n) (hret n))
    (fun n => rescale_det _ _ (hr n) hd)

end

end Release010.FixedInstrument
