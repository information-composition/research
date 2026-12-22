import CatalystSize.ApproximateAlgebra
import CatalystSize.ApproximateTrees

/-! # Product defects and the class dichotomy -/

open Polynomial Matrix Finset
open scoped Matrix
noncomputable section
namespace Release010.Approximate

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

private def averagedNumerator (B : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) : Matrix Z Z ℝ[X] :=
  fun j k => ∑ x, C (B x j k) * inputNumerator δ x

private theorem averagedNumerator_degree (B : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (j k : Z) :
    (averagedNumerator B δ j k).natDegree ≤ 4 :=
  natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_C_mul_le _ _).trans (inputNumerator_degree δ x)

private theorem averagedNumerator_eval (B : Fin 3 → Matrix Z Z ℝ) (δ u : ℝ)
    (hF : 1 + u ^ 2 ≠ 0) (hJ : 1 - 2 * u - u ^ 2 ≠ 0) (j k : Z) :
    (averagedNumerator B δ j k).eval u =
      ((1 + u ^ 2) * (1 - 2 * u - u ^ 2)) * inputAverage B (input δ u) j k := by
  simp only [averagedNumerator, eval_finset_sum, eval_mul, eval_C, eval_inputNumerator δ u hF hJ,
    inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

private def complexAverage (B : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℂ) (j k : Z) : ℂ :=
  ∑ x, p x * (B x j k : ℂ)

private theorem averagedNumerator_eval₂ (B : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (u : ℂ)
    (hF : 1 + u ^ 2 ≠ 0) (hJ : 1 - 2 * u - u ^ 2 ≠ 0) (j k : Z) :
    (averagedNumerator B δ j k).eval₂ Complex.ofRealHom u =
      ((1 + u ^ 2) * (1 - 2 * u - u ^ 2)) * complexAverage B (input (δ : ℂ) u) j k := by
  simp only [averagedNumerator, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_inputNumerator δ u hF hJ,
    complexAverage, ofRealHom_eq_cast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

private theorem arc_denominator {u : ℝ} (hu : Arc u) : 1 - 2 * u - u ^ 2 ≠ 0 := by
  intro h
  have hw := (arc_bounds hu).2.2.1
  norm_num [w, h] at hw

private theorem cofactor_product (A B : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ x, 0 < p x) (hA : ∀ x j k, 0 ≤ A x j k)
    (hc : ∀ k, ∑ j, inputAverage A p j k = 1)
    (hirred : ∀ j k, Relation.ReflTransGen (fun j k => 0 < inputAverage A p k j) j k)
    (r : Z → ℝ) (hr : ∀ j, 0 < r j) (hrstat : inputAverage A p *ᵥ r = r)
    (g : ℝ) (hprod : inputAverage B p *ᵥ r = g • r) :
    (∀ j, 0 < treeValue A p j) ∧ inputAverage B p *ᵥ treeValue A p = g • treeValue A p := by
  let v := treeValue A p
  have hT (j k : Z) : 0 ≤ inputAverage A p j k := by
    simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (hA x j k)
  obtain ⟨hstat, hne⟩ := stationary_diagonalCofactors (inputAverage A p) hT hc hirred
  simp_rw [← treeValue_cofactor A p (hp 0).ne' hc] at hstat hne
  have hv (j : Z) : 0 < v j := by
    refine lt_of_le_of_ne ?_ (hne j).symm
    apply Finset.sum_nonneg
    intro f _
    exact mul_nonneg (treeCoefficient_nonneg A hA j f)
      (Finset.prod_nonneg fun k _ => (hp _).le)
  refine ⟨hv, ?_⟩
  let D := ∑ j, v j
  let S := ∑ j, r j
  have hD : 0 < D := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hS : 0 < S := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have he : D⁻¹ • v = S⁻¹ • r := by
    apply stationary_probability_unique (inputAverage A p) hT hirred
    · exact fun j => mul_pos (inv_pos.mpr hS) (hr j)
    · rw [Matrix.mulVec_smul, show inputAverage A p *ᵥ v = v from hstat]
    · rw [Matrix.mulVec_smul, hrstat]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show D = ∑ j, v j from rfl,
        inv_mul_cancel₀ hD.ne']
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show S = ∑ j, r j from rfl,
        inv_mul_cancel₀ hS.ne']
  apply smul_right_injective (Z → ℝ) (inv_ne_zero hD.ne')
  change D⁻¹ • (inputAverage B p *ᵥ v) = D⁻¹ • (g • v)
  rw [← Matrix.mulVec_smul, smul_comm (D⁻¹) g, he, Matrix.mulVec_smul, hprod, smul_comm]

private theorem crossed_inputs (δ : ℝ) (z v : ℂ) (hz : z ^ 2 = -1) (hv : v ^ 2 = 3) :
    input (δ : ℂ) (crossing z v) =
      (![1 / 3 + 32 * (δ : ℂ) * z, 1 / 3 - 32 * (δ : ℂ) * z, 1 / 3] : Fin 3 → ℂ) := by
  obtain ⟨_, _, ht, _, hc⟩ := inverse_crossing z v hz hv
  funext x
  change t (crossing z v) = z at ht
  change c (crossing z v) = 0 at hc
  fin_cases x <;> simp [input, ht, hc] <;> ring

private theorem crossed_input_distance (δ : ℝ) (hδ : 0 ≤ δ) (z v : ℂ)
    (hz : z ^ 2 = -1) (hv : v ^ 2 = 3) (x : Fin 3) :
    ‖3 * input (δ : ℂ) (crossing z v) x - 1‖ ≤ 96 * δ := by
  have hzNorm : ‖z‖ = 1 := by
    have h := congrArg norm hz
    simp only [norm_pow, norm_neg, norm_one] at h
    nlinarith [norm_nonneg z]
  rw [crossed_inputs δ z v hz hv]
  fin_cases x
  · change ‖3 * (1 / 3 + 32 * (δ : ℂ) * z) - 1‖ ≤ _
    rw [show 3 * (1 / 3 + 32 * (δ : ℂ) * z) - 1 = (96 : ℂ) * δ * z by ring]
    simp [norm_mul, hzNorm, Real.norm_eq_abs, abs_of_nonneg hδ]
  · change ‖3 * (1 / 3 - 32 * (δ : ℂ) * z) - 1‖ ≤ _
    rw [show 3 * (1 / 3 - 32 * (δ : ℂ) * z) - 1 = -((96 : ℂ) * δ * z) by ring]
    simp [norm_mul, hzNorm, Real.norm_eq_abs, abs_of_nonneg hδ]
  · change ‖(3 : ℂ) * (1 / 3) - 1‖ ≤ _
    norm_num
    positivity

/-- Reduction on a fixed irreducible block. The stationary law is allowed to vary
arbitrarily with the hypothesis. A nonzero defect gives the root bound, and an
identically zero defect gives the affine response. -/
theorem irreducible_class_dichotomy {I : Type*} [DecidableEq I]
    (U : Finset I) (u : I → ℝ) (hu : ∀ i ∈ U, Arc (u i)) (huinj : Set.InjOn u ↑U)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 1536)
    (hsmall : 2 * ((Fintype.card Z - 1 : ℕ) : ℝ) * (96 * δ) < 1)
    (A B : Fin 3 → Matrix Z Z ℝ) (hA : ∀ x j k, 0 ≤ A x j k)
    (g : I → ℝ)
    (hr : ∀ i ∈ U, ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      inputAverage A (input δ (u i)) *ᵥ r = r ∧
      inputAverage B (input δ (u i)) *ᵥ r = g i • r)
    (hc : ∀ i ∈ U, ∀ k, ∑ j, inputAverage A (input δ (u i)) j k = 1)
    (hi : ∀ i ∈ U, ∀ j k, Relation.ReflTransGen
      (fun j k => 0 < inputAverage A (input δ (u i)) k j) j k) :
    U.card ≤ 8 * Fintype.card Z - 4 ∨
      ∃ a b d : ℝ, ∀ i ∈ U, g i = a + b * t (u i) + d * c (u i) := by
  classical
  by_cases hU : U.Nonempty
  · let v := treePolynomial A δ
    let M := averagedNumerator B δ
    let E := ∑ j, v j
    let N := ∑ j, (M *ᵥ v) j
    let defect (j : Z) := E * (M *ᵥ v) j - N * v j
    let D (x : ℝ) := (1 + x ^ 2) * (1 - 2 * x - x ^ 2)
    let n := Fintype.card Z - 1
    have hn : 0 < Fintype.card Z := Fintype.card_pos
    have hp (i) (hi : i ∈ U) (x : Fin 3) : 0 < input δ (u i) x :=
      (by norm_num : (0 : ℝ) < 1 / 4).trans_le (input_floor hδ hδ' (hu i hi) x)
    have hD (i) (hi : i ∈ U) : D (u i) ≠ 0 :=
      mul_ne_zero (by positivity) (arc_denominator (hu i hi))
    have hP (i) (hi' : i ∈ U) :
        (∀ j, 0 < treeValue A (input δ (u i)) j) ∧
        inputAverage B (input δ (u i)) *ᵥ treeValue A (input δ (u i)) =
          g i • treeValue A (input δ (u i)) := by
      obtain ⟨r, hr₁, hr₂, hr₃⟩ := hr i hi'
      exact cofactor_product A B _ (hp i hi') hA (hc i hi') (hi i hi') r hr₁ hr₂ _ hr₃
    have hv (i) (hi : i ∈ U) (j : Z) : (v j).eval (u i) = D (u i) ^ n * treeValue A (input δ (u i)) j :=
      treePolynomial_eval A δ _ (by positivity) (arc_denominator (hu i hi)) j
    have hvE (i) (hi : i ∈ U) : E.eval (u i) ≠ 0 := by
      simp only [E, eval_finset_sum, hv i hi, ← Finset.mul_sum]
      exact mul_ne_zero (pow_ne_zero _ (hD i hi))
        (Finset.sum_pos (fun j _ => (hP i hi).1 j) Finset.univ_nonempty).ne'
    have hMv (i) (hi : i ∈ U) (j : Z) :
        ((M *ᵥ v) j).eval (u i) = (D (u i) * g i) * (v j).eval (u i) := by
      have h := congrFun (hP i hi).2 j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      have hM (k : Z) : (M j k).eval (u i) = D (u i) * inputAverage B (input δ (u i)) j k :=
        averagedNumerator_eval B δ (u i) (by positivity) (arc_denominator (hu i hi)) j k
      simp only [Matrix.mulVec, dotProduct, eval_finset_sum, eval_mul, hM, hv i hi]
      simp_rw [show ∀ k : Z, D (u i) * inputAverage B (input δ (u i)) j k *
          (D (u i) ^ n * treeValue A (input δ (u i)) k) =
          (D (u i) ^ n * D (u i)) *
          (inputAverage B (input δ (u i)) j k * treeValue A (input δ (u i)) k) from fun _ => by ring,
        ← Finset.mul_sum, h]
      ring
    have hN (i) (hi : i ∈ U) : N.eval (u i) = (D (u i) * g i) * E.eval (u i) := by
      simp only [N, E, eval_finset_sum, hMv i hi, Finset.mul_sum]
    have hroot (i) (hi : i ∈ U) (j : Z) : (defect j).eval (u i) = 0 := by
      simp only [defect, eval_sub, eval_mul, hMv i hi, hN i hi]
      ring
    by_cases hdef : ∀ j, defect j = 0
    · right
      obtain ⟨i, hi'⟩ := hU
      have hE : E ≠ 0 := by intro hz; exact hvE i hi' (by simp [hz])
      have hv₀ : v ≠ 0 := by intro hz; exact hE (by simp [E, hz])
      have he : E • (M *ᵥ v) = N • v := by
        funext j
        exact sub_eq_zero.mp (hdef j)
      obtain ⟨P, hPdeg, hPE⟩ := eigen_quotient_polynomial M E N hE v hv₀ he 4
        (averagedNumerator_degree B δ)
      have hg (i) (hi : i ∈ U) : P.eval (u i) / D (u i) = g i := by
        apply (div_eq_iff (hD i hi)).mpr
        apply mul_right_cancel₀ (hvE i hi)
        rw [← eval_mul, hPE, hN i hi, mul_comm (g i)]
      let P' := P.map Complex.ofRealHom
      obtain ⟨a₀, a₁, a₂, a₃, a₄, hquartic⟩ :=
        quartic_response P' (natDegree_map_le.trans hPdeg)
      let g' (x : ℂ) :=
        P'.eval x / ((1 + x ^ 2) * (1 - 2 * x - x ^ 2))
      have hweight := treeCoefficient_sum_pos A hA _ (hp i hi') (hc i hi') (hi i hi')
      let v₀ : ℂ := (Real.sqrt 3 : ℝ)
      have hv₃ : v₀ ^ 2 = 3 := by
        dsimp [v₀]
        exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      have hpair (z : ℂ) (hz : z ^ 2 = -1) : g' (crossing z v₀) = g' (crossing z (-v₀)) := by
        let value (p : Fin 3 → ℂ) :=
          (∑ j, ∑ k, complexAverage B p j k * treeValueComplex A p k) / ∑ j, treeValueComplex A p j
        have herr (v' : ℂ) (hv' : v' ^ 2 = 3) :
            g' (crossing z v') = value (input (δ : ℂ) (crossing z v')) := by
          obtain ⟨hf, hj, _, _, _⟩ := inverse_crossing z v' hz hv'
          let x := crossing z v'
          let p := input (δ : ℂ) x
          let Dc := (1 + x ^ 2) * (1 - 2 * x - x ^ 2)
          have hDc : Dc ≠ 0 := mul_ne_zero hf hj
          have hdenom := tree_denominator_nonzero A hA p (show 0 ≤ 96 * δ by positivity)
            (crossed_input_distance δ hδ z v' hz hv') hsmall hweight
          have hEv : E.eval₂ Complex.ofRealHom x = Dc ^ n * ∑ j, treeValueComplex A p j := by
            simp only [E, v, eval₂_finset_sum, treePolynomial_eval₂ A δ x hf hj, ← Finset.mul_sum, Dc, p, n]
          have hNv : N.eval₂ Complex.ofRealHom x =
              (Dc * Dc ^ n) * ∑ j, ∑ k, complexAverage B p j k * treeValueComplex A p k := by
            have hM (j k : Z) : (M j k).eval₂ Complex.ofRealHom x = Dc * complexAverage B p j k :=
              averagedNumerator_eval₂ B δ x hf hj j k
            have hV (k : Z) : (v k).eval₂ Complex.ofRealHom x = Dc ^ n * treeValueComplex A p k :=
              treePolynomial_eval₂ A δ x hf hj k
            simp only [N, Matrix.mulVec, dotProduct, eval₂_finset_sum, eval₂_mul, hM, hV]
            simp_rw [mul_mul_mul_comm Dc, ← Finset.mul_sum]
          have heq := congrArg (Polynomial.eval₂ Complex.ofRealHom x) hPE
          rw [eval₂_mul, hEv, hNv] at heq
          change P'.eval x / Dc = _
          rw [eval_map]
          change P.eval₂ Complex.ofRealHom x / Dc = value p
          have hnz : Dc ^ n ≠ 0 := pow_ne_zero _ hDc
          apply (div_eq_div_iff hDc hdenom).mpr
          apply mul_right_cancel₀ hnz
          simpa only [value, mul_assoc, mul_left_comm, mul_comm] using heq
        rw [herr v₀ hv₃, herr (-v₀) (by simpa using hv₃),
          crossed_inputs δ z v₀ hz hv₃, crossed_inputs δ z (-v₀) hz (by simpa using hv₃)]
      obtain ⟨h₄, h₃⟩ := affine_coefficients_of_crossings a₀ a₁ a₂ a₃ a₄ g' hquartic v₀ hv₃
        (hpair Complex.I Complex.I_sq) (hpair (-Complex.I) (by simp))
      refine ⟨a₀.re, a₁.re, -a₂.re, fun i hi' => ?_⟩
      have hf : (1 : ℂ) + ((u i : ℝ) : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show 1 + u i ^ 2 ≠ 0 by positivity)
      have hj : (1 : ℂ) - 2 * ((u i : ℝ) : ℂ) - ((u i : ℝ) : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast arc_denominator (hu i hi')
      have hw : w (((u i : ℝ) : ℂ)) ≠ 0 := div_ne_zero hj hf
      have h := hquartic ((u i : ℝ) : ℂ) hf hj
      rw [h₄, h₃, zero_mul, zero_div, add_zero] at h
      have hlin : P'.eval ((u i : ℝ) : ℂ) /
          ((1 + ((u i : ℝ) : ℂ) ^ 2) * (1 - 2 * ((u i : ℝ) : ℂ) - ((u i : ℝ) : ℂ) ^ 2)) =
            a₀ + a₁ * t (((u i : ℝ) : ℂ)) - a₂ * c (((u i : ℝ) : ℂ)) := by
        rw [h, control_eq_three _ hf hw]
        field_simp
        ring
      have hval : P'.eval ((u i : ℝ) : ℂ) /
          ((1 + ((u i : ℝ) : ℂ) ^ 2) * (1 - 2 * ((u i : ℝ) : ℂ) - ((u i : ℝ) : ℂ) ^ 2)) =
            (g i : ℂ) := by
        rw [show P'.eval ((u i : ℝ) : ℂ) = ((P.eval (u i) : ℝ) : ℂ) by
          dsimp only [P']
          rw [eval_map]
          exact eval₂_hom Complex.ofRealHom (u i)]
        exact_mod_cast hg i hi'
      rw [hval] at hlin
      have heq := congrArg Complex.re hlin
      have ht : t (((u i : ℝ) : ℂ)) = ((t (u i) : ℝ) : ℂ) := by simp [t]
      have hctrl : c (((u i : ℝ) : ℂ)) = ((c (u i) : ℝ) : ℂ) := by simp [c, t, w]
      rw [ht, hctrl] at heq
      simpa [Complex.add_re, Complex.sub_re, Complex.mul_re, sub_eq_add_neg] using heq
    · left
      obtain ⟨j, hj⟩ := not_forall.mp hdef
      have hv' (j : Z) : (v j).natDegree ≤ 4 * n := treePolynomial_degree A δ j
      have hE' : E.natDegree ≤ 4 * n := natDegree_sum_le_of_forall_le _ _ (fun j _ => hv' j)
      have hMv' (j : Z) : ((M *ᵥ v) j).natDegree ≤ 4 + 4 * n := by
        apply natDegree_sum_le_of_forall_le
        intro k _
        exact natDegree_mul_le.trans (Nat.add_le_add (averagedNumerator_degree B δ j k) (hv' k))
      have hN' : N.natDegree ≤ 4 + 4 * n := natDegree_sum_le_of_forall_le _ _ (fun j _ => hMv' j)
      have hdeg : (defect j).natDegree ≤ 8 * Fintype.card Z - 4 := by
        apply (natDegree_sub_le_of_le
          (natDegree_mul_le.trans (Nat.add_le_add hE' (hMv' j)))
          (natDegree_mul_le.trans (Nat.add_le_add hN' (hv' j)))).trans
        dsimp [n]
        omega
      have hroots : (U.image u).val ⊆ (defect j).roots := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
        exact (mem_roots hj).mpr (hroot i hi j)
      rw [← Finset.card_image_of_injOn huinj]
      exact (card_le_degree_of_subset_roots hroots).trans hdeg
  · left
    simp [Finset.not_nonempty_iff_eq_empty.mp hU]

#print axioms irreducible_class_dichotomy

end Release010.Approximate
