import CatalystSize.TwoThirds.Close
import CatalystSize.TwoThirds.Table
import CatalystSize.ApproximateTrees
import CatalystSize.ApproximateAlgebra
import CatalystSize.SharpClass

/-! # Class reduction for the two-angle table

On an active closed class the tree (cofactor) polynomials in the cleared inputs give a
polynomial stationary column. Either a cleared product defect is a nonzero polynomial,
bounding the number of nodes by `8n-4`, or the class is *continuing*: both outcomes have
polynomial eigenvalues. -/

open Polynomial Matrix Finset
open scoped Matrix

noncomputable section
namespace Release010.TwoThirds

open Approximate (treeCoefficient treeValue treeCoefficient_nonneg treeValue_cofactor
  eigen_quotient_polynomial)

section Generic

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Tree polynomials in arbitrary input polynomials. -/
def treePoly (A : Fin 3 → Matrix Z Z ℝ) (P : Fin 3 → ℝ[X]) (r : Z) : ℝ[X] :=
  ∑ f : Z → Z × Fin 3, C (treeCoefficient A r f) * ∏ j ∈ Finset.univ.erase r, P (f j).2

theorem treePoly_degree (A : Fin 3 → Matrix Z Z ℝ) (P : Fin 3 → ℝ[X])
    (hP : ∀ x, (P x).natDegree ≤ 4) (r : Z) :
    (treePoly A P r).natDegree ≤ 4 * (Fintype.card Z - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro f _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have h := Finset.sum_le_sum (s := Finset.univ.erase r) (fun j _ => hP (f j).2)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r), mul_comm] using h

theorem treePoly_eval (A : Fin 3 → Matrix Z Z ℝ) (P : Fin 3 → ℝ[X]) (t : ℝ) (r : Z) :
    (treePoly A P r).eval t = treeValue A (fun x => (P x).eval t) r := by
  simp [treePoly, treeValue, eval_finset_sum, eval_prod]

theorem treeValue_smul (A : Fin 3 → Matrix Z Z ℝ) (c : ℝ) (p : Fin 3 → ℝ) (r : Z) :
    treeValue A (fun x => c * p x) r = c ^ (Fintype.card Z - 1) * treeValue A p r := by
  simp only [treeValue, Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- A positive tree value at one positive input stays positive at every positive input. -/
theorem treeValue_pos_of_pos (A : Fin 3 → Matrix Z Z ℝ) (hA : ∀ x j k, 0 ≤ A x j k)
    (p p' : Fin 3 → ℝ) (hp : ∀ x, 0 < p x) (hp' : ∀ x, 0 < p' x) (r : Z)
    (h : 0 < treeValue A p r) : 0 < treeValue A p' r := by
  unfold treeValue at h ⊢
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  have hc : 0 < treeCoefficient A r f := by
    refine lt_of_le_of_ne (treeCoefficient_nonneg A hA r f) (fun h0 => hf ?_)
    rw [← h0, zero_mul]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun f => treeCoefficient A r f *
    ∏ j ∈ Finset.univ.erase r, p' (f j).2) (fun f _ => mul_nonneg (treeCoefficient_nonneg A hA r f)
      (Finset.prod_nonneg fun j _ => (hp' _).le)) (Finset.mem_univ f))
  exact mul_pos hc (Finset.prod_pos fun j _ => hp' _)

/-- Copy of the (private) cofactor product lemma of `SharpClass`. -/
theorem cofactor_product' [Nonempty Z] (A B : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℝ)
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

/-- The first nonzero Taylor coefficient of a polynomial common eigenvector is a common
eigenvector of the evaluated matrices, at every complex point. -/
theorem common_eigvec_at {Y : Type*} (V : Y → Matrix Z Z ℂ[X]) (Q : Y → ℂ[X])
    (v : Z → ℂ[X]) (hv : v ≠ 0) (h : ∀ y, V y *ᵥ v = Q y • v) (z : ℂ) :
    ∃ w : Z → ℂ, w ≠ 0 ∧ ∀ y j, ∑ k, (V y j k).eval z * w k = (Q y).eval z * w j := by
  classical
  have hex : ∃ k, ¬ ∀ j, (X - C z) ^ (k + 1) ∣ v j := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    refine ⟨(v j₀).natDegree, fun hall => ?_⟩
    have hd := natDegree_le_of_dvd (hall j₀) hj₀
    rw [natDegree_pow, natDegree_X_sub_C] at hd
    omega
  let k₀ := Nat.find hex
  have hdiv : ∀ j, (X - C z) ^ k₀ ∣ v j := by
    intro j
    by_cases h0 : k₀ = 0
    · rw [h0, pow_zero]; exact one_dvd _
    · have hmin := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
      push_neg at hmin
      have := hmin j
      rwa [show k₀ - 1 + 1 = k₀ by omega] at this
  choose u hu using hdiv
  obtain ⟨j₁, hj₁⟩ := not_forall.mp (Nat.find_spec hex)
  have hu₁ : (u j₁).eval z ≠ 0 := by
    intro hz
    apply hj₁
    have hd : X - C z ∣ u j₁ := dvd_iff_isRoot.mpr hz
    rw [hu j₁, pow_succ]
    exact mul_dvd_mul_left _ hd
  have hne : (X - C z) ^ k₀ ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero z)
  have hvu : v = (X - C z) ^ k₀ • u := by funext j; simp [hu j]
  have hu_eig (y : Y) : V y *ᵥ u = Q y • u := by
    have h1 := h y
    rw [hvu, Matrix.mulVec_smul, smul_comm] at h1
    exact smul_right_injective (Z → ℂ[X]) hne h1
  refine ⟨fun j => (u j).eval z, fun h0 => hu₁ (congrFun h0 j₁), fun y j => ?_⟩
  have := congrArg (Polynomial.eval z) (congrFun (hu_eig y) j)
  simpa [Matrix.mulVec, dotProduct, eval_finset_sum] using this

end Generic

section Table

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The cleared pencil `Σ_x P_x B_{y,x}`. -/
def VP (m : ℕ) (B : Fin 2 → Fin 3 → Matrix Z Z ℝ) (y : Fin 2) : Matrix Z Z ℝ[X] :=
  fun j k => ∑ x, Pin m x * C (B y x j k)

theorem VP_degree (m : ℕ) (B : Fin 2 → Fin 3 → Matrix Z Z ℝ) (y : Fin 2) (j k : Z) :
    (VP m B y j k).natDegree ≤ 4 := by
  apply natDegree_sum_le_of_forall_le
  intro x _
  exact (natDegree_mul_C_le _ _).trans (Pin_natDegree m x)

theorem Bp_node_pos {m : ℕ} (hm : 2 ^ 128 ≤ m) {t : ℝ} (ht : |t| ≤ uu m) : 0 < (Bp m).eval t := by
  rw [Bp_eval]
  have h0 := ell_ge_half hm 0 ht
  have h1 := ell_ge_half hm 1 ht
  have : 0 < 1 + t ^ 2 := by positivity
  have : 0 < 1 - YY m 0 * t := by linarith
  have : 0 < 1 - YY m 1 * t := by linarith
  positivity

theorem ell_ne_of_Bp {m : ℕ} {t : ℝ} (h : (Bp m).eval t ≠ 0) (y : Fin 2) :
    1 - YY m y * t ≠ 0 := by
  rw [Bp_eval] at h
  fin_cases y
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  · exact right_ne_zero_of_mul h

/-- Input averages of a family of branch matrices are entrywise weighted sums. -/
theorem inputAverage_apply' (A : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℝ) (j k : Z) :
    inputAverage A p j k = ∑ x, p x * A x j k := by
  simp [inputAverage, Matrix.sum_apply, Matrix.smul_apply]

theorem class_bound {m : ℕ} (hm : 2 ^ 128 ≤ m) [Nonempty Z]
    (B : Fin 2 → Fin 3 → Matrix Z Z ℝ) (hB : ∀ y x j k, 0 ≤ B y x j k)
    (hcol : ∀ x k, ∑ y, ∑ j, B y x j k = 1) (hn : Fintype.card Z ≤ m)
    (U : Finset (Fin (8 * m))) (qa : Fin (8 * m) → Fin 2 → ℝ) (hqa : ∀ i, ∑ y, qa i y = 1)
    (herr : ∀ i ∈ U, |qa i 0 - tabQ m i 0| ≤ dlt m)
    (hr : ∀ i ∈ U, ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      inputAverage (fun x => ∑ y, B y x) (tabP m i) *ᵥ r = r ∧
      ∀ y, inputAverage (B y) (tabP m i) *ᵥ r = qa i y • r)
    (hirr : ∀ i ∈ U, ∀ j k, Relation.ReflTransGen
      (fun j k => 0 < inputAverage (fun x => ∑ y, B y x) (tabP m i) k j) j k) :
    U.card ≤ 8 * Fintype.card Z - 4 := by
  classical
  set A : Fin 3 → Matrix Z Z ℝ := fun x => ∑ y, B y x with hAdef
  set n := Fintype.card Z with hndef
  have hn1 : 1 ≤ n := Fintype.card_pos
  by_cases hU4 : U.card ≤ 4
  · omega
  push_neg at hU4
  obtain ⟨i₀, hi₀⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have hA (x : Fin 3) (j k : Z) : 0 ≤ A x j k := by
    simp only [hAdef, Matrix.sum_apply]
    exact Finset.sum_nonneg fun y _ => hB y x j k
  obtain ⟨hP, hQ⟩ := tab_positive hm
  -- node data
  have hnode (i : Fin (8 * m)) : |node m i| ≤ uu m := by
    have ⟨h1, h2⟩ := node_bounds hm i
    have hu := uu_pos hm
    rw [abs_of_pos (by linarith)]; linarith
  let cN (i : Fin (8 * m)) : ℝ := (Bp m).eval (node m i) * SS m (node m i)
  have hcN (i : Fin (8 * m)) : 0 < cN i := by
    have ⟨h1, h2⟩ := node_bounds hm i
    have hu := uu_pos hm
    exact mul_pos (Bp_node_pos hm (hnode i)) (by linarith [(SS_bounds hm (by linarith) h2).1])
  have hPin (i : Fin (8 * m)) (x : Fin 3) : (Pin m x).eval (node m i) = cN i * tabP m i x := by
    have ⟨h1, h2⟩ := node_bounds hm i
    have hu := uu_pos hm
    have hS := (SS_bounds hm (by linarith) h2).1
    rw [Pin_eval m _ (ell_ne hm 0 (hnode i)) (ell_ne hm 1 (hnode i))]
    simp only [cN, tabP, pRow]
    field_simp
  have hcolA (i : Fin (8 * m)) (k : Z) : ∑ j, inputAverage A (tabP m i) j k = 1 := by
    simp only [inputAverage_apply']
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hAdef, Matrix.sum_apply]
    have (x : Fin 3) : ∑ j, ∑ y, B y x j k = 1 := by rw [Finset.sum_comm]; exact hcol x k
    simp only [this, mul_one, hP.2 i]
  -- tree values at nodes
  have htv (i : Fin (8 * m)) (hi : i ∈ U) :
      (∀ j, 0 < treeValue A (tabP m i) j) ∧ ∀ y,
        inputAverage (B y) (tabP m i) *ᵥ treeValue A (tabP m i) =
          qa i y • treeValue A (tabP m i) := by
    obtain ⟨r, hr0, hr1, hr2⟩ := hr i hi
    refine ⟨(cofactor_product' A (B 0) (tabP m i) (hP.1 i) hA (hcolA i) (hirr i hi) r hr0 hr1
      (qa i 0) (hr2 0)).1, fun y => ?_⟩
    exact (cofactor_product' A (B y) (tabP m i) (hP.1 i) hA (hcolA i) (hirr i hi) r hr0 hr1
      (qa i y) (hr2 y)).2
  let v : Z → ℝ[X] := treePoly A (Pin m)
  let V := VP m B
  let E : ℝ[X] := ∑ j, v j
  let N (y : Fin 2) : ℝ[X] := ∑ j, (V y *ᵥ v) j
  let defect (y : Fin 2) (j : Z) : ℝ[X] := E * (V y *ᵥ v) j - N y * v j
  have hv_eval (i : Fin (8 * m)) (j : Z) :
      (v j).eval (node m i) = cN i ^ (n - 1) * treeValue A (tabP m i) j := by
    simp only [v, treePoly_eval, hPin, treeValue_smul, hndef]
  have hVv_eval (i : Fin (8 * m)) (hi : i ∈ U) (y : Fin 2) (j : Z) :
      ((V y *ᵥ v) j).eval (node m i) = cN i ^ n * (qa i y * treeValue A (tabP m i) j) := by
    have h := congrFun ((htv i hi).2 y) j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, inputAverage_apply'] at h
    simp only [V, VP, Matrix.mulVec, dotProduct, eval_finset_sum, eval_mul, eval_C, hPin, hv_eval]
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hpow : cN i ^ n = cN i ^ (n - 1) * cN i := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    ring
  have hE_eval (i : Fin (8 * m)) :
      E.eval (node m i) = cN i ^ (n - 1) * ∑ j, treeValue A (tabP m i) j := by
    simp only [E, eval_finset_sum, hv_eval, Finset.mul_sum]
  have hN_eval (i : Fin (8 * m)) (hi : i ∈ U) (y : Fin 2) :
      (N y).eval (node m i) = cN i ^ n * (qa i y * ∑ j, treeValue A (tabP m i) j) := by
    simp only [N, eval_finset_sum, hVv_eval i hi, Finset.mul_sum]
  have hsum_pos (i : Fin (8 * m)) (hi : i ∈ U) : 0 < ∑ j, treeValue A (tabP m i) j :=
    Finset.sum_pos (fun j _ => (htv i hi).1 j) Finset.univ_nonempty
  have hE_ne (i : Fin (8 * m)) (hi : i ∈ U) : E.eval (node m i) ≠ 0 := by
    rw [hE_eval]; exact mul_ne_zero (pow_ne_zero _ (hcN i).ne') (hsum_pos i hi).ne'
  have hdef_root (i : Fin (8 * m)) (hi : i ∈ U) (y : Fin 2) (j : Z) :
      (defect y j).eval (node m i) = 0 := by
    simp only [defect, eval_sub, eval_mul, hE_eval, hN_eval i hi, hVv_eval i hi, hv_eval]
    ring
  have hinj : Set.InjOn (node m) (U : Set (Fin (8 * m))) := by
    intro i _ i' _ h
    have hu := uu_pos hm
    have hmp := m_pos hm
    simp only [node] at h
    have : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by
      have h2 : (uu m / (32 * m)) ≠ 0 := by positivity
      have := mul_right_cancel₀ h2 (add_left_cancel h)
      linarith
    exact Fin.ext (by exact_mod_cast this)
  by_cases hdef : ∀ y j, defect y j = 0
  · have hE : E ≠ 0 := by
      intro h0; apply hE_ne i₀ hi₀; rw [h0, eval_zero]
    have hv0 : v ≠ 0 := by
      intro h0; apply hE; simp only [E, h0, Pi.zero_apply, Finset.sum_const_zero]
    have hQex (y : Fin 2) : ∃ Q : ℝ[X], Q.natDegree ≤ 4 ∧ Q * E = N y := by
      apply eigen_quotient_polynomial (V y) E (N y) hE v hv0 _ 4 (VP_degree m B y)
      funext j
      exact sub_eq_zero.mp (hdef y j)
    choose Q hQdeg hQE using hQex
    have heig (y : Fin 2) : V y *ᵥ v = Q y • v := by
      apply smul_right_injective (Z → ℝ[X]) hE
      funext j
      have h1 := sub_eq_zero.mp (hdef y j)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1, ← hQE y]; ring
    have hQnode (i : Fin (8 * m)) (hi : i ∈ U) (y : Fin 2) :
        (Q y).eval (node m i) = cN i * qa i y := by
      have h := congrArg (Polynomial.eval (node m i)) (hQE y)
      rw [eval_mul, hE_eval, hN_eval i hi] at h
      have hne : cN i ^ (n - 1) * ∑ j, treeValue A (tabP m i) j ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (hcN i).ne') (hsum_pos i hi).ne'
      have hpow : cN i ^ n = cN i ^ (n - 1) * cN i := by
        rw [← pow_succ]; congr 1; omega
      apply mul_right_cancel₀ hne
      rw [h, hpow]; ring
    have hQsum : Q 0 + Q 1 = Fp m := by
      by_contra hne
      have hne' : Q 0 + Q 1 - Fp m ≠ 0 := sub_ne_zero.mpr hne
      have hdeg : (Q 0 + Q 1 - Fp m).natDegree ≤ 4 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (hQdeg 0) (hQdeg 1))) (Fp_natDegree m))
      have hroots : (U.image (node m)).val ⊆ (Q 0 + Q 1 - Fp m).roots := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
        apply (mem_roots hne').mpr
        simp only [IsRoot, eval_sub, eval_add, hQnode i hi]
        rw [Fp_eval m _ (ell_ne hm 0 (hnode i)) (ell_ne hm 1 (hnode i))]
        have := hqa i
        rw [Fin.sum_univ_two] at this
        simp only [cN]
        linear_combination (eval (node m i) (Bp m) * SS m (node m i)) * this
      have := (card_le_degree_of_subset_roots hroots).trans hdeg
      rw [Finset.card_image_of_injOn hinj] at this
      omega
    let Vc (y : Fin 2) : Matrix Z Z ℂ[X] := fun j k => (V y j k).map Complex.ofRealHom
    let vc : Z → ℂ[X] := fun j => (v j).map Complex.ofRealHom
    let Qc (y : Fin 2) : ℂ[X] := (Q y).map Complex.ofRealHom
    have hvc : vc ≠ 0 := by
      intro h0; apply hv0; funext j
      have := congrFun h0 j
      exact (Polynomial.map_eq_zero_iff Complex.ofRealHom.injective).mp this
    have heigc (y : Fin 2) : Vc y *ᵥ vc = Qc y • vc := by
      funext j
      have := congrArg (Polynomial.map Complex.ofRealHom) (congrFun (heig y) j)
      simpa [Vc, vc, Qc, Matrix.mulVec, dotProduct, Polynomial.map_sum, Polynomial.map_mul]
        using this
    let K : ContinuingClass m Z :=
      { B := fun y x j k => B y x j k
        B_nonneg := hB
        col := hcol
        Q := Q
        Q_deg := hQdeg
        Q_sum := hQsum
        cx := by
          intro z
          obtain ⟨w, hw, hweq⟩ := common_eigvec_at Vc Qc vc hvc heigc z
          refine ⟨w, hw, fun y j => ?_⟩
          have h := hweq y j
          simp only [Vc, Qc, V, VP, Polynomial.eval_map, eval₂_finset_sum, eval₂_mul, eval₂_C,
            Complex.ofRealHom_eq_coe] at h
          rw [← h]
          simp only [Finset.sum_mul]
          exact Finset.sum_comm
        far := by
          intro t hBt hraw
          refine ⟨treeValue A (raw m t), fun j => treeValue_pos_of_pos A hA (tabP m i₀) (raw m t)
            (hP.1 i₀) hraw j ((htv i₀ hi₀).1 j), fun y j => ?_⟩
          have hPinT (x : Fin 3) : (Pin m x).eval t = (Bp m).eval t * raw m t x :=
            Pin_eval m t (ell_ne_of_Bp hBt 0) (ell_ne_of_Bp hBt 1) x
          have hvT (k : Z) : (v k).eval t =
              (Bp m).eval t ^ (n - 1) * treeValue A (raw m t) k := by
            simp only [v, treePoly_eval, hPinT, treeValue_smul, hndef]
          have h := congrArg (Polynomial.eval t) (congrFun (heig y) j)
          simp only [Matrix.mulVec, dotProduct, eval_finset_sum, eval_mul, Pi.smul_apply,
            smul_eq_mul, V, VP, eval_C, hPinT, hvT] at h
          set b := (Bp m).eval t
          set r := treeValue A (raw m t)
          have h3 : ∑ k, (∑ x, b * raw m t x * B y x j k) * (b ^ (n - 1) * r k) =
              b ^ (n - 1) * b * ∑ x, ∑ k, raw m t x * B y x j k * r k := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
          rw [div_mul_eq_mul_div, eq_div_iff hBt]
          apply mul_left_cancel₀ (pow_ne_zero (n - 1) hBt)
          linear_combination h - h3 }
    have herrK (i : Fin (8 * m)) (hi : i ∈ U) : |K.err (node m i)| ≤ 3 * dlt m := by
      have ⟨h1, h2⟩ := node_bounds hm i
      have hu := uu_pos hm
      have hS := SS_bounds hm (by linarith) h2
      have hBn := Bp_node_pos hm (hnode i)
      show |(Q 0).eval (node m i) / (Bp m).eval (node m i) - rawOut m (node m i) 0| ≤ _
      have hSne : SS m (node m i) ≠ 0 := by linarith
      have hro : rawOut m (node m i) 0 = SS m (node m i) * tabQ m i 0 := by
        simp only [tabQ, qRow]; field_simp
      rw [hQnode i hi 0, hro]
      simp only [cN]
      rw [show (Bp m).eval (node m i) * SS m (node m i) * qa i 0 / (Bp m).eval (node m i) -
          SS m (node m i) * tabQ m i 0 = SS m (node m i) * (qa i 0 - tabQ m i 0) by
            field_simp]
      rw [abs_mul, abs_of_pos (by linarith)]
      have := herr i hi
      have hd := dlt_pos hm
      nlinarith [abs_nonneg (qa i 0 - tabQ m i 0)]
    have hmono : StrictMono (node m) := by
      intro i i' h
      have hu := uu_pos hm
      have hmp := m_pos hm
      simp only [node]
      have : ((i : ℕ) : ℝ) < ((i' : ℕ) : ℝ) := by exact_mod_cast h
      have hq : 0 < uu m / (32 * m) := by positivity
      nlinarith
    have hgap (i i' : Fin (8 * m)) (hi : i ∈ U) (hi' : i' ∈ U) (hlt : i < i') :
        node m i' - node m i < n * uu m / (1024 * m) :=
      continuing_close hm hn K (node_bounds hm i).1 (hmono hlt) (node_bounds hm i').2
        (herrK i hi) (herrK i' hi')
    let i₁ := U.min' ⟨i₀, hi₀⟩
    have hi₁ : i₁ ∈ U := Finset.min'_mem _ _
    have hsub : U.image (fun i : Fin (8 * m) => (i : ℕ)) ⊆ Finset.Ico (i₁ : ℕ) (i₁ + n) := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hle : i₁ ≤ i := Finset.min'_le U i hi
      rw [Finset.mem_Ico]
      refine ⟨hle, ?_⟩
      rcases eq_or_lt_of_le hle with h | h
      · rw [← h]; omega
      · have hg := hgap i₁ i hi₁ hi h
        have hu := uu_pos hm
        have hmp := m_pos hm
        have hdiff : node m i - node m i₁ = (((i : ℕ) : ℝ) - ((i₁ : ℕ) : ℝ)) * (uu m / (32 * m)) := by
          simp only [node]; ring
        by_contra hcon
        push_neg at hcon
        have hc : ((i₁ : ℕ) : ℝ) + n ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hcon
        have hq : 0 < uu m / (32 * m) := by positivity
        have h5 : (n : ℝ) * (uu m / (32 * m)) ≤
            (((i : ℕ) : ℝ) - ((i₁ : ℕ) : ℝ)) * (uu m / (32 * m)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq.le
        have h6 : (n : ℝ) * uu m / (1024 * m) = (n * (uu m / (32 * m))) / 32 := by
          field_simp; ring
        have h7 : 0 ≤ (n : ℝ) * (uu m / (32 * m)) := by positivity
        linarith
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at hcard
    omega
  · push_neg at hdef
    obtain ⟨y, j, hj⟩ := hdef
    have hdeg : (defect y j).natDegree ≤ 8 * n - 4 := by
      have hel := Sharp.product_defect_degree 4 v (V y)
        (fun j => treePoly_degree A (Pin m) (Pin_natDegree m) j) (VP_degree m B y) j
      change (defect y j).natDegree ≤ _ at hel
      exact hel.trans (by omega)
    have hroots : (U.image (node m)).val ⊆ (defect y j).roots := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact (mem_roots hj).mpr (hdef_root i hi y j)
    rw [← Finset.card_image_of_injOn hinj]
    exact (card_le_degree_of_subset_roots hroots).trans hdeg

end Table

end Release010.TwoThirds
