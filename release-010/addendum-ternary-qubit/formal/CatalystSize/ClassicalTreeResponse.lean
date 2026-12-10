import CatalystSize.StationaryCofactors
import CatalystSize.StationaryTaylor
import CatalystSize.TernaryGrid

/-! # From positive stationary polynomials to the ternary lower bound

Products are padded with constant factors of one, so a single finite index type represents
every polynomial in the three physical probabilities of total degree at most `m`.
-/

noncomputable section
open scoped Topology Matrix
namespace Release010.Ternary

abbrev PhysicalWord (m : ℕ) := Fin m → Option (Fin 3)

def wordValue {m : ℕ} (w : PhysicalWord m) (p : Row) : ℝ := ∏ i, (w i).elim 1 p

def wordPolynomial {m : ℕ} (a : PhysicalWord m → ℝ) (p : Row) : ℝ := ∑ w, a w * wordValue w p

private theorem wordPolynomial_smooth {m : ℕ} (a : PhysicalWord m → ℝ) (p : Row) :
    ContDiffAt ℝ 3 (wordPolynomial a) p := by
  unfold wordPolynomial wordValue
  apply ContDiffAt.sum
  intro w _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  cases w i with
  | none => exact (contDiffAt_const : ContDiffAt ℝ 3 (fun _ : Row => (1 : ℝ)) p)
  | some k => exact (by fun_prop : ContDiffAt ℝ 3 (fun r : Row => r k) p)

private theorem wordPolynomial_nonneg {m : ℕ} (a : PhysicalWord m → ℝ) (p : Row)
    (ha : ∀ w, 0 ≤ a w) (hp : ∀ i, 0 < p i) : 0 ≤ wordPolynomial a p := by
  apply Finset.sum_nonneg
  intro w _
  apply mul_nonneg (ha w)
  apply Finset.prod_nonneg
  intro i _
  cases h : w i with
  | none => simp [h]
  | some k => simpa [h] using (hp k).le

private theorem wordPolynomial_pos {m : ℕ} (a : PhysicalWord m → ℝ) (p : Row)
    (ha : ∀ w, 0 ≤ a w) (hpos : ∃ w, 0 < a w) (hp : ∀ i, 0 < p i) : 0 < wordPolynomial a p := by
  have h (w : PhysicalWord m) : 0 < wordValue w p := by
    apply Finset.prod_pos
    intro i _
    cases hh : w i with
    | none => simp [hh]
    | some k => simpa [hh] using hp k
  obtain ⟨u, hu⟩ := hpos
  exact (mul_pos hu (h u)).trans_le (Finset.single_le_sum
    (f := fun w => a w * wordValue w p) (fun w _ => mul_nonneg (ha w) (h w).le) (Finset.mem_univ u))

private theorem line_bounds {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 216)
    (ht : t ∈ Set.Icc 0 1) (i : Fin 3) : |direction t i| ≤ 33 ∧ 1 / 6 ≤ input z t i := by
  have hD : 0 < 1 + t ^ 2 := by positivity
  have hc : 0 ≤ control t := by unfold control; positivity
  have hc' : control t ≤ 1 := by
    unfold control
    rw [div_le_iff₀ hD]
    linarith [pow_le_one₀ ht.1 ht.2 (n := 4), sq_nonneg t]
  have hb : |direction t i| ≤ 33 := by
    rw [abs_le]
    have h0 := ht.1
    have h1 := ht.2
    fin_cases i <;> simp [direction] <;> constructor <;> linarith
  exact ⟨hb, by unfold input; linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hz]⟩

private theorem wordPolynomial_line_bound {m : ℕ} (a : PhysicalWord m → ℝ)
    (ha : ∀ w, 0 ≤ a w) {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 216)
    (ht : t ∈ Set.Icc 0 1) (j : ℕ) :
    |iteratedDeriv j (fun s : ℝ => wordPolynomial a (input s t)) z| ≤
      (198 * (m : ℝ)) ^ j * wordPolynomial a (input z t) := by
  apply derivative_bound_of_positive_sum _ _ _ _ _ _ (fun w _ => ha w)
  · intro w _
    unfold wordValue
    apply contDiffAt_prod
    intro i _
    cases h : w i <;> simp only [h, Option.elim, input] <;> fun_prop
  · intro w _
    let A (i : Fin m) : ℝ := (w i).elim 1 (fun _ => 1 / 3)
    let B (i : Fin m) : ℝ := (w i).elim 0 (direction t)
    have he (s : ℝ) (i : Fin m) : A i + B i * s = (w i).elim 1 (input s t) := by
      cases h : w i <;> simp [A, B, input, h, mul_comm]
    have hval (i : Fin m) : 0 ≤ A i + B i * z := by
      rw [he]
      cases h : w i with
      | none => simp [h]
      | some k => exact (show (0 : ℝ) ≤ 1 / 6 by norm_num).trans (line_bounds hz hz' ht k).2
    have hrel (i : Fin m) : |B i| ≤ 198 * (A i + B i * z) := by
      rw [he]
      cases h : w i with
      | none => norm_num [B, h]
      | some k =>
        obtain ⟨ha, hb⟩ := line_bounds hz hz' ht k
        simp only [B, h, Option.elim]
        linarith
    have hh := affine_product_derivative_bound (Finset.univ : Finset (Fin m)) A B z 198
      (by norm_num) (fun i _ => hval i) (fun i _ => hrel i) j
    simpa [wordValue, he, mul_comm (m : ℝ) 198] using hh

/-- Complementary positive stationary numerators provide a uniform quadratic fit with
the constant from Addendum Theorem 1. The words may pad genuine monomials by ones. -/
theorem positive_quotient_quadratic {m : ℕ} (a b : PhysicalWord m → ℝ)
    (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (hpos : ∃ w, 0 < a w + b w)
    {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 216) :
    ∃ A B C D E F : ℝ, ∀ t ∈ S,
      |wordPolynomial a (input δ t) / wordPolynomial (a + b) (input δ t) -
        quadratic A B C D E F t| ≤ (26 / 6) * (198 * (m : ℝ)) ^ 3 * δ ^ 3 := by
  let g (p : Row) := wordPolynomial a p / wordPolynomial (a + b) p
  have hd (p : Row) (hp : ∀ i, 0 < p i) : 0 < wordPolynomial (a + b) p :=
    wordPolynomial_pos _ p (fun w => add_nonneg (ha w) (hb w)) hpos hp
  have hsum (p : Row) : wordPolynomial (a + b) p = wordPolynomial a p + wordPolynomial b p := by
    simp [wordPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hgc (p : Row) (hp : ∀ i, 0 < p i) : ContDiffAt ℝ 3 g p :=
    (wordPolynomial_smooth a p).div (wordPolynomial_smooth (a + b) p) (hd p hp).ne'
  have hline (t : ℝ) : (fun z : ℝ => input z t) = fun z => uniformRow + z • direction t := rfl
  have hsm (t z : ℝ) : ContDiffAt ℝ 3 (fun s : ℝ => input s t) z := by rw [hline]; fun_prop
  have hfloor (t : ℝ) (ht : t ∈ S) (z : ℝ) (hz : z ∈ Set.Icc 0 δ) (i : Fin 3) : 0 < input z t i :=
    (show (0 : ℝ) < 1 / 6 by norm_num).trans_le (line_bounds hz.1 (hz.2.trans hδmax) (hS ht) i).2
  obtain ⟨A, B, C, D, E, F, h⟩ := common_quadratic_of_third_bound
    (g := g) (K := 26 * (198 * (m : ℝ)) ^ 3) hδ (hgc uniformRow (fun _ => by norm_num [uniformRow]))
    (fun t ht z hz => hgc _ (hfloor t ht z hz)) (by
      intro t ht z hz
      have hzc := Set.Ioo_subset_Icc_self hz
      have hp := hfloor t ht z hzc
      let N (s : ℝ) := wordPolynomial a (input s t)
      let Q (s : ℝ) := wordPolynomial (a + b) (input s t)
      let G (s : ℝ) := g (input s t)
      have hq : 0 < Q z := hd _ hp
      have hratio : |G z| ≤ 1 := by
        change |wordPolynomial a (input z t) / Q z| ≤ 1
        rw [abs_of_nonneg (div_nonneg (wordPolynomial_nonneg a _ ha hp) hq.le), div_le_iff₀ hq,
          one_mul, show Q z = _ from hsum _]
        exact le_add_of_nonneg_right (wordPolynomial_nonneg b _ hb hp)
      have hmul : N =ᶠ[𝓝 z] fun s => G s * Q s := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with s hs
        change N s = N s / Q s * Q s
        rw [div_mul_cancel₀ _ (hd _ (hfloor t ht s (Set.Ioo_subset_Icc_self hs))).ne']
      have hNQ (j : ℕ) : |iteratedDeriv j N z| ≤ (198 * (m : ℝ)) ^ j * Q z :=
        (wordPolynomial_line_bound a ha hzc.1 (hzc.2.trans hδmax) (hS ht) j).trans (by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (div_le_iff₀ hq).mp ((le_abs_self (G z)).trans hratio) |>.trans_eq (one_mul _))
      have hGs : ContDiffAt ℝ 3 G z := by
        change ContDiffAt ℝ 3 (g ∘ fun s : ℝ => input s t) z
        exact (hgc (input z t) hp).comp z (hsm t z)
      have hQs : ContDiffAt ℝ 3 Q z := by
        change ContDiffAt ℝ 3 (wordPolynomial (a + b) ∘ fun s : ℝ => input s t) z
        exact (wordPolynomial_smooth (a + b) (input z t)).comp z (hsm t z)
      exact (quotient_derivative_bounds hq hratio hGs hQs hmul (fun j _ => hNQ j)
        (fun j _ => wordPolynomial_line_bound (a + b) (fun w => add_nonneg (ha w) (hb w)) hzc.1
          (hzc.2.trans hδmax) (hS ht) j)).2.2)
  exact ⟨A, B, C, D, E, F, fun t ht => (h t ht).trans (by ring_nf; exact le_rfl)⟩

/-- The part of the stationary tree formula needed for the theorem. On a common active
class each output numerator has nonnegative coefficients and degree at most `m`.
Their sum is the stationary denominator after homogenizing on the simplex. -/
def ClassPolynomialResponse : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (δ : ℚ), 0 < δ → δ ≤ 1 / 216 → ∀ n : ℕ, n ≤ m →
    ∀ (W : ClassicalWitness (Fin n)
      (fun i x => (gridInput (8 * m + 1) δ i x : ℝ))
      (fun i y => (gridOutput (8 * m + 1) δ i y : ℝ)))
      (C : Finset (Fin n)) (U : Finset (Fin (8 * m + 1))),
      C.Nonempty → W.ClosedClass C → 9 ≤ U.card →
      (∀ i ∈ U, ∀ j ∈ C, 0 < W.state i j) →
      ∃ a b : PhysicalWord m → ℝ, (∀ w, 0 ≤ a w) ∧ (∀ w, 0 ≤ b w) ∧
        (∃ w, 0 < a w + b w) ∧ ∀ i ∈ U,
        (gridOutput (8 * m + 1) δ i 0 : ℝ) =
          wordPolynomial a (input (δ : ℝ) (gridNode (8 * m + 1) i : ℝ)) /
          wordPolynomial (a + b) (input (δ : ℝ) (gridNode (8 * m + 1) i : ℝ))

private def paddedWord {Z : Type*} {m : ℕ} (e : Z ↪ Fin m) (f : Z → Fin 3) :
    PhysicalWord m :=
  Function.extend e (fun j => some (f j)) (fun _ => none)

private theorem wordValue_paddedWord {Z : Type*} [Fintype Z] {m : ℕ}
    (e : Z ↪ Fin m) (f : Z → Fin 3) (p : Row) :
    wordValue (paddedWord e f) p = ∏ j, p (f j) := by
  classical
  unfold wordValue
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)), Finset.prod_map]
  · exact Finset.prod_congr rfl fun j _ => by
      rw [paddedWord, e.injective.extend_apply]
      rfl
  · intro j _ hj
    rw [paddedWord, Function.extend_apply']
    · rfl
    · rintro ⟨k, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)

private def emissionWords {Z : Type*} [Fintype Z] [DecidableEq Z] {m : ℕ}
    (e : Z ↪ Fin m) (A B : Fin 3 → Matrix Z Z ℝ) (w : PhysicalWord m) : ℝ :=
  ∑ k : Z × (Z → Z × Fin 3),
    if paddedWord e (fun j => (k.2 j).2) = w then emissionCoefficient A B k.1 k.2 else 0

private theorem emissionWords_nonneg {Z : Type*} [Fintype Z] [DecidableEq Z] {m : ℕ}
    (e : Z ↪ Fin m) (A B : Fin 3 → Matrix Z Z ℝ)
    (hA : ∀ x j k, 0 ≤ A x j k) (hB : ∀ x j k, 0 ≤ B x j k) (w : PhysicalWord m) :
    0 ≤ emissionWords e A B w := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact emissionCoefficient_nonneg A B hA hB k.1 k.2
  · exact le_rfl

private theorem wordPolynomial_emissionWords {Z : Type*} [Fintype Z] [DecidableEq Z] {m : ℕ}
    (e : Z ↪ Fin m) (A B : Fin 3 → Matrix Z Z ℝ) (p : Row)
    (hc : ∀ k, ∑ j, inputAverage A p j k = 1) :
    wordPolynomial (emissionWords e A B) p =
      ∑ r, ((1 - inputAverage A p).adjugate r r) * (∑ j, inputAverage B p j r) := by
  simp only [wordPolynomial, emissionWords, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, wordValue_paddedWord,
    Fintype.sum_prod_type, emission_cofactor_expansion A B p hc]

private theorem wordPolynomial_add {m : ℕ} (a b : PhysicalWord m → ℝ) (p : Row) :
    wordPolynomial (a + b) p = wordPolynomial a p + wordPolynomial b p := by
  simp [wordPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem emissionWords_response {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {m : ℕ} (e : Z ↪ Fin m) (B : Fin 2 → Fin 3 → Matrix Z Z ℝ) (p : Row) (q : Fin 2 → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∑ y, q y = 1) (hB : ∀ y x j k, 0 ≤ B y x j k)
    (v : Z → ℝ) (hv : ∀ j, 0 < v j)
    (hprod : ∀ y, inputAverage (B y) p *ᵥ v = q y • v)
    (hc : ∀ k, ∑ j, inputAverage (fun x => ∑ y, B y x) p j k = 1)
    (hirred : ∀ j k, Relation.ReflTransGen
      (fun j k => 0 < inputAverage (fun x => ∑ y, B y x) p k j) j k) :
    ∃ D : ℝ, 0 < D ∧ ∀ y,
      wordPolynomial (emissionWords e (fun x => ∑ y, B y x) (B y)) p = q y * D := by
  classical
  let A (x : Fin 3) := ∑ y, B y x
  let T := inputAverage A p
  let u (j : Z) := ((1 : Matrix Z Z ℝ) - T).adjugate j j
  have hA (x : Fin 3) (j k : Z) : 0 ≤ A x j k := by
    simp only [A, Matrix.sum_apply]
    exact Finset.sum_nonneg fun y _ => hB y x j k
  have hT (j k : Z) : 0 ≤ T j k := by
    simp only [T, inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (hA x j k)
  obtain ⟨hstat, hne⟩ := stationary_diagonalCofactors T hT hc hirred
  change T *ᵥ u = u at hstat
  have hu (j : Z) : 0 < u j := by
    have summation := emission_cofactor_expansion A A p hc j
    change u j * (∑ k, T k j) = _ at summation
    rw [hc j, mul_one] at summation
    have hnn : 0 ≤ u j := by
      rw [summation]
      exact Finset.sum_nonneg fun f _ => mul_nonneg (emissionCoefficient_nonneg A A hA hA j f)
        (Finset.prod_nonneg fun k _ => (hp (f k).2).le)
    exact lt_of_le_of_ne hnn (hne j).symm
  have hsum : T = ∑ y, inputAverage (B y) p := by
    simp only [T, inputAverage, A, Finset.smul_sum]
    exact Finset.sum_comm
  have hvstat : T *ᵥ v = v := by
    rw [hsum, Matrix.sum_mulVec]
    simp only [hprod, ← Finset.sum_smul, hq, one_smul]
  let D := ∑ j, u j
  let S := ∑ j, v j
  have hD : 0 < D := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  have hS : 0 < S := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hnorm : D⁻¹ • u = S⁻¹ • v := by
    apply stationary_probability_unique T hT hirred
    · exact fun j => mul_pos (inv_pos.mpr hS) (hv j)
    · rw [Matrix.mulVec_smul, hstat]
    · rw [Matrix.mulVec_smul, hvstat]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show D = ∑ j, u j from rfl,
        inv_mul_cancel₀ hD.ne']
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show S = ∑ j, v j from rfl,
        inv_mul_cancel₀ hS.ne']
  refine ⟨D, hD, fun y => ?_⟩
  have hret : inputAverage (B y) p *ᵥ u = q y • u := by
    apply smul_right_injective (Z → ℝ) (inv_ne_zero hD.ne')
    change D⁻¹ • (inputAverage (B y) p *ᵥ u) = D⁻¹ • (q y • u)
    rw [← Matrix.mulVec_smul, smul_comm (D⁻¹) (q y), hnorm, Matrix.mulVec_smul, hprod, smul_comm]
  rw [wordPolynomial_emissionWords e A (B y) p hc]
  have hr := congrArg (fun v' : Z → ℝ => ∑ j, v' j) hret
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hr
  rw [Finset.sum_comm] at hr
  change (∑ r, u r * (∑ j, inputAverage (B y) p j r)) = q y * D
  simp_rw [Finset.mul_sum, mul_comm (u _)]
  exact hr

/-- Each common active class has complementary nonnegative word polynomials
of degree at most its number of labels. -/
theorem class_polynomial_response : ClassPolynomialResponse := by
  classical
  intro m _ δ hδ hδmax n hn W C U hC hclosed hU hpos
  let p (i : Fin (8 * m + 1)) (x : Fin 3) := (gridInput (8 * m + 1) δ i x : ℝ)
  let q (i : Fin (8 * m + 1)) (y : Fin 2) := (gridOutput (8 * m + 1) δ i y : ℝ)
  obtain ⟨hpQ, hqQ, _⟩ := grid_quantum (8 * m + 1) δ hδ.le hδmax
  have hp : PositiveNormalized p := by
    refine ⟨fun i x => Rat.cast_pos.mpr (hpQ.1 i x), fun i => ?_⟩
    simpa only [p, Rat.cast_sum, Rat.cast_one] using congrArg (fun t : ℚ => (t : ℝ)) (hpQ.2 i)
  have hq : PositiveNormalized q := by
    refine ⟨fun i y => Rat.cast_pos.mpr (hqQ.1 i y), fun i => ?_⟩
    simpa only [q, Rat.cast_sum, Rat.cast_one] using congrArg (fun t : ℚ => (t : ℝ)) (hqQ.2 i)
  letI : Nonempty (↥C) := by
    obtain ⟨j, hj⟩ := hC
    exact ⟨⟨j, hj⟩⟩
  let e : (↥C) ↪ Fin m :=
    ⟨fun j => Fin.castLE hn j.val, fun j k h => Subtype.ext (Fin.castLE_injective _ h)⟩
  let B (y : Fin 2) (x : Fin 3) : Matrix (↥C) (↥C) ℝ :=
    (W.outcome y x).submatrix Subtype.val Subtype.val
  let A (x : Fin 3) := ∑ y, B y x
  have hB (y x j k) : 0 ≤ B y x j k := W.outcome_nonneg y x j k
  have hA (x j k) : 0 ≤ A x j k := by
    simp only [A, Matrix.sum_apply]
    exact Finset.sum_nonneg fun y _ => hB y x j k
  have hnoexit (j) (hj : j ∉ C) (k) (hk : k ∈ C) (y x) : W.outcome y x j k = 0 := by
    exact le_antisymm (le_of_not_gt fun h => hj (hclosed.2 k hk j ⟨y, x, h⟩))
      (W.outcome_nonneg y x j k)
  have havg (i y) (j k : C) : inputAverage (B y) (p i) j k = W.average i y j k := by
    simp only [inputAverage, B, ClassicalWitness.average, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, p]
  have htransition (i) (j k : C) : inputAverage A (p i) j k = W.transition i j k := by
    simp only [inputAverage, A, ClassicalWitness.transition, Matrix.sum_apply, Matrix.smul_apply,
      Finset.smul_sum, ← havg]
    exact Finset.sum_comm
  have hc (i) (k : C) : ∑ j, inputAverage A (p i) j k = 1 := by
    simp_rw [htransition]
    rw [← Finset.sum_subtype C (by simp) (fun j => W.transition i j k), ← W.transition_column_sum hp i k]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp [ClassicalWitness.transition, ClassicalWitness.average, Matrix.sum_apply, hnoexit j hj
      k k.property]
  have hirred (i) (j k : C) :
      Relation.ReflTransGen (fun j k : C => 0 < inputAverage A (p i) k j) j k := by
    have lift {a : Fin n} (h : Relation.ReflTransGen W.Edge j a) :
        ∃ ha : a ∈ C, Relation.ReflTransGen
          (fun j k : C => 0 < inputAverage A (p i) k j) j ⟨a, ha⟩ := by
      induction h with
      | refl => exact ⟨j.property, Relation.ReflTransGen.refl⟩
      | @tail a b _ he ih =>
        obtain ⟨ha, hpath⟩ := ih
        have hb := hclosed.2 a ha b he
        refine ⟨hb, hpath.tail ?_⟩
        rw [htransition]
        exact (W.transition_pos_iff hp i b a).mpr he
    exact (lift (hclosed.1 j j.property k k.property)).choose_spec
  have hreturn (i y) :
      inputAverage (B y) (p i) *ᵥ (fun j : C => W.state i j) =
        q i y • (fun j : C => W.state i j) := by
    ext j
    have h := congrFun (W.return_on_closed hp hq i C hnoexit y) j.val
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, if_pos j.property] at h ⊢
    simp_rw [havg]
    rw [← h, ← Finset.sum_subtype C (by simp) (fun k => W.average i y j k * W.state i k)]
    calc
      _ = ∑ k ∈ C, W.average i y j k * (if k ∈ C then W.state i k else 0) :=
        Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by simp [hk])
  let a := emissionWords e A (B 0)
  let b := emissionWords e A (B 1)
  have ha := emissionWords_nonneg e A (B 0) hA (hB 0)
  have hb := emissionWords_nonneg e A (B 1) hA (hB 1)
  have hresponse (i) (hi : i ∈ U) : ∃ D : ℝ, 0 < D ∧
      wordPolynomial a (p i) = q i 0 * D ∧ wordPolynomial b (p i) = q i 1 * D := by
    obtain ⟨D, hD, he⟩ := emissionWords_response e B (p i) (q i) (hp.1 i) (hq.2 i) hB
      (fun j : C => W.state i j) (fun j => hpos i hi j j.property) (hreturn i) (hc i) (hirred i)
    exact ⟨D, hD, he 0, he 1⟩
  have hdenom (i) (D : ℝ) (ha' : wordPolynomial a (p i) = q i 0 * D)
      (hb' : wordPolynomial b (p i) = q i 1 * D) : wordPolynomial (a + b) (p i) = D := by
    have hqsum := hq.2 i
    rw [Fin.sum_univ_two] at hqsum
    rw [wordPolynomial_add, ha', hb', ← add_mul, hqsum, one_mul]
  refine ⟨a, b, ha, hb, ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    obtain ⟨D, hD, ha', hb'⟩ := hresponse i hi
    by_contra! h
    have hz (w : PhysicalWord m) : (a + b) w = 0 :=
      le_antisymm (h w) (add_nonneg (ha w) (hb w))
    have hzero : wordPolynomial (a + b) (p i) = 0 := by simp [wordPolynomial, hz]
    exact hD.ne' ((hdenom i D ha' hb').symm.trans hzero)
  · obtain ⟨D, hD, ha', hb'⟩ := hresponse i hi
    have hpi : p i = input (δ : ℝ) (gridNode (8 * m + 1) i : ℝ) :=
      funext (grid_cast_input (8 * m + 1) δ i)
    rw [← hpi, ha', hdenom i D ha' hb', mul_div_cancel_right₀ _ hD.ne']

theorem class_taylor_of_polynomial_response (hrep : ClassPolynomialResponse) : ClassTaylorBound := by
  intro m hm
  refine ⟨(26 / 6) * (198 * (m : ℝ)) ^ 3, ?_, ?_⟩
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  · intro δ hδ hδmax n hn W C U hC hclosed hU hpos
    obtain ⟨a, b, ha, hb, hpos', heq⟩ := hrep m hm δ hδ hδmax n hn W C U hC hclosed hU hpos
    let S : Set ℝ := Set.range (fun i : U => (gridNode (8 * m + 1) i : ℝ))
    have hS : S ⊆ Set.Icc 0 1 := by
      rintro _ ⟨i, rfl⟩
      exact grid_bounds (8 * m + 1) i.val
    have hd : 0 < (δ : ℝ) := (Rat.cast_pos (K := ℝ)).mpr hδ
    have hd' : (δ : ℝ) ≤ 1 / 216 := by simpa using (Rat.cast_le (K := ℝ)).mpr hδmax
    obtain ⟨A, B, C, D, E, F, herr⟩ := positive_quotient_quadratic a b ha hb hpos' hS hd hd'
    refine ⟨A, B, C, D, E, F, fun i hi => ?_⟩
    rw [heq i hi]
    exact herr _ ⟨⟨i, hi⟩, rfl⟩

/-- The stationary positive-polynomial representation is sufficient for the whole theorem. -/
theorem unbounded_of_polynomial_response (hrep : ClassPolynomialResponse) : TernaryQubitUnbounded :=
  unbounded_of_class_taylor_bound (class_taylor_of_polynomial_response hrep)

theorem ternary_qubit_unbounded : TernaryQubitUnbounded :=
  unbounded_of_polynomial_response class_polynomial_response

#print axioms class_polynomial_response
#print axioms ternary_qubit_unbounded
#print axioms positive_quotient_quadratic
#print axioms class_taylor_of_polynomial_response
#print axioms unbounded_of_polynomial_response

end Release010.Ternary
