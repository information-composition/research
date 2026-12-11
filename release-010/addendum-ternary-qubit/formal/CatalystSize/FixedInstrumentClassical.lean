import CatalystSize.FixedInstrumentEndpoint

/-! # Classical size bound for the fixed normalized instrument -/

open Polynomial
open scoped Matrix Polynomial
open Finset

noncomputable section
namespace Release010.FixedInstrument

section Block
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

private theorem stationaryPolynomial_properties (T : Fin 3 → Matrix Z Z ℝ)
    (hT : ∀ x j k, 0 ≤ T x j k) {u : ℝ} (hu : (a : ℝ) < u)
    (hc : ∀ k, ∑ j, inputAverage T (input u) j k = 1)
    (hirred : ∀ j k, Relation.ReflTransGen
      (fun j k => 0 < inputAverage T (input u) k j) j k) :
    let r (j : Z) := (stationaryPolynomial T j).eval u
    (∀ j, 0 < r j) ∧ inputAverage T (input u) *ᵥ r = r := by
  intro r
  let M := inputAverage T (input u)
  let c (j : Z) := ((1 : Matrix Z Z ℝ) - M).adjugate j j
  let d0 := rowDenominator.eval u ^ (Fintype.card Z - 1)
  have he : r = d0 • c := funext fun j => eval_stationaryPolynomial T hu j
  have hp := (input_positiveNormalized (fun _ : Unit => u) (fun _ => hu)).1 ()
  have hn (j k : Z) : 0 ≤ M j k := by
    simp only [M, inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hp x).le (hT x j k)
  obtain ⟨hs, hcne⟩ := stationary_diagonalCofactors M hn hc hirred
  have hpos (j : Z) : 0 < c j := by
    have h := emission_cofactor_expansion T T (input u) hc j
    change c j * (∑ k, M k j) = _ at h
    rw [hc j, mul_one] at h
    refine lt_of_le_of_ne ?_ (hcne j).symm
    rw [h]
    exact sum_nonneg fun f _ => mul_nonneg (emissionCoefficient_nonneg T T hT hT j f)
      (prod_nonneg fun k _ => (hp (f k).2).le)
  rw [he]
  constructor
  · exact fun j => mul_pos (pow_pos (rowDenominator_pos hu) _) (hpos j)
  · rw [Matrix.mulVec_smul, hs]

omit [DecidableEq Z] in
private theorem proportional_of_stationary
    (M : Matrix Z Z ℝ) (hM : ∀ j k, 0 ≤ M j k)
    (hirred : ∀ j k, Relation.ReflTransGen (fun j k => 0 < M k j) j k)
    (r s : Z → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, 0 < s j)
    (hMr : M *ᵥ r = r) (hMs : M *ᵥ s = s) :
    ∃ c : ℝ, r = c • s := by
  let R := ∑ j, r j
  let S := ∑ j, s j
  have hR : 0 < R := sum_pos (fun j _ => hr j) univ_nonempty
  have hS : 0 < S := sum_pos (fun j _ => hs j) univ_nonempty
  have h := stationary_probability_unique M hM hirred (R⁻¹ • r) (S⁻¹ • s)
    (fun j => mul_pos (inv_pos.mpr hS) (hs j))
    (by rw [Matrix.mulVec_smul, hMr]) (by rw [Matrix.mulVec_smul, hMs])
    (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← show R = ∑ j, r j from rfl,
      inv_mul_cancel₀ hR.ne'])
    (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← show S = ∑ j, s j from rfl,
      inv_mul_cancel₀ hS.ne'])
  refine ⟨R * S⁻¹, ?_⟩
  rw [← smul_smul, ← h, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

private theorem block_node_count (B T : Fin 3 → Matrix Z Z ℝ)
    (hB : ∀ x j k, 0 ≤ B x j k) (hT : ∀ x j k, 0 ≤ T x j k)
    (hcol : ∀ u : ℝ, (a : ℝ) < u → ∀ k, ∑ j, inputAverage T (input u) j k = 1)
    (hgraph : ∀ u : ℝ, (a : ℝ) < u → ∀ j k, Relation.ReflTransGen
      (fun j k => 0 < inputAverage T (input u) k j) j k)
    {I : Type*} [Fintype I] (u : I → ℝ) (hu : ∀ i, (a : ℝ) < u i)
    (hinj : Function.Injective u)
    (hsample : ∀ i, ∃ s : Z → ℝ, (∀ j, 0 < s j) ∧
      inputAverage T (input (u i)) *ᵥ s = s ∧
      inputAverage B (input (u i)) *ᵥ s = output (u i) 0 • s) :
    Fintype.card I ≤ 3 * Fintype.card Z := by
  by_contra! hcard
  have hzero (j : Z) : returnPolynomial B T j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj ?_
      ((degree_returnPolynomial B T j).trans_lt hcard)
    intro i
    obtain ⟨s, hs, hTs, hBs⟩ := hsample i
    let r (k : Z) := (stationaryPolynomial T k).eval (u i)
    obtain ⟨hr, hTr⟩ := stationaryPolynomial_properties T hT (hu i)
      (hcol _ (hu i)) (hgraph _ (hu i))
    have hp := (input_positiveNormalized u hu).1 i
    obtain ⟨c, hc⟩ := proportional_of_stationary (inputAverage T (input (u i)))
      (fun j k => by
        simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact sum_nonneg fun x _ => mul_nonneg (hp x).le (hT x j k))
      (hgraph _ (hu i)) r s hr hs hTr hTs
    have hBr : inputAverage B (input (u i)) *ᵥ r = output (u i) 0 • r := by
      rw [hc, Matrix.mulVec_smul, hBs, smul_comm]
    have hh := congrFun hBr j
    rw [eval_returnPolynomial B T (hu i)]
    change rowDenominator.eval (u i) *
      ((inputAverage B (input (u i)) *ᵥ r) j - output (u i) 0 * r j) = 0
    rw [hh]
    simp
  apply plusPencil_positive_excluded B hB
  intro t ht
  let r (j : Z) := (stationaryPolynomial T j).eval t
  obtain ⟨hr, _⟩ := stationaryPolynomial_properties T hT ht (hcol t ht) (hgraph t ht)
  have hret : inputAverage B (input t) *ᵥ r = output t 0 • r := by
    ext j
    have hh := eval_returnPolynomial B T ht j
    rw [hzero, eval_zero] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_left (rowDenominator_pos ht).ne'
    exact sub_eq_zero.mp hz
  refine ⟨r, hr, ?_, ?_⟩
  · intro hz
    obtain ⟨j⟩ := ‹Nonempty Z›
    exact (hr j).ne' (congrFun hz j)
  · rw [plusPencil_eq B ht, Matrix.smul_mulVec, hret, smul_smul]
    have h : weight t * output t 0 = t := by
      change weight t * (t / weight t) = t
      field_simp [(weight_pos ht).ne']
    rw [h]

end Block

section Assignment

variable {Z I : Type*} [Fintype Z] [Fintype I]
variable {p : I → Fin 3 → ℝ} {q : I → Fin 2 → ℝ}

omit [Fintype I] in
private theorem closedClass_disjoint (W : ClassicalWitness Z p q)
    {C D : Finset Z} (hC : W.ClosedClass C) (hD : W.ClosedClass D) (hne : C ≠ D) :
    Disjoint C D := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hzC hzD
  apply hne
  have stay {S : Finset Z} (hS : W.ClosedClass S) {j k : Z} (hj : j ∈ S)
      (hk : Relation.ReflTransGen W.Edge j k) : k ∈ S := by
    induction hk with
    | refl => exact hj
    | tail _ he ih => exact hS.2 _ ih _ he
  exact Subset.antisymm (fun k hk => stay hD hzD (hC.1 z hzC k hk))
    (fun k hk => stay hC hzC (hD.1 z hzD k hk))

/-- Every normalized classical competitor for a finite set of distinct real nodes satisfies
the size bound, including competitors with varying returned supports. -/
theorem classical_nodes_le (u : I → ℝ) (hinj : Function.Injective u)
    (hu : ∀ i, (a : ℝ) < u i)
    (W : ClassicalWitness Z (fun i => input (u i)) (fun i => output (u i))) :
    Fintype.card I ≤ 3 * Fintype.card Z := by
  classical
  have hp := input_positiveNormalized u hu
  have hq := output_positiveNormalized u hu
  choose C hC hpos hclosed using W.exists_active_class hp hq
  let classes := univ.image C
  let fiber (D : Finset Z) := univ.filter fun i => C i = D
  have hclass (D : Finset Z) (hD : D ∈ classes) : (fiber D).card ≤ 3 * D.card := by
    obtain ⟨i₀, _, hi₀⟩ := mem_image.mp hD
    have hD' : W.ClosedClass D := hi₀ ▸ hclosed i₀
    letI : Nonempty D := by
      obtain ⟨j, hj⟩ := hi₀ ▸ hC i₀
      exact ⟨⟨j, hj⟩⟩
    let B (y : Fin 2) (x : Fin 3) : Matrix D D ℝ :=
      (W.outcome y x).submatrix Subtype.val Subtype.val
    let T (x : Fin 3) : Matrix D D ℝ := ∑ y, B y x
    have hB (y x j k) : 0 ≤ B y x j k := W.outcome_nonneg y x j k
    have hT (x j k) : 0 ≤ T x j k := by
      simp only [T, Matrix.sum_apply]
      exact sum_nonneg fun y _ => hB y x j k
    have hnoexit (j) (hj : j ∉ D) (k) (hk : k ∈ D) (y x) : W.outcome y x j k = 0 :=
      le_antisymm (le_of_not_gt fun h => hj (hD'.2 k hk j ⟨y, x, h⟩))
        (W.outcome_nonneg y x j k)
    have hcol (x : Fin 3) (k : D) : ∑ j, T x j k = 1 := by
      simp only [T, Matrix.sum_apply]
      rw [sum_comm, ← W.column_stochastic x k]
      apply sum_congr rfl
      intro y _
      simp only [B, Matrix.submatrix_apply]
      rw [← sum_subtype D (fun j => Iff.rfl) (fun j => W.outcome y x j k)]
      exact sum_subset (subset_univ _) (fun j _ hj => hnoexit j hj k k.property y x)
    have hcolAvg (t : ℝ) (ht : (a : ℝ) < t) (k : D) :
        ∑ j, inputAverage T (input t) j k = 1 := by
      simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [sum_comm]
      simp only [← mul_sum, hcol, mul_one]
      exact (input_positiveNormalized (fun _ : Unit => t) (fun _ => ht)).2 ()
    have hgraph (t : ℝ) (ht : (a : ℝ) < t) (j k : D) :
        Relation.ReflTransGen (fun j k : D => 0 < inputAverage T (input t) k j) j k := by
      have hpt := (input_positiveNormalized (fun _ : Unit => t) (fun _ => ht)).1 ()
      have lift {l : Z} (h : Relation.ReflTransGen W.Edge j l) :
          ∃ hl : l ∈ D, Relation.ReflTransGen
            (fun j k : D => 0 < inputAverage T (input t) k j) j ⟨l, hl⟩ := by
        induction h with
        | refl => exact ⟨j.property, Relation.ReflTransGen.refl⟩
        | @tail l l' _ he ih =>
          obtain ⟨hl, hpath⟩ := ih
          have hl' := hD'.2 l hl l' he
          obtain ⟨y, x, hxy⟩ := he
          refine ⟨hl', hpath.tail ?_⟩
          have hTpos : 0 < T x ⟨l', hl'⟩ ⟨l, hl⟩ := hxy.trans_le
            (single_le_sum (f := fun b => B b x ⟨l', hl'⟩ ⟨l, hl⟩)
              (fun b _ => hB b x _ _) (mem_univ y))
          simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact (mul_pos (hpt x) hTpos).trans_le (single_le_sum
            (f := fun b => input t b * T b ⟨l', hl'⟩ ⟨l, hl⟩)
            (fun b _ => mul_nonneg (hpt b).le (hT b _ _)) (mem_univ x))
      exact (lift (hD'.1 j j.property k k.property)).choose_spec
    have hreturn (i : I) (y : Fin 2) :
        inputAverage (B y) (input (u i)) *ᵥ (fun j : D => W.state i j) =
          output (u i) y • (fun j : D => W.state i j) := by
      ext j
      have h := congrFun (W.return_on_closed hp hq i D hnoexit y) j.val
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, if_pos j.property] at h ⊢
      have havg (k : D) :
          inputAverage (B y) (input (u i)) j k = W.average i y j k := by
        simp only [inputAverage, B, ClassicalWitness.average, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.submatrix_apply]
      simp_rw [havg]
      rw [← h, ← sum_subtype D (by simp) (fun k => W.average i y j k * W.state i k)]
      calc
        _ = ∑ k ∈ D, W.average i y j k * (if k ∈ D then W.state i k else 0) :=
          sum_congr rfl fun k hk => by rw [if_pos hk]
        _ = _ := sum_subset (subset_univ _) (fun k _ hk => by simp [hk])
    have htotal (i : I) :
        inputAverage T (input (u i)) *ᵥ (fun j : D => W.state i j) =
          (fun j : D => W.state i j) := by
      have havg : inputAverage T (input (u i)) = ∑ y, inputAverage (B y) (input (u i)) := by
        simp only [inputAverage, T, Finset.smul_sum]
        exact sum_comm
      rw [havg, Matrix.sum_mulVec]
      simp_rw [hreturn, ← Finset.sum_smul, hq.2, one_smul]
    let node (i : fiber D) := u i.val
    have hres := block_node_count (B 0) T (hB 0) hT hcolAvg hgraph node
      (fun i => hu i.val) (fun i j h => Subtype.ext (hinj h)) (by
        intro i
        have he := (mem_filter.mp i.property).2
        exact ⟨fun j : D => W.state i.val j, fun j => hpos i.val j.val (he.symm ▸ j.property),
          htotal i.val, hreturn i.val 0⟩)
    simpa only [Fintype.card_coe] using hres
  have hsum : Fintype.card I = ∑ D ∈ classes, (fiber D).card := by
    simpa [fiber] using card_eq_sum_card_fiberwise (f := C) (s := univ) (t := classes)
      (fun i hi => mem_image_of_mem C hi)
  have hdisj : (classes : Set (Finset Z)).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    obtain ⟨i, _, hi⟩ := mem_image.mp h₁
    obtain ⟨j, _, hj⟩ := mem_image.mp h₂
    exact closedClass_disjoint W (hi ▸ hclosed i) (hj ▸ hclosed j) hne
  calc
    Fintype.card I = ∑ D ∈ classes, (fiber D).card := hsum
    _ ≤ ∑ D ∈ classes, 3 * D.card := sum_le_sum hclass
    _ = 3 * (classes.biUnion id).card := by rw [card_biUnion hdisj, mul_sum]; rfl
    _ ≤ 3 * Fintype.card Z := Nat.mul_le_mul_left 3 (card_le_univ _)

end Assignment

theorem classical_lower_bound : ClassicalLowerBound := by
  intro k n u hinj hu W
  have hr : ∀ i, (a : ℝ) < (u i : ℝ) := fun i => by exact_mod_cast hu i
  have hw : ClassicalWitness (Fin n) (fun i => input (u i : ℝ)) (fun i => output (u i : ℝ)) := by
    simpa only [ratCast_input, ratCast_output] using W
  simpa using classical_nodes_le (fun i => (u i : ℝ))
    (fun i j h => hinj (by
      change (u i : ℝ) = (u j : ℝ) at h
      exact_mod_cast h)) hr hw

#print axioms classical_nodes_le
#print axioms classical_lower_bound

end Release010.FixedInstrument
