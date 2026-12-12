import CatalystSize.Normalized
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

/-! # Stationary support and closed-class restriction

The classical part of Release 010, Lemma 4.1, used by Addendum Theorem 1, §4.
-/

open scoped Matrix

noncomputable section
namespace Release010

variable {Z I X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y]
variable {p : I → X → ℝ} {q : I → Y → ℝ}

private theorem positive_along_edge (T : Matrix Z Z ℝ) (hT : ∀ j k, 0 ≤ T j k)
    (r : Z → ℝ) (hr : ∀ k, 0 ≤ r k) (hstat : T *ᵥ r = r) {j k : Z}
    (hj : 0 < r j) (he : 0 < T k j) : 0 < r k := by
  have heq := congrFun hstat k
  rw [← heq, Matrix.mulVec, dotProduct]
  exact (mul_pos he hj).trans_le (Finset.single_le_sum
    (f := fun j => T k j * r j) (fun j _ => mul_nonneg (hT k j) (hr j)) (Finset.mem_univ j))

/-- For a finite irreducible nonnegative matrix, a strictly positive stationary
probability column is the unique stationary probability column. -/
theorem stationary_probability_unique [Nonempty Z] (T : Matrix Z Z ℝ) (hT : ∀ j k, 0 ≤ T j k)
    (hirred : ∀ j k, Relation.ReflTransGen (fun j k => 0 < T k j) j k)
    (r v : Z → ℝ) (hv : ∀ k, 0 < v k) (hTr : T *ᵥ r = r) (hTv : T *ᵥ v = v)
    (hrsum : ∑ k, r k = 1) (hvsum : ∑ k, v k = 1) : r = v := by
  classical
  obtain ⟨k₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Z)
    (fun k => r k / v k) Finset.univ_nonempty
  let a := r k₀ / v k₀
  let w : Z → ℝ := r - a • v
  have hw (k : Z) : 0 ≤ w k := by
    have ha := hmin k (Finset.mem_univ k)
    exact sub_nonneg.mpr ((le_div_iff₀ (hv k)).mp ha)
  have hzero : w k₀ = 0 := by
    change r k₀ - (r k₀ / v k₀) * v k₀ = 0
    rw [div_mul_cancel₀ _ (hv k₀).ne', sub_self]
  have hTw : T *ᵥ w = w := by rw [show w = r - a • v from rfl, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hTr, hTv]
  have hall (k : Z) : w k = 0 := by
    apply le_antisymm _ (hw k)
    by_contra! hk
    have hpos {j : Z} (h : Relation.ReflTransGen (fun j k => 0 < T k j) k j) : 0 < w j := by
      induction h with
      | refl => exact hk
      | tail _ he ih => exact positive_along_edge T hT w hw hTw ih he
    exact (hpos (hirred k k₀)).ne' hzero
  have heq : r = a • v := by
    funext k
    exact sub_eq_zero.mp (hall k)
  have ha : a = 1 := by
    have hh := congrArg (fun u : Z → ℝ => ∑ k, u k) heq
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrsum, hvsum, mul_one] at hh
    exact hh.symm
  simpa [ha] using heq

def ClassicalWitness.average (W : ClassicalWitness Z p q) (i : I) (y : Y) : Matrix Z Z ℝ :=
  ∑ x, p i x • W.outcome y x

def ClassicalWitness.transition (W : ClassicalWitness Z p q) (i : I) : Matrix Z Z ℝ :=
  ∑ y, W.average i y

theorem ClassicalWitness.average_nonneg (W : ClassicalWitness Z p q) (hp : PositiveNormalized p)
    (i : I) (y : Y) (j k : Z) : 0 ≤ W.average i y j k := by
  simp only [ClassicalWitness.average, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 i x).le (W.outcome_nonneg y x j k)

theorem ClassicalWitness.transition_nonneg (W : ClassicalWitness Z p q) (hp : PositiveNormalized p)
    (i : I) (j k : Z) : 0 ≤ W.transition i j k := by
  simp only [ClassicalWitness.transition, Matrix.sum_apply]
  exact Finset.sum_nonneg fun y _ => W.average_nonneg hp i y j k

theorem ClassicalWitness.average_product (W : ClassicalWitness Z p q) (i : I) (y : Y) :
    W.average i y *ᵥ W.state i = q i y • W.state i := by
  rw [ClassicalWitness.average, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  exact W.product_return i y

theorem ClassicalWitness.stationary (W : ClassicalWitness Z p q) (hq : PositiveNormalized q)
    (i : I) : W.transition i *ᵥ W.state i = W.state i := by
  rw [ClassicalWitness.transition, Matrix.sum_mulVec]
  simp_rw [W.average_product]
  rw [← Finset.sum_smul, hq.2, one_smul]

theorem ClassicalWitness.transition_column_sum (W : ClassicalWitness Z p q)
    (hp : PositiveNormalized p) (i : I) (k : Z) : ∑ j, W.transition i j k = 1 := by
  simp only [ClassicalWitness.transition, ClassicalWitness.average, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Z)), ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, W.column_stochastic, mul_one]
  exact hp.2 i

/-- The shared graph contains an edge whenever any physical branch has that edge. -/
theorem ClassicalWitness.transition_pos_iff (W : ClassicalWitness Z p q) (hp : PositiveNormalized p)
    (i : I) (j k : Z) : 0 < W.transition i j k ↔ ∃ y x, 0 < W.outcome y x j k := by
  simp only [ClassicalWitness.transition, ClassicalWitness.average, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    apply exists_congr
    intro y
    rw [Finset.sum_pos_iff_of_nonneg]
    · simp only [Finset.mem_univ, true_and]
      exact exists_congr fun x => mul_pos_iff_of_pos_left (hp.1 i x)
    · exact fun x _ => mul_nonneg (hp.1 i x).le (W.outcome_nonneg y x j k)
  · exact fun y _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp.1 i x).le (W.outcome_nonneg y x j k)

section ClosedClass

variable [DecidableEq Z]

private theorem mass_enters_closed_zero (T : Matrix Z Z ℝ) (hT : ∀ j k, 0 ≤ T j k)
    (hcol : ∀ k, ∑ j, T j k = 1) (r : Z → ℝ) (hr : ∀ k, 0 ≤ r k) (hstat : T *ᵥ r = r)
    (C : Finset Z) (hcl : ∀ j ∉ C, ∀ k ∈ C, T j k = 0) (j : Z) (hj : j ∈ C)
    (k : Z) (hk : k ∉ C) : T j k * r k = 0 := by
  have hc (k : Z) (hk : k ∈ C) : ∑ j ∈ C, T j k = 1 := by
    rw [← hcol k]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ h => hcl j h k hk
  have hsum : ∑ j ∈ C, r j = ∑ k, (∑ j ∈ C, T j k) * r k := by
    calc
      _ = ∑ j ∈ C, (T *ᵥ r) j := by rw [hstat]
      _ = _ := by simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]; simp [Finset.sum_mul]
  have hz : ∑ k ∈ Cᶜ, (∑ j ∈ C, T j k) * r k = 0 := by
    have he := Finset.sum_add_sum_compl C (fun k => (∑ j ∈ C, T j k) * r k)
    simp only [← hsum] at he
    have ha : ∑ k ∈ C, (∑ j ∈ C, T j k) * r k = ∑ k ∈ C, r k :=
      Finset.sum_congr rfl fun k hk => by rw [hc k hk, one_mul]
    rw [ha] at he
    linarith
  have hnon (k : Z) : 0 ≤ (∑ j ∈ C, T j k) * r k :=
    mul_nonneg (Finset.sum_nonneg fun j _ => hT j k) (hr k)
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnon k)).mp hz k
    (Finset.mem_compl.mpr hk)
  rw [Finset.sum_mul] at hz'
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hT j k) (hr k))).mp hz' j hj

/-- Restriction to a closed class preserves the product equation, including for a helper
whose original support has additional labels. Here the restricted state is unnormalized
and extended by zero to the original label alphabet. -/
theorem ClassicalWitness.return_on_closed (W : ClassicalWitness Z p q)
    (hp : PositiveNormalized p) (hq : PositiveNormalized q) (i : I) (C : Finset Z)
    (hcl : ∀ j ∉ C, ∀ k ∈ C, ∀ y x, W.outcome y x j k = 0) (y : Y) :
    W.average i y *ᵥ (fun j => if j ∈ C then W.state i j else 0) =
      q i y • (fun j => if j ∈ C then W.state i j else 0) := by
  have ha (j : Z) (hj : j ∉ C) (k : Z) (hk : k ∈ C) (y : Y) : W.average i y j k = 0 := by
    simp [ClassicalWitness.average, Matrix.sum_apply, hcl j hj k hk]
  have ht (j : Z) (hj : j ∉ C) (k : Z) (hk : k ∈ C) : W.transition i j k = 0 := by
    simp [ClassicalWitness.transition, Matrix.sum_apply, ha j hj k hk]
  ext j
  by_cases hj : j ∈ C
  · have he := congrFun (W.average_product i y) j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he ⊢
    rw [if_pos hj, ← he]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ C
    · rw [if_pos hk]
    · rw [if_neg hk, mul_zero]
      have hz := mass_enters_closed_zero (W.transition i) (W.transition_nonneg hp i)
        (W.transition_column_sum hp i) (W.state i) (W.state_nonneg i) (W.stationary hq i)
        C ht j hj k hk
      have hb : W.average i y j k ≤ W.transition i j k := by
        simp only [ClassicalWitness.transition, Matrix.sum_apply]
        exact Finset.single_le_sum (f := fun y => W.average i y j k)
          (fun y _ => W.average_nonneg hp i y j k) (Finset.mem_univ y)
      exact le_antisymm (hz ▸ mul_le_mul_of_nonneg_right hb (W.state_nonneg i k))
        (mul_nonneg (W.average_nonneg hp i y j k) (W.state_nonneg i k)) |>.symm
  · simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, if_neg hj, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ C <;> simp [hk, ha j hj k]

def ClassicalWitness.Edge (W : ClassicalWitness Z p q) (k j : Z) : Prop :=
  ∃ y x, 0 < W.outcome y x j k

def ClassicalWitness.ClosedClass (W : ClassicalWitness Z p q) (C : Finset Z) : Prop :=
  (∀ j ∈ C, ∀ k ∈ C, Relation.ReflTransGen W.Edge j k) ∧
  (∀ j ∈ C, ∀ k, W.Edge j k → k ∈ C)

omit [DecidableEq Z] in
/-- Each returned probability column has an active closed communicating class in the
common graph. A reachable set of minimal cardinality among active labels is such a class. -/
theorem ClassicalWitness.exists_active_class (W : ClassicalWitness Z p q)
    (hp : PositiveNormalized p) (hq : PositiveNormalized q) (i : I) :
    ∃ C : Finset Z, C.Nonempty ∧ (∀ j ∈ C, 0 < W.state i j) ∧
      W.ClosedClass C := by
  classical
  let active := Finset.univ.filter fun j => 0 < W.state i j
  let reach (j : Z) := Finset.univ.filter (Relation.ReflTransGen W.Edge j)
  have hactive : active.Nonempty := by
    by_contra! hn
    have hz (j : Z) : W.state i j = 0 := by
      apply le_antisymm _ (W.state_nonneg i j)
      apply le_of_not_gt
      intro hj
      have hm : j ∈ active := by simp [active, hj]
      simp [hn] at hm
    simpa [hz] using W.state_sum i
  have propagate {j k : Z} (hj : 0 < W.state i j) (he : W.Edge j k) : 0 < W.state i k := by
    exact positive_along_edge (W.transition i) (W.transition_nonneg hp i) (W.state i)
      (W.state_nonneg i) (W.stationary hq i) hj ((W.transition_pos_iff hp i k j).mpr he)
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image active (fun j => (reach j).card) hactive
  have rpos : 0 < W.state i r := (Finset.mem_filter.mp hr).2
  have hreach {j : Z} : j ∈ reach r ↔ Relation.ReflTransGen W.Edge r j := by simp [reach]
  have hpos (j : Z) (hj : j ∈ reach r) : 0 < W.state i j := by
    have h := hreach.mp hj
    clear hj
    induction h with
    | refl => exact rpos
    | tail _ hstep ih => exact propagate ih hstep
  refine ⟨reach r, ⟨r, hreach.mpr Relation.ReflTransGen.refl⟩, hpos, ?_, ?_⟩
  · intro j hj k hk
    have hinc : reach j ⊆ reach r := by
      intro v hv
      exact hreach.mpr ((hreach.mp hj).trans (Finset.mem_filter.mp hv).2)
    have hcard := hmin j (by simp [active, hpos j hj])
    have hEq := Finset.eq_of_subset_of_card_le hinc hcard
    rw [← hEq] at hk
    exact (Finset.mem_filter.mp hk).2
  · intro j hj k hk
    exact hreach.mpr ((hreach.mp hj).tail hk)

omit [DecidableEq Z] in
private theorem eq_class_of_mem (W : ClassicalWitness Z p q) {C D : Finset Z} {z : Z}
    (hC : W.ClosedClass C) (hD : W.ClosedClass D) (hzC : z ∈ C) (hzD : z ∈ D) : C = D := by
  have stay {S : Finset Z} (hS : W.ClosedClass S) {j k : Z} (hj : j ∈ S)
      (hk : Relation.ReflTransGen W.Edge j k) : k ∈ S := by
    induction hk with
    | refl => exact hj
    | tail _ he ih => exact hS.2 _ ih _ he
  exact Finset.Subset.antisymm (fun k hk => stay hD hzD (hC.1 z hzC k hk))
    (fun k hk => stay hC hzC (hD.1 z hzD k hk))

/-- More than `8m` hypotheses on at most `m` labels give nine hypotheses in one
common active closed irreducible class, independently of the supports of the other rows. -/
theorem ClassicalWitness.nine_in_one_class [Fintype I] (m : ℕ)
    (W : ClassicalWitness Z p q) (hp : PositiveNormalized p) (hq : PositiveNormalized q)
    (hm : Fintype.card Z ≤ m) (hI : 8 * m < Fintype.card I) :
    ∃ (C : Finset Z) (U : Finset I), C.Nonempty ∧ W.ClosedClass C ∧
      9 ≤ U.card ∧ ∀ i ∈ U, ∀ j ∈ C, 0 < W.state i j := by
  classical
  choose C hC hpos hclosed using W.exists_active_class hp hq
  choose z hz using fun i => (hC i).exists_mem
  let fiber (j : Z) := Finset.univ.filter fun i => z i = j
  obtain ⟨j, hj⟩ : ∃ j, 9 ≤ (fiber j).card := by
    by_contra! hn
    have hsum : Fintype.card I = ∑ j, (fiber j).card := by
      simpa [fiber] using Finset.card_eq_sum_card_fiberwise
        (f := z) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hbound : ∑ j, (fiber j).card ≤ Fintype.card Z * 8 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Z => 8)
        (fun j _ => show (fiber j).card ≤ 8 by have := hn j; omega)
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (fiber j).card by omega)
  refine ⟨C i, fiber j, hC i, hclosed i, hj, ?_⟩
  intro i' hi' j' hj'
  have heq : z i = z i' := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi').2.symm
  have hc := eq_class_of_mem W (hclosed i) (hclosed i') (hz i) (heq ▸ hz i')
  exact hpos i' j' (hc ▸ hj')

end ClosedClass

#print axioms ClassicalWitness.stationary
#print axioms ClassicalWitness.transition_pos_iff
#print axioms ClassicalWitness.return_on_closed
#print axioms ClassicalWitness.exists_active_class
#print axioms ClassicalWitness.nine_in_one_class
#print axioms stationary_probability_unique

end Release010
