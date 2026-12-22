import CatalystSize.PR3CubeRoot.Chart

/-! # Pieces: one common classical class serving all parameters of a set

`PieceData ε J Z` is a classical instrument on labels `Z` together with, for every
parameter `z ∈ J`, a memory column and an approximate plus probability `g z`
within `ε` of the chart, returning exactly. Disjoint classes give unions. -/

open scoped Matrix

noncomputable section
namespace Release010.Approximate.PR3H

open Classical

structure PieceData (ε : ℝ) (J : Set ℝ) (Z : Type) [Fintype Z] where
  B : Fin 2 → Fin 3 → Matrix Z Z ℝ
  st : ℝ → Z → ℝ
  g : ℝ → ℝ
  B_nonneg : ∀ y x j k, 0 ≤ B y x j k
  col : ∀ x k, ∑ y, ∑ j, B y x j k = 1
  st_nonneg : ∀ z ∈ J, ∀ j, 0 ≤ st z j
  st_sum : ∀ z ∈ J, ∑ j, st z j = 1
  g_nonneg : ∀ z ∈ J, 0 ≤ g z
  g_le : ∀ z ∈ J, g z ≤ 1
  err : ∀ z ∈ J, |g z - out z 0| ≤ ε
  ret : ∀ z ∈ J, ∀ y, ∑ x, row z x • (B y x *ᵥ st z) = ((![g z, 1 - g z] : Fin 2 → ℝ) y) • st z

/-- A set of parameters served with at most `n` labels at tolerance `ε`. -/
def Good (ε : ℝ) (J : Set ℝ) (n : ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z), 0 < Fintype.card Z ∧ Fintype.card Z ≤ n ∧
    Nonempty (PieceData ε J Z)

theorem Good.mono_n {ε : ℝ} {J : Set ℝ} {n m : ℕ} (h : Good ε J n) (hnm : n ≤ m) :
    Good ε J m := by
  obtain ⟨Z, _, h0, h1, h2⟩ := h
  exact ⟨Z, _, h0, h1.trans hnm, h2⟩

theorem Good.mono_set {ε : ℝ} {J J' : Set ℝ} {n : ℕ} (h : Good ε J n) (hJ : J' ⊆ J) :
    Good ε J' n := by
  obtain ⟨Z, _, h0, h1, ⟨W⟩⟩ := h
  exact ⟨Z, _, h0, h1, ⟨⟨W.B, W.st, W.g, W.B_nonneg, W.col,
    fun z hz => W.st_nonneg z (hJ hz), fun z hz => W.st_sum z (hJ hz),
    fun z hz => W.g_nonneg z (hJ hz), fun z hz => W.g_le z (hJ hz),
    fun z hz => W.err z (hJ hz), fun z hz => W.ret z (hJ hz)⟩⟩⟩

/-- The empty set, with one idle label. -/
theorem good_empty (ε : ℝ) : Good ε ∅ 1 := by
  refine ⟨Fin 1, inferInstance, by simp, by simp, ⟨?_⟩⟩
  exact ⟨fun y _ => if y = 0 then 0 else 1, fun _ _ => 0, fun _ => 0,
    (by intro y x j k; fin_cases y <;> fin_cases j <;> fin_cases k <;> simp),
    (by intro x k; fin_cases k; simp [Fin.sum_univ_two]),
    (by simp), (by simp), (by simp), (by simp), (by simp), (by simp)⟩

theorem Good.union {ε : ℝ} {J₁ J₂ : Set ℝ} {n₁ n₂ : ℕ} (h₁ : Good ε J₁ n₁)
    (h₂ : Good ε J₂ n₂) : Good ε (J₁ ∪ J₂) (n₁ + n₂) := by
  obtain ⟨Z₁, _, a₁, b₁, ⟨W₁⟩⟩ := h₁
  obtain ⟨Z₂, _, a₂, b₂, ⟨W₂⟩⟩ := h₂
  refine ⟨Z₁ ⊕ Z₂, inferInstance, by simp; omega, by simp; omega, ⟨?_⟩⟩
  exact {
    B := fun y x => Matrix.fromBlocks (W₁.B y x) 0 0 (W₂.B y x)
    st := fun z => if z ∈ J₁ then Sum.elim (W₁.st z) 0 else Sum.elim 0 (W₂.st z)
    g := fun z => if z ∈ J₁ then W₁.g z else W₂.g z
    B_nonneg := by
      intro y x j k
      rcases j with j | j <;> rcases k with k | k <;>
        simp [Matrix.fromBlocks, W₁.B_nonneg, W₂.B_nonneg]
    col := by
      intro x k
      rcases k with k | k
      · simpa [Matrix.fromBlocks, Fintype.sum_sum_type] using W₁.col x k
      · simpa [Matrix.fromBlocks, Fintype.sum_sum_type] using W₂.col x k
    st_nonneg := by
      intro z hz j
      by_cases h : z ∈ J₁
      · rcases j with j | j <;> simp [h, W₁.st_nonneg z h]
      · have h' : z ∈ J₂ := by simpa [h] using hz
        rcases j with j | j <;> simp [h, W₂.st_nonneg z h']
    st_sum := by
      intro z hz
      by_cases h : z ∈ J₁
      · simp [h, Fintype.sum_sum_type, W₁.st_sum z h]
      · have h' : z ∈ J₂ := by simpa [h] using hz
        simp [h, Fintype.sum_sum_type, W₂.st_sum z h']
    g_nonneg := by
      intro z hz
      by_cases h : z ∈ J₁
      · simp [h, W₁.g_nonneg z h]
      · have h' : z ∈ J₂ := by simpa [h] using hz
        simp [h, W₂.g_nonneg z h']
    g_le := by
      intro z hz
      by_cases h : z ∈ J₁
      · simp [h, W₁.g_le z h]
      · have h' : z ∈ J₂ := by simpa [h] using hz
        simp [h, W₂.g_le z h']
    err := by
      intro z hz
      by_cases h : z ∈ J₁
      · simp [h, W₁.err z h]
      · have h' : z ∈ J₂ := by simpa [h] using hz
        simp [h, W₂.err z h']
    ret := by
      intro z hz y
      by_cases h : z ∈ J₁
      · have := W₁.ret z h y
        simp only [h, if_true]
        ext j
        rcases j with j | j
        · have hj := congrFun this j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          simpa [Matrix.fromBlocks_mulVec] using hj
        · simp [Matrix.fromBlocks_mulVec, Finset.sum_apply]
      · have h' : z ∈ J₂ := by simpa [h] using hz
        have := W₂.ret z h' y
        simp only [h, if_false]
        ext j
        rcases j with j | j
        · simp [Matrix.fromBlocks_mulVec, Finset.sum_apply]
        · have hj := congrFun this j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          simpa [Matrix.fromBlocks_mulVec] using hj }

theorem good_iUnion (ε : ℝ) (J : ℕ → Set ℝ) (n : ℕ → ℕ) (m : ℕ)
    (hJ : ∀ k < m, Good ε (J k) (n k)) :
    Good ε (⋃ k ∈ Finset.range m, J k) (1 + ∑ k ∈ Finset.range m, n k) := by
  induction m with
  | zero => simpa using good_empty ε
  | succ m ih =>
    have := (ih fun k hk => hJ k (by omega)).union (hJ m (by omega))
    rw [Finset.sum_range_succ, ← add_assoc]
    refine this.mono_set ?_
    intro z hz
    simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_union] at hz ⊢
    obtain ⟨k, hk, hz⟩ := hz
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact Or.inl ⟨k, hk, hz⟩
    · exact Or.inr hz

/-- Transfer to the cost `Mε`. -/
theorem cost_le_of_good {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 < z i ∧ z i < 1) {ε : ℝ}
    {n : ℕ} (h : Good ε (Set.Icc 0 1) n) :
    Mε (fun i => row (z i)) (fun i => out (z i)) ε ≤ (n : ℕ∞) := by
  obtain ⟨Z, _, h0, h1, ⟨W⟩⟩ := h
  have hzJ : ∀ i, z i ∈ Set.Icc (0:ℝ) 1 := fun i => ⟨(hz i).1.le, (hz i).2.le⟩
  let e := Fintype.equivFin Z
  have hfeas : ApproxFeasible (fun i => row (z i)) (fun i => out (z i)) ε (Fintype.card Z) := by
    refine ⟨h0, fun i => ![W.g (z i), 1 - W.g (z i)], ⟨?_, ?_⟩, ?_, ⟨?_⟩⟩
    · intro i y
      fin_cases y
      · simpa using W.g_nonneg _ (hzJ i)
      · simpa using W.g_le _ (hzJ i)
    · intro i; simp [Fin.sum_univ_two]
    · intro i; simpa using W.err _ (hzJ i)
    · exact {
        state := fun i j => W.st (z i) (e.symm j)
        outcome := fun y x => (W.B y x).submatrix e.symm e.symm
        state_nonneg := fun i j => W.st_nonneg _ (hzJ i) _
        state_sum := by
          intro i
          exact (Equiv.sum_comp e.symm (W.st (z i))).trans (W.st_sum _ (hzJ i))
        outcome_nonneg := fun y x j k => W.B_nonneg _ _ _ _
        column_stochastic := by
          intro x k
          refine Eq.trans ?_ (W.col x (e.symm k))
          refine Finset.sum_congr rfl fun y _ => ?_
          exact Equiv.sum_comp e.symm (fun j => W.B y x j (e.symm k))
        product_return := by
          intro i y
          have hr := W.ret _ (hzJ i) y
          ext j
          have hj := congrFun hr (e.symm j)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          rw [← hj]
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          have := Matrix.submatrix_mulVec_equiv (W.B y x) (fun j => W.st (z i) (e.symm j))
            e.symm e.symm
          rw [this]
          simp [Function.comp_def] }
  have : (Fintype.card Z : ℕ∞) ∈ {n | ∃ b : ℕ, n = (b : ℕ∞) ∧
      ApproxFeasible (fun i => row (z i)) (fun i => out (z i)) ε b} := ⟨_, rfl, hfeas⟩
  exact (sInf_le this).trans (by exact_mod_cast h1)

end Release010.Approximate.PR3H
