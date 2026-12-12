import CatalystSize.TernaryPositive
import CatalystSize.TernarySignal
import CatalystSize.StationaryRestriction

/-! # The rational grid of Addendum Theorem 1 -/

open scoped Matrix

noncomputable section
namespace Release010.Ternary

private theorem controls_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ control t ∧ control t ≤ 1 ∧ 0 ≤ signal t ∧ signal t ≤ 1 := by
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hn (j : ℕ) : t ^ j ≤ 1 := pow_le_one₀ h0 h1
  have hsq := sq_nonneg t
  unfold control signal
  exact ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith [hn 4]), by positivity,
    (div_le_iff₀ hd).mpr (by linarith [hn 3])⟩

theorem input_pos {δ t : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 216)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : Fin 3) : 0 < input δ t x := by
  obtain ⟨hc, hc', _, _⟩ := controls_bounds h0 h1
  have h : -33 ≤ direction t x := by
    fin_cases x <;> simp [direction] <;> linarith
  unfold input
  linarith [mul_le_mul_of_nonneg_left h hd]

theorem output_pos {δ t : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 216)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : Fin 2) : 0 < output δ t y := by
  obtain ⟨_, _, hh, hh'⟩ := controls_bounds h0 h1
  have hb : δ ^ 2 ≤ 1 := pow_le_one₀ hd (by linarith)
  have hmul : 0 ≤ δ ^ 2 * signal t := by positivity
  have hmul' : δ ^ 2 * signal t ≤ 1 := by
    simpa using mul_le_mul hb hh' hh zero_le_one
  fin_cases y <;> simp [output, sign] <;> nlinarith

def gridNode (k : ℕ) (i : Fin k) : ℚ := ((i.val : ℚ) + 1) / ((k : ℚ) + 1)

def gridInput (k : ℕ) (δ : ℚ) (i : Fin k) (x : Fin 3) : ℚ := input δ (gridNode k i) x

def gridOutput (k : ℕ) (δ : ℚ) (i : Fin k) (y : Fin 2) : ℚ := output δ (gridNode k i) y

theorem grid_cast_input (k : ℕ) (δ : ℚ) (i : Fin k) (x : Fin 3) :
    (gridInput k δ i x : ℝ) = input (δ : ℝ) (gridNode k i : ℝ) x := by
  fin_cases x <;> simp [gridInput, input, direction, control]

private theorem grid_cast_output (k : ℕ) (δ : ℚ) (i : Fin k) (y : Fin 2) :
    (gridOutput k δ i y : ℝ) = output (δ : ℝ) (gridNode k i : ℝ) y := by
  fin_cases y <;> simp [gridOutput, output, signal, sign]

theorem grid_bounds (k : ℕ) (i : Fin k) : 0 ≤ (gridNode k i : ℝ) ∧ (gridNode k i : ℝ) ≤ 1 := by
  push_cast [gridNode]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
  linarith

theorem grid_injective (k : ℕ) : Function.Injective (fun i : Fin k => (gridNode k i : ℝ)) := by
  intro i j h
  apply Fin.ext
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [gridNode, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] at h
  have hv := (div_left_inj' hk).mp h
  exact_mod_cast (add_right_cancel hv : (i.val : ℝ) = (j.val : ℝ))

/-- The rational rows and the complete quantum half of Addendum Theorem 1, for every grid size. -/
theorem grid_quantum (k : ℕ) (δ : ℚ) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 216) :
    PositiveNormalized (gridInput k δ) ∧ PositiveNormalized (gridOutput k δ) ∧
    Nonempty (FaithfulQubitWitness (fun i x => (gridInput k δ i x : ℝ))
      (fun i y => (gridOutput k δ i y : ℝ))) := by
  have hδ : 0 ≤ (δ : ℝ) := by exact_mod_cast hd
  have hδ' : (δ : ℝ) ≤ 1 / 216 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hd'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i x
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [grid_cast_input]
    exact input_pos hδ hδ' (grid_bounds k i).1 (grid_bounds k i).2 x
  · intro i
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one, grid_cast_input] using input_sum (δ : ℝ) (gridNode k i)
  · intro i y
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [grid_cast_output]
    exact output_pos hδ hδ' (grid_bounds k i).1 (grid_bounds k i).2 y
  · intro i
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one, grid_cast_output] using output_sum (δ : ℝ) (gridNode k i)
  · simpa only [grid_cast_input, grid_cast_output] using
      (⟨quantumWitness (fun i : Fin k => (gridNode k i : ℝ)) hδ hδ'⟩ : Nonempty _)

/-- In the explicit family, a single label would give an affine function of the
two features, already excluded by the obstruction on any nine nodes. -/
theorem excludes_one_label {I : Type*} [Fintype I] (t : I → ℝ) (hinj : Function.Injective t)
    (hsize : 9 ≤ Fintype.card I) {δ : ℝ} (hd : δ ≠ 0) :
    IsEmpty (ClassicalWitness (Fin 1) (fun i => input δ (t i)) (fun i => output δ (t i))) := by
  classical
  refine ⟨fun W => ?_⟩
  let B (x : Fin 3) := W.outcome 0 x 0 0
  have hs (i : I) : W.state i 0 = 1 := by simpa [Fin.sum_univ_succ] using W.state_sum i
  have hq (i : I) : ∑ x, input δ (t i) x * B x = output δ (t i) 0 := by
    have h := congrFun (W.product_return i 0) 0
    simpa [Matrix.mulVec, dotProduct, hs, Fin.sum_univ_succ, B] using h
  let a := ((B 0 + B 1 + B 2) / 3 - 1 / 2) / (δ ^ 2 / 1024)
  let b := (32 * δ * (B 0 - B 1)) / (δ ^ 2 / 1024)
  let c := (δ * (B 0 + B 1 - 2 * B 2)) / (δ ^ 2 / 1024)
  let U := Finset.univ.image t
  have hU : 9 ≤ U.card := by simpa [U, Finset.card_image_of_injective Finset.univ hinj] using hsize
  obtain ⟨u, hu, hne⟩ := signal_not_quadratic U hU a b c 0 0 0
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  apply hne
  apply mul_left_cancel₀ (a := δ ^ 2 / 1024) (by positivity)
  calc
    _ = (∑ x, input δ (t i) x * B x) - 1 / 2 := by
      rw [hq]
      simp [output, sign]
      ring_nf
      simp
    _ = _ := by
      simp [Fin.sum_univ_succ, input, direction, quadratic, a, b, c]
      field_simp [hd]
      ring

/-- The explicit nine-node instance excludes every budget-one classical helper. -/
theorem budget_one :
    ∃ (p : Fin 9 → Fin 3 → ℚ) (q : Fin 9 → Fin 2 → ℚ),
      PositiveNormalized p ∧ PositiveNormalized q ∧
      Nonempty (FaithfulQubitWitness (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ))) ∧
      (∀ n : ℕ, n ≤ 1 → IsEmpty (ClassicalWitness (Fin n)
        (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))) ∧
      Nonempty (ClassicalWitness (Fin 9) (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ))) := by
  let δ : ℚ := 1 / 216
  obtain ⟨hp, hq, hw⟩ := grid_quantum 9 δ (by norm_num [δ]) (by norm_num [δ])
  refine ⟨gridInput 9 δ, gridOutput 9 δ, hp, hq, hw, ?_, ⟨classicalTag ?_ ?_⟩⟩
  · intro n hn
    rcases n with _ | n
    · exact ⟨fun W => by simpa using W.state_sum (0 : Fin 9)⟩
    · have : n = 0 := by omega
      subst n
      simpa only [grid_cast_input, grid_cast_output] using excludes_one_label
        (fun i : Fin 9 => (gridNode 9 i : ℝ)) (grid_injective 9) (by simp) (by norm_num [δ])
  · exact ⟨fun i x => (Rat.cast_pos (K := ℝ)).mpr (hp.1 i x), fun i => by
      simpa using congrArg (fun r : ℚ => (r : ℝ)) (hp.2 i)⟩
  · exact ⟨fun i y => (Rat.cast_pos (K := ℝ)).mpr (hq.1 i y), fun i => by
      simpa using congrArg (fun r : ℚ => (r : ℝ)) (hq.2 i)⟩

/-- The uniform approximation required of stationary responses in Addendum Theorem 1, §4.
The constant is independent of the tuning, the instrument, and the active class. -/
def ClassTaylorBound : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℝ, 0 < K ∧
    ∀ (δ : ℚ), 0 < δ → δ ≤ 1 / 216 → ∀ n : ℕ, n ≤ m →
      ∀ (W : ClassicalWitness (Fin n)
        (fun i x => (gridInput (8 * m + 1) δ i x : ℝ))
        (fun i y => (gridOutput (8 * m + 1) δ i y : ℝ)))
        (C : Finset (Fin n)) (U : Finset (Fin (8 * m + 1))),
        C.Nonempty → W.ClosedClass C → 9 ≤ U.card →
        (∀ i ∈ U, ∀ j ∈ C, 0 < W.state i j) →
        ∃ a b c d e f : ℝ, ∀ i ∈ U,
          |(gridOutput (8 * m + 1) δ i 0 : ℝ) -
            quadratic a b c d e f (gridNode (8 * m + 1) i : ℝ)| ≤ K * (δ : ℝ) ^ 3

/-- Given the uniform stationary approximation, the exact rational quantum family and
the finite signal separation imply the full arbitrary-budget conclusion. -/
theorem unbounded_of_class_taylor_bound (happrox : ClassTaylorBound) : TernaryQubitUnbounded := by
  intro m hm
  let k := 8 * m + 1
  let t (i : Fin k) : ℝ := gridNode k i
  obtain ⟨ε, hε, hsep⟩ := signal_separation_uniform t (grid_injective k)
  obtain ⟨K, hK, hfit⟩ := happrox m hm
  obtain ⟨δ, hδ, hδmax⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 216) (ε / (1024 * K)) by
    exact lt_min (by norm_num) (by positivity))
  have hδq : (0 : ℚ) < δ := (Rat.cast_pos (K := ℝ)).mp hδ
  have hδq' : δ ≤ (1 / 216 : ℚ) := (Rat.cast_le (K := ℝ)).mp (by
    simpa using (hδmax.trans_le (min_le_left _ _)).le)
  have htune : (δ : ℝ) * (1024 * K) < ε := (lt_div_iff₀ (by positivity)).mp
    (hδmax.trans_le (min_le_right _ _))
  obtain ⟨hp, hq, hW⟩ := grid_quantum k δ hδq.le hδq'
  have hpr : PositiveNormalized (fun i x => (gridInput k δ i x : ℝ)) :=
    ⟨fun i x => (Rat.cast_pos (K := ℝ)).mpr (hp.1 i x), fun i => by
      simpa using congrArg (fun r : ℚ => (r : ℝ)) (hp.2 i)⟩
  have hqr : PositiveNormalized (fun i y => (gridOutput k δ i y : ℝ)) :=
    ⟨fun i y => (Rat.cast_pos (K := ℝ)).mpr (hq.1 i y), fun i => by
      simpa using congrArg (fun r : ℚ => (r : ℝ)) (hq.2 i)⟩
  refine ⟨gridInput k δ, gridOutput k δ, hp, hq, hW, ?_, ⟨classicalTag hpr hqr⟩⟩
  intro n hn
  refine ⟨fun W => ?_⟩
  obtain ⟨C, U, hC, hclosed, hU, hpos⟩ := W.nine_in_one_class m hpr hqr
    (by simpa using hn) (by simp [k])
  obtain ⟨a, b, c, d, e, f, herr⟩ := hfit δ hδq hδq' n hn W C U hC hclosed hU hpos
  let scale : ℝ := (δ : ℝ) ^ 2 / 1024
  have hscale : 0 < scale := by dsimp [scale]; positivity
  obtain ⟨j, hj, h⟩ := hsep U hU ((a - 1 / 2) / scale) (b / scale) (c / scale)
    (d / scale) (e / scale) (f / scale)
  have he : signal (t j) - quadratic ((a - 1 / 2) / scale) (b / scale) (c / scale)
      (d / scale) (e / scale) (f / scale) (t j) =
        ((gridOutput k δ j 0 : ℝ) - quadratic a b c d e f (t j)) / scale := by
    rw [grid_cast_output]
    simp [quadratic, output, sign, ← show (gridNode k j : ℝ) = t j from rfl]
    dsimp [scale]
    field_simp [hδ.ne']
    ring
  rw [he, abs_div, abs_of_pos hscale] at h
  have hh := (le_div_iff₀ hscale).mp h
  have hless : K * (δ : ℝ) ^ 3 < ε * scale := by
    have htune' := mul_lt_mul_of_pos_left htune hscale
    dsimp [scale] at htune' ⊢
    nlinarith only [htune']
  exact (not_lt_of_ge (hh.trans (herr j hj))) hless

#print axioms grid_quantum
#print axioms excludes_one_label
#print axioms budget_one
#print axioms unbounded_of_class_taylor_bound

end Release010.Ternary
