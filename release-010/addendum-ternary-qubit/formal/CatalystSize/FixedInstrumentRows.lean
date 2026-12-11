import CatalystSize.TernaryPencil

/-! # Rational physical rows of the fixed instrument -/

noncomputable section
namespace Release010.FixedInstrument

def a : ℚ := 1 / 4
def e : ℚ := 1 / 2
def nu : ℚ := 1 / 4

/-- The quadratic denominator `(u - aζ)(u - aζ̄)` in real coordinates. -/
def denominator {F : Type*} [Field F] (u : F) : F := (u - 3 / 20) ^ 2 + 1 / 25

def response {F : Type*} [Field F] (u : F) : F :=
  (e : F) + ((u - (a : F)) * (u - 3 / 20)) / (8 * denominator u)

def v {F : Type*} [Field F] (u : F) : F := (u - (a : F)) / response u
def w {F : Type*} [Field F] (u : F) : F := (a : F) * (1 / response u - 1)
def weight {F : Type*} [Field F] (u : F) : F := 1 + v u + w u
def minusNumerator {F : Type*} [Field F] (u : F) : F := 1 - (a : F) + w u * u / (a : F)

def input {F : Type*} [Field F] (u : F) (x : Fin 3) : F :=
  (![1, v u, w u] : Fin 3 → F) x / weight u

def output {F : Type*} [Field F] (u : F) (y : Fin 2) : F :=
  (![u, minusNumerator u] : Fin 2 → F) y / weight u

private theorem response_bounds {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u : F} (hu : (a : F) < u) : 1 / 2 ≤ response u ∧ response u ≤ 5 / 8 := by
  have ha : (a : F) = 1 / 4 := by norm_num [a]
  have hr : 0 ≤ u - 3 / 20 := by rw [ha] at hu; linarith
  have hd : 0 < denominator u := by unfold denominator; positivity
  have hn : 0 ≤ (u - (a : F)) * (u - 3 / 20) := mul_nonneg (sub_nonneg.mpr hu.le) hr
  have hn' : (u - (a : F)) * (u - 3 / 20) ≤ denominator u := by
    rw [ha, denominator]
    nlinarith
  have hb : (u - (a : F)) * (u - 3 / 20) / (8 * denominator u) ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * denominator u)).mpr
    linarith
  unfold response
  norm_num [e]
  constructor <;> linarith [div_nonneg hn (show 0 ≤ 8 * denominator u by positivity)]

theorem response_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u : F} (hu : (a : F) < u) : 0 < response u :=
  (by norm_num : (0 : F) < 1 / 2).trans_le (response_bounds hu).1

theorem v_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u : F} (hu : (a : F) < u) : 0 < v u :=
  div_pos (sub_pos.mpr hu) (response_pos hu)

theorem w_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u : F} (hu : (a : F) < u) : 0 < w u := by
  apply mul_pos (by norm_num [a])
  apply sub_pos.mpr
  rw [lt_div_iff₀ (response_pos hu), one_mul]
  exact (response_bounds hu).2.trans_lt (by norm_num)

theorem weight_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u : F} (hu : (a : F) < u) : 0 < weight u := by
  unfold weight
  linarith [v_pos hu, w_pos hu]

theorem v_response {F : Type*} [Field F] {u : F} (hf : response u ≠ 0) :
    v u * response u = u - (a : F) := div_mul_cancel₀ _ hf

private theorem v_relation {F : Type*} [Field F] [CharZero F] {u : F} (hf : response u ≠ 0) :
    u - (a : F) + w u * (u - (a : F)) / (a : F) = v u := by
  unfold w v
  have ha : (a : F) ≠ 0 := by norm_num [a]
  field_simp [ha, hf]
  ring

private theorem minusNumerator_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {u : F} (hu : (a : F) < u) : 0 < minusNumerator u := by
  have ha : (0 : F) < (a : F) := by norm_num [a]
  exact add_pos_of_pos_of_nonneg (by norm_num [a])
    (div_nonneg (mul_nonneg (w_pos hu).le (ha.trans hu).le) ha.le)

theorem input_positiveNormalized {I F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (u : I → F) (hu : ∀ i, (a : F) < u i) : PositiveNormalized (fun i => input (u i)) := by
  constructor
  · intro i x
    have hv := v_pos (hu i)
    have hw := w_pos (hu i)
    fin_cases x <;> exact div_pos (by first | exact hv | exact hw | exact zero_lt_one)
      (weight_pos (hu i))
  · intro i
    rw [Fin.sum_univ_three]
    change 1 / weight (u i) + v (u i) / weight (u i) + w (u i) / weight (u i) = 1
    rw [← add_div, ← add_div]
    exact div_self (weight_pos (hu i)).ne'

theorem output_positiveNormalized {I F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (u : I → F) (hu : ∀ i, (a : F) < u i) : PositiveNormalized (fun i => output (u i)) := by
  constructor
  · intro i y
    have hpos : 0 < u i := (by norm_num [a] : (0 : F) < (a : F)).trans (hu i)
    have hminus := minusNumerator_pos (hu i)
    fin_cases y <;> exact div_pos (by first | exact hpos | exact hminus) (weight_pos (hu i))
  · intro i
    have hn : u i + minusNumerator (u i) = weight (u i) := by
      unfold minusNumerator weight
      rw [← v_relation (response_pos (hu i)).ne']
      have ha : (a : F) ≠ 0 := by norm_num [a]
      field_simp [ha]
      ring
    simpa [output, Fin.sum_univ_succ, ← add_div, hn] using div_self (weight_pos (hu i)).ne'

theorem ratCast_input (u : ℚ) (x : Fin 3) :
    ((input u x : ℚ) : ℝ) = input (u : ℝ) x := by
  fin_cases x <;>
    simp [input, weight, w, v, response, denominator, Rat.cast_div, Rat.cast_pow]

theorem ratCast_output (u : ℚ) (y : Fin 2) :
    ((output u y : ℚ) : ℝ) = output (u : ℝ) y := by
  fin_cases y <;>
    simp [output, minusNumerator, weight, w, v, response, denominator, Rat.cast_div, Rat.cast_pow]

def gridNode (k : ℕ) (i : Fin k) : ℚ :=
  3 / 4 + ((i.val + 1 : ℕ) : ℚ) / (2 * (↑k + 1))

theorem gridNode_gt (k : ℕ) (i : Fin k) : a < gridNode k i := by
  unfold gridNode
  have h : 0 ≤ ((i.val + 1 : ℕ) : ℚ) / (2 * (↑k + 1)) := by positivity
  exact (show a < 3 / 4 by norm_num [a]).trans_le (le_add_of_nonneg_right h)

theorem gridNode_injective (k : ℕ) : Function.Injective (gridNode k) := by
  intro i j h
  unfold gridNode at h
  have hd : (2 * ((k : ℚ) + 1)) ≠ 0 := by positivity
  have hij := (div_left_inj' hd).mp (add_left_cancel h)
  apply Fin.ext
  exact Nat.succ.inj (by exact_mod_cast hij)

/-- The classical exclusion needed for the exact bound on every rational finite sample. -/
def ClassicalLowerBound : Prop :=
  ∀ (k n : ℕ) (u : Fin k → ℚ), Function.Injective u → (∀ i, a < u i) →
    ClassicalWitness (Fin n) (fun i x => ((input (u i) x : ℚ) : ℝ))
      (fun i y => ((output (u i) y : ℚ) : ℝ)) → k ≤ 3 * n

end Release010.FixedInstrument
