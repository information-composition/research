import CatalystSize.FixedInstrumentClassical
import Mathlib.Analysis.Matrix.Order

/-! # A single instrument for all classical label budgets -/

open scoped ComplexOrder Matrix Kronecker

noncomputable section
namespace Release010.FixedInstrument

open Ternary (QubitMap sigma)

def effect : Qubit := !![(e : ℂ), (nu : ℂ); (nu : ℂ), (e : ℂ)]

def phaseUnitary : Qubit := Matrix.diagonal (![1, rawPhase] : Fin 2 → ℂ)

def conjugateBy (U : Qubit) : QubitMap :=
  (LinearMap.mulRight ℂ Uᴴ).comp (LinearMap.mulLeft ℂ U)

def rotate : QubitMap := conjugateBy phaseUnitary

def measurePrepare (F : Qubit) : QubitMap :=
  ((Matrix.traceLinearMap (α := ℂ) (n := Fin 2) (R := ℂ)).comp
    (LinearMap.mulLeft ℂ F)).smulRight sigma

/-- The two outcomes are plus and minus, in that order. -/
def branch : Fin 2 → Fin 3 → QubitMap :=
  ![![(a : ℂ) • rotate, measurePrepare effect, 0],
    ![(1 - (a : ℂ)) • LinearMap.id, measurePrepare (1 - effect), rotate]]

@[simp] theorem conjugateBy_apply (U Z : Qubit) : conjugateBy U Z = U * Z * Uᴴ := rfl

@[simp] theorem measurePrepare_apply (F Z : Qubit) :
    measurePrepare F Z = (F * Z).trace • sigma := rfl

private theorem choi_conjugateBy (U : Qubit) :
    choi (conjugateBy U) =
      Matrix.vecMulVec (fun ij => U ij.2 ij.1) (star (fun ij => U ij.2 ij.1)) := by
  ext ⟨i, j⟩ ⟨l, k⟩
  fin_cases i <;> fin_cases l <;>
    simp [choi, Matrix.vecMulVec, Matrix.mul_apply, Matrix.single_apply]

private theorem choi_measurePrepare (F : Qubit) :
    choi (measurePrepare F) = Fᵀ ⊗ₖ sigma := by
  ext ⟨i, j⟩ ⟨l, k⟩
  have htrace : (F * Matrix.single i l (1 : ℂ)).trace = F l i := by
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, mul_ite]
  simp [choi, htrace]

private theorem choi_smul (c : ℂ) (A : QubitMap) :
    choi (c • A) = c • choi A := rfl

private theorem choi_id : choi (LinearMap.id : QubitMap) = choi (conjugateBy 1) := by
  congr 1
  ext Z i j
  simp

/-- The two-by-two Gram decomposition used for the stationary floor. -/
private theorem quarter_psd (z : ℂ) (hz : Complex.normSq z ≤ 1 / 16) :
    (!![1 / 4, z; star z, 1 / 4] : Qubit).PosSemidef := by
  let b : Fin 2 → ℂ := ![1 / 2, 2 * star z]
  let d : Fin 2 → ℂ := ![0, ((1 / 4 - 4 * Complex.normSq z : ℝ) : ℂ)]
  have hdiag : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact le_rfl
    · have hd : 0 ≤ 1 / 4 - 4 * Complex.normSq z := by linarith
      exact Complex.nonneg_iff.mpr ⟨hd, rfl⟩
  have hmul : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    change star (2 : ℂ) = 2
    apply Complex.ext <;> norm_num
  have hgram : (!![1 / 4, z; star z, 1 / 4] : Qubit) =
      Matrix.vecMulVec b (star b) + Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, b, d, htwo] <;>
      ring_nf
    linear_combination 4 * hmul.symm
  rw [hgram]
  exact (Matrix.posSemidef_vecMulVec_self_star b).add hdiag

private theorem half_psd (z : ℂ) (hz : Complex.normSq z ≤ 1 / 16) :
    (!![1 / 2, z; star z, 1 / 2] : Qubit).PosSemidef := by
  convert (quarter_psd z hz).add
    (Matrix.PosSemidef.one.smul (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ 1 / 4)) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

private theorem sigma_psd : sigma.PosSemidef := by
  convert half_psd (1 / 4) (by norm_num [Complex.normSq_apply]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sigma]

private theorem effect_psd : effectᵀ.PosSemidef := by
  convert half_psd (1 / 4) (by norm_num [Complex.normSq_apply]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [effect, e, nu]

private theorem complement_psd : (1 - effect)ᵀ.PosSemidef := by
  convert half_psd (-(1 / 4)) (by norm_num [Complex.normSq_apply]) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [effect, e, nu, Matrix.one_apply]

theorem branch_choi_psd (y : Fin 2) (x : Fin 3) : (choi (branch y x)).PosSemidef := by
  have hrotate : (choi rotate).PosSemidef := by
    rw [rotate, choi_conjugateBy]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hid : (choi (LinearMap.id : QubitMap)).PosSemidef := by
    rw [choi_id, choi_conjugateBy]
    exact Matrix.posSemidef_vecMulVec_self_star _
  fin_cases y <;> fin_cases x
  · change (choi ((a : ℂ) • rotate)).PosSemidef
    rw [choi_smul]
    exact hrotate.smul (by norm_num [a, Complex.nonneg_iff])
  · change (choi (measurePrepare effect)).PosSemidef
    rw [choi_measurePrepare]
    exact effect_psd.kronecker sigma_psd
  · exact Matrix.PosSemidef.zero
  · change (choi ((1 - (a : ℂ)) • (LinearMap.id : QubitMap))).PosSemidef
    rw [choi_smul]
    exact hid.smul (by norm_num [a, Complex.nonneg_iff, Complex.sub_re, Complex.sub_im])
  · change (choi (measurePrepare (1 - effect))).PosSemidef
    rw [choi_measurePrepare]
    exact complement_psd.kronecker sigma_psd
  · exact hrotate

private theorem phaseUnitary_star_mul : phaseUnitaryᴴ * phaseUnitary = 1 := by
  rw [phaseUnitary, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    fin_cases i
    · simp
    · change (starRingEnd ℂ) rawPhase * rawPhase = 1
      rw [mul_comm, Complex.mul_conj, rawPhase_normSq, Complex.ofReal_one]
  · simp [hij]

private theorem rotate_trace (Z : Qubit) : (rotate Z).trace = Z.trace := by
  rw [rotate, conjugateBy_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    phaseUnitary_star_mul, one_mul]

private theorem sigma_trace : sigma.trace = 1 := by
  norm_num [sigma, Matrix.trace, Fin.sum_univ_succ]

theorem branch_trace_preserving (x : Fin 3) (Z : Qubit) :
    ∑ y, (branch y x Z).trace = Z.trace := by
  fin_cases x
  · simp [Fin.sum_univ_succ, branch, Matrix.trace_smul, rotate_trace]
    ring
  · simp [Fin.sum_univ_succ, branch, Matrix.trace_smul, sigma_trace, sub_mul, Matrix.trace_sub]
  · simp [Fin.sum_univ_succ, branch, rotate_trace]

private def offDiagonal (u : ℝ) : ℂ :=
  ⟨(u - (a : ℝ)) * (u - 3 / 20) / (4 * denominator u),
    -(u - (a : ℝ)) / (20 * denominator u)⟩

/-- The resolvent density in explicit coordinates. -/
def state (u : ℝ) : Qubit :=
  !![1 / 2, offDiagonal u; star (offDiagonal u), 1 / 2]

theorem state_trace (u : ℝ) : (state u).trace = 1 := by
  norm_num [state, Matrix.trace, Fin.sum_univ_succ]

private theorem normSq_offDiagonal {u : ℝ} (hu : (a : ℝ) < u) :
    Complex.normSq (offDiagonal u) ≤ 1 / 16 := by
  have hd : 0 < denominator u := by unfold denominator; positivity
  have hn : Complex.normSq (offDiagonal u) = (u - (a : ℝ)) ^ 2 / (16 * denominator u) := by
    simp only [Complex.normSq_apply, offDiagonal]
    field_simp [hd.ne']
    unfold denominator
    ring
  rw [hn, div_le_iff₀ (by positivity)]
  unfold denominator
  norm_num [a] at hu ⊢
  nlinarith

theorem state_floor {u : ℝ} (hu : (a : ℝ) < u) :
    (state u - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef := by
  convert quarter_psd (offDiagonal u) (normSq_offDiagonal hu) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [state, Matrix.one_apply]

theorem state_posDef {u : ℝ} (hu : (a : ℝ) < u) : (state u).PosDef := by
  have hI : ((1 / 4 : ℂ) • (1 : Qubit)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num [Complex.lt_def])
  convert Matrix.PosDef.posSemidef_add (state_floor hu) hI using 1
  abel

private theorem state_pencil (u : ℝ) :
    (u : ℂ) • state u - (a : ℂ) • rotate (state u) = ((u : ℂ) - (a : ℂ)) • sigma := by
  have hd : denominator u ≠ 0 := by unfold denominator; positivity
  ext i j
  simp only [rotate, conjugateBy_apply, phaseUnitary, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [state, sigma, offDiagonal, rawPhase, a, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] <;>
    field_simp [hd] <;> (try unfold denominator) <;> ring

private theorem trace_effect_state (u : ℝ) : (effect * state u).trace = ((response u : ℝ) : ℂ) := by
  have hd : denominator u ≠ 0 := by unfold denominator; positivity
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, effect, state, offDiagonal,
      response, a, e, nu, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  field_simp [hd]
  ring

private theorem plus_product {u : ℝ} (hu : (a : ℝ) < u) :
    (a : ℂ) • rotate (state u) + ((v u : ℝ) : ℂ) • measurePrepare effect (state u) =
      (u : ℂ) • state u := by
  have hv : ((v u : ℝ) : ℂ) * ((response u : ℝ) : ℂ) = (u : ℂ) - (a : ℂ) := by
    exact_mod_cast v_response (response_pos hu).ne'
  rw [measurePrepare_apply, trace_effect_state, smul_smul, hv, ← state_pencil]
  abel

private theorem minus_product {u : ℝ} (hu : (a : ℝ) < u) :
    (1 - (a : ℂ)) • state u + ((v u : ℝ) : ℂ) • measurePrepare (1 - effect) (state u) +
      ((w u : ℝ) : ℂ) • rotate (state u) = ((minusNumerator u : ℝ) : ℂ) • state u := by
  have ha : (a : ℂ) ≠ 0 := by norm_num [a]
  have htrace : ((1 - effect) * state u).trace = 1 - ((response u : ℝ) : ℂ) := by
    rw [sub_mul, one_mul, Matrix.trace_sub, state_trace, trace_effect_state]
  have hv : (((v u : ℝ) : ℂ) * (1 - ((response u : ℝ) : ℂ))) =
      ((w u : ℝ) : ℂ) / (a : ℂ) * ((u : ℂ) - (a : ℂ)) := by
    push_cast [v, w]
    have hf : ((response u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (response_pos hu).ne'
    field_simp [ha, hf]
  rw [measurePrepare_apply, htrace, smul_smul, hv, ← smul_smul, ← state_pencil]
  simp only [smul_sub, smul_smul]
  rw [div_mul_cancel₀ _ ha]
  simp only [minusNumerator]
  push_cast
  module

theorem branch_product {u : ℝ} (hu : (a : ℝ) < u) (y : Fin 2) :
    ∑ x, ((input u x : ℝ) : ℂ) • branch y x (state u) = ((output u y : ℝ) : ℂ) • state u := by
  fin_cases y
  · have h := congrArg (fun Z : Qubit => (((weight u : ℝ) : ℂ)⁻¹) • Z) (plus_product hu)
    simp only [smul_add, smul_smul] at h
    simpa [Fin.sum_univ_succ, input, output, branch, div_eq_inv_mul, smul_smul, mul_assoc] using h
  · have h := congrArg (fun Z : Qubit => (((weight u : ℝ) : ℂ)⁻¹) • Z) (minus_product hu)
    simp only [smul_add, smul_smul] at h
    simpa [Fin.sum_univ_succ, input, output, branch, div_eq_inv_mul, smul_smul,
      mul_assoc, add_assoc] using h

/-- Every real node above the endpoint admits the same faithful qubit instrument. -/
def quantumWitness {I : Type*} (u : I → ℝ) (hu : ∀ i, (a : ℝ) < u i) :
    FaithfulQubitWitness (fun i => input (u i)) (fun i => output (u i)) where
  state i := state (u i)
  outcome := branch
  state_pos i := state_posDef (hu i)
  state_trace i := state_trace (u i)
  completely_positive := branch_choi_psd
  trace_preserving := branch_trace_preserving
  product_return i := branch_product (hu i)

#print axioms quantumWitness

/-- The same branch maps act on the rational experiments, viewed over the reals. -/
def rationalWitness {I : Type*} (u : I → ℚ) (hu : ∀ i, a < u i) :
    FaithfulQubitWitness (fun i x => ((input (u i) x : ℚ) : ℝ))
      (fun i y => ((output (u i) y : ℚ) : ℝ)) where
  state i := state (u i : ℝ)
  outcome := branch
  state_pos i := state_posDef (show (a : ℝ) < (u i : ℝ) by exact_mod_cast hu i)
  state_trace i := state_trace (u i : ℝ)
  completely_positive := branch_choi_psd
  trace_preserving := branch_trace_preserving
  product_return i y := by
    simp only [ratCast_input, ratCast_output]
    exact branch_product (show (a : ℝ) < (u i : ℝ) by exact_mod_cast hu i) y

end Release010.FixedInstrument

namespace Release010

open FixedInstrument

/-- Every finite rational sample has the fixed instrument and classical label bounds. -/
theorem FixedInstrument.rational_experiment {k : ℕ} (u : Fin k → ℚ)
    (hinj : Function.Injective u) (hu : ∀ i, a < u i) :
    let p := fun i => input (u i)
    let q := fun i => output (u i)
    PositiveNormalized p ∧ PositiveNormalized q ∧
    (∃ W : FaithfulQubitWitness (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)),
      W.outcome = branch ∧ ∀ i, (W.state i - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef) ∧
    (∀ n, ClassicalWitness (Fin n) (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)) →
      k ≤ 3 * n) ∧
    Nonempty (ClassicalWitness (Fin k) (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ))) := by
  intro p q
  have hr : ∀ i, (a : ℝ) < (u i : ℝ) := fun i => by exact_mod_cast hu i
  refine ⟨input_positiveNormalized u hu, output_positiveNormalized u hu,
    ⟨rationalWitness u hu, rfl, fun i => state_floor (hr i)⟩,
    fun n => classical_lower_bound k n u hinj hu, ?_⟩
  simpa only [p, q, ratCast_input, ratCast_output] using
    (Nonempty.intro (classicalTag (input_positiveNormalized _ hr)
      (output_positiveNormalized _ hr)))

/-- The instrument is quantified before the classical label budget. -/
def FixedInstrumentUnbounded : Prop :=
  ∃ A : Fin 2 → Fin 3 → Module.End ℂ Qubit,
    (∀ y x, (choi (A y x)).PosSemidef) ∧
    (∀ x (Z : Qubit), ∑ y, (A y x Z).trace = Z.trace) ∧
    ∀ m : ℕ, 1 ≤ m →
      ∃ (p : Fin (3 * m + 1) → Fin 3 → ℚ) (q : Fin (3 * m + 1) → Fin 2 → ℚ),
        PositiveNormalized p ∧ PositiveNormalized q ∧
        (∃ W : FaithfulQubitWitness (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)),
          W.outcome = A) ∧
        (∀ n : ℕ, n ≤ m →
          IsEmpty (ClassicalWitness (Fin n) (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))) ∧
        Nonempty (ClassicalWitness (Fin (3 * m + 1))
          (fun i x => (p i x : ℝ)) (fun i y => (q i y : ℝ)))

theorem fixed_instrument_unbounded : FixedInstrumentUnbounded := by
  refine ⟨branch, FixedInstrument.branch_choi_psd, FixedInstrument.branch_trace_preserving,
    fun m _ => ?_⟩
  let u := FixedInstrument.gridNode (3 * m + 1)
  have hu : ∀ i, a < u i := FixedInstrument.gridNode_gt _
  obtain ⟨hp, hq, ⟨W, hW, _⟩, hlower, hupper⟩ :=
    FixedInstrument.rational_experiment u (FixedInstrument.gridNode_injective _) hu
  refine ⟨fun i => input (u i), fun i => output (u i), hp, hq, ⟨W, hW⟩, ?_, hupper⟩
  intro n hn
  exact ⟨fun V => by have := hlower n V; omega⟩

#print axioms FixedInstrument.rational_experiment
#print axioms fixed_instrument_unbounded

end Release010
