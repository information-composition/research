import Powers
import Mathlib.Analysis.Matrix.Order

/-! Positive conditional matrices imply the column hypotheses of the packing proof. -/
noncomputable section
namespace ReleaseOne

open Matrix
open scoped InnerProductSpace BigOperators ComplexOrder Matrix MatrixOrder

variable {V H : Type*} [Fintype V] [Fintype H]

/-- A joint conditional matrix for each message and input. All messages have the
same marginal ρ. A confusable pair for distinct messages must have zero product. -/
structure MatrixCode (conf : V → V → Prop) (m : ℕ) (T : Fin m → V → Matrix H H ℂ)
    (ρ : Matrix H H ℂ) : Prop where
  positive : ∀ i u, (T i u).PosSemidef
  marginal_positive : ρ.PosSemidef
  normalized : ρ.trace = 1
  marginal : ∀ i, ∑ u, T i u = ρ
  disjoint : ∀ i j, i ≠ j → ∀ u v, conf u v → T i u * T j v = 0

private def column (M : Matrix H H ℂ) (b : H) : EuclideanSpace ℂ H :=
  WithLp.toLp 2 (fun a => M a b)

private theorem column_inner (M N : Matrix H H ℂ) (a b : H) :
    ⟪column M a, column N b⟫_ℂ = (Mᴴ * N) a b := by
  simp only [column, PiLp.inner_apply, RCLike.inner_apply', Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]

private theorem energy_gram (M : Matrix H H ℂ) :
    energy (column M) = (M * Mᴴ).trace.re := by
  rw [Matrix.trace_mul_comm]
  unfold energy Matrix.trace
  simp only [Complex.re_sum, Matrix.diag_apply, ← column_inner]
  exact Finset.sum_congr rfl (fun i _ => norm_sq_eq_re_inner (𝕜 := ℂ) (column M i))

private def form (x : EuclideanSpace ℂ H) (M : Matrix H H ℂ) : ℝ :=
  let X : Matrix H Unit ℂ := fun i _ => x i
  ((Xᴴ * M * X) () ()).re

private theorem form_gram (x : EuclideanSpace ℂ H) (M : Matrix H H ℂ) :
    form x (M * Mᴴ) = ∑ a, ‖⟪x, column M a⟫_ℂ‖ ^ 2 := by
  let X : Matrix H Unit ℂ := fun i _ => x i
  have he (a : H) : (Xᴴ * M) () a = ⟪x, column M a⟫_ℂ := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, mul_comm, X,
      column, RCLike.star_def]
  have h : Xᴴ * (M * Mᴴ) * X = (Xᴴ * M) * (Xᴴ * M)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  change ((Xᴴ * (M * Mᴴ) * X) () ()).re = _
  rw [h]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, he, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem form_sum (x : EuclideanSpace ℂ H) (M : V → Matrix H H ℂ) :
    form x (∑ u, M u) = ∑ u, form x (M u) := by
  simp [form, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]

private theorem gram_factor {M : Matrix H H ℂ} (h : M.PosSemidef) :
    ∃ L : Matrix H H ℂ, L * Lᴴ = M := by
  classical
  obtain ⟨S, hS⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr h))
  exact ⟨Sᴴ, by simpa [Matrix.star_eq_conjTranspose] using hS.symm⟩

private theorem positive_mul_zero {A B : Matrix H H ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (ht : (A * B).trace = 0) : A * B = 0 := by
  obtain ⟨P, rfl⟩ := gram_factor hA
  obtain ⟨Q, rfl⟩ := gram_factor hB
  have hz : ((Pᴴ * Q) * (Pᴴ * Q)ᴴ).trace = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_cycle']
    simpa only [Matrix.mul_assoc] using ht
  have h := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz
  rw [Matrix.mul_self_mul_conjTranspose_eq_zero, Matrix.self_mul_conjTranspose_mul_eq_zero]
  exact h

/-- A physical two-outcome test accepts all of A and none of B. Their supports
are orthogonal. Zero conditional states are allowed. -/
theorem zero_product_of_perfect_test [DecidableEq H] {A B D : Matrix H H ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hD : D.PosSemidef) (hI : (1 - D).PosSemidef)
    (accept : (A * D).trace = A.trace) (reject : (D * B).trace = 0) : A * B = 0 := by
  have h1 : (A * (1 - D)).trace = 0 := by simp [mul_sub, Matrix.trace_sub, accept]
  have h2 := positive_mul_zero hA hI h1
  rw [mul_sub, mul_one, sub_eq_zero] at h2
  calc
    A * B = (A * D) * B := congrArg (· * B) h2
    _ = 0 := by rw [Matrix.mul_assoc, positive_mul_zero hD hB reject, mul_zero]

/-- Pairwise perfect decoding gives the zero-product matrix model. At a shared
channel output the decoder's effect for message i supplies the pair's test. -/
theorem MatrixCode.of_tests [DecidableEq H] {conf : V → V → Prop} {m : ℕ}
    {T : Fin m → V → Matrix H H ℂ} {ρ : Matrix H H ℂ}
    (pos : ∀ i u, (T i u).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (marginal : ∀ i, ∑ u, T i u = ρ)
    (test : ∀ i j, i ≠ j → ∀ u v, conf u v →
      ∃ D : Matrix H H ℂ, D.PosSemidef ∧ (1 - D).PosSemidef ∧
        (T i u * D).trace = (T i u).trace ∧ (D * T j v).trace = 0) :
    MatrixCode conf m T ρ := by
  refine ⟨pos, hρ, htr, marginal, ?_⟩
  intro i j hij u v huv
  obtain ⟨D, hD, hI, ha, hr⟩ := test i j hij u v huv
  exact zero_product_of_perfect_test (pos i u) (pos j v) hD hI ha hr

/-- Every finite conditional matrix code gives a column code, even for singular ρ. -/
theorem MatrixCode.to_columns {conf : V → V → Prop} {m : ℕ}
    {T : Fin m → V → Matrix H H ℂ} {ρ : Matrix H H ℂ} (code : MatrixCode conf m T ρ) :
    ∃ (z : Fin m → V → H → EuclideanSpace ℂ H) (k : H → EuclideanSpace ℂ H),
      ConditionalCode conf m z k := by
  classical
  choose L hL using fun i u => gram_factor (code.positive i u)
  obtain ⟨K, hK⟩ := gram_factor code.marginal_positive
  refine ⟨fun i u => column (L i u), column K, ?_⟩
  constructor
  · rw [energy_gram, hK, code.normalized, Complex.one_re]
  · intro i x
    simp_rw [← form_gram, hL]
    rw [← form_sum, code.marginal, hK]
  · intro i j hij u v hc a b
    have hz := code.disjoint i j hij u v hc
    rw [← hL i u, ← hL j v, Matrix.mul_self_mul_conjTranspose_eq_zero,
      Matrix.self_mul_conjTranspose_mul_eq_zero] at hz
    rw [column_inner, hz, Matrix.zero_apply]

/-- The all-length estimate with matrices as input. -/
theorem matrix_all_length_bound {conf : V → V → Prop} {R : Type*} [Fintype R] {δ : ℝ}
    (f : Features conf R δ) (hδ : 0 < δ) {n m : ℕ}
    {T : Fin m → (Fin n → V) → Matrix H H ℂ} {ρ : Matrix H H ℂ}
    (code : MatrixCode (WordConf conf n) m T ρ) :
    (m : ℝ) ≤ ((Fintype.card R : ℝ) / δ) ^ n := by
  obtain ⟨z, k, h⟩ := code.to_columns
  exact all_length_bound f hδ h

end ReleaseOne
