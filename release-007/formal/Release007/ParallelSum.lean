import Release007.Foundations
import Mathlib.Analysis.Matrix.Order

/-! # §5.1: exact finite parallel-sum transformer gap and equality case

This is the finite matrix inequality *before* the paper's weighted integral.
We obtain an explicit PSD square remainder, for any noncommuting faithful
matrices and rectangular maps. No commutation of source or target is assumed.
-/
open scoped Matrix BigOperators ComplexOrder
noncomputable section
namespace Release007.Harmonic

variable {J D E : Type*} [Fintype J] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E]

def parallelSum (A : J → Operator D) : Operator D := (∑ j, (A j)⁻¹)⁻¹

def splitMat (A : J → Operator D) (R : Matrix D E ℂ) (j : J) : Matrix D E ℂ :=
  (A j)⁻¹ * (parallelSum A * R)

def splitEnergy (A : J → Operator D) (U : J → Matrix D E ℂ) : Operator E :=
  ∑ j, (U j)ᴴ * A j * U j

theorem inverseSum_pos (A : J → Operator D) (ha : ∀ j, (A j).PosDef) :
    (∑ j, (A j)⁻¹).PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun j _ => (ha j).inv)

theorem parallelSum_pos (A : J → Operator D) (ha : ∀ j, (A j).PosDef) :
    (parallelSum A).PosDef := (inverseSum_pos A ha).inv

omit [Fintype E] [DecidableEq E] in
theorem split_sum (A : J → Operator D) (ha : ∀ j, (A j).PosDef) (R : Matrix D E ℂ) :
    ∑ j, splitMat A R j = R := by
  rw [show (∑ j, splitMat A R j) = (∑ j, (A j)⁻¹) * (parallelSum A * R) from
    (Matrix.sum_mul ..).symm, ← Matrix.mul_assoc]
  rw [parallelSum, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (inverseSum_pos A ha).isUnit),
    Matrix.one_mul]

omit [Nonempty J] [Fintype E] [DecidableEq E] in
theorem split_dual (A : J → Operator D) (ha : ∀ j, (A j).PosDef) (R : Matrix D E ℂ) (j : J) :
    A j * splitMat A R j = parallelSum A * R := by
  rw [splitMat, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (ha j).isUnit),
    Matrix.one_mul]

omit [Nonempty J] [DecidableEq D] [DecidableEq E] in
theorem splitEnergy_nonneg (A : J → Operator D) (ha : ∀ j, (A j).PosSemidef)
    (U : J → Matrix D E ℂ) : (splitEnergy A U).PosSemidef :=
  Matrix.posSemidef_sum _ (fun j _ => (ha j).conjTranspose_mul_mul_same (U j))

omit [Fintype E] [DecidableEq E] in
/-- Exact completion of squares, convenient for equality as well as inequality.
If R is a column, this is the quadratic variational identity (18). -/
theorem parallel_variance (A : J → Operator D) (ha : ∀ j, (A j).PosDef)
    (U : J → Matrix D E ℂ) (R : Matrix D E ℂ) (hu : ∑ j, U j = R) :
    splitEnergy A (fun j => U j - splitMat A R j) =
      splitEnergy A U - Rᴴ * (parallelSum A * R) := by
  let W := splitMat A R
  let M := parallelSum A * R
  have hd (j) : A j * W j = M := split_dual A ha R j
  have ht (j) : (W j)ᴴ * A j = Mᴴ := by
    simpa only [Matrix.conjTranspose_mul, (ha j).isHermitian.eq] using congrArg Matrix.conjTranspose (hd j)
  have hw : ∑ j, W j = R := split_sum A ha R
  have summand (j) :
      (U j - W j)ᴴ * A j * (U j - W j) =
        ((U j)ᴴ * A j * U j - Mᴴ * U j) - ((U j)ᴴ * M - Mᴴ * W j) := by
    simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,ht,
      Matrix.mul_assoc (U j)ᴴ (A j) (W j),hd]
  change (∑ j, (U j - W j)ᴴ * A j * (U j - W j)) = (∑ j, (U j)ᴴ * A j * U j) - Rᴴ * M
  simp_rw [summand]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Matrix.mul_sum,← Matrix.mul_sum,← Matrix.sum_mul,← Matrix.conjTranspose_sum,hu,hw]
  abel

omit [Fintype E] [DecidableEq E] in
/-- Faithful parallel sum on a *true* output split, not an assumed minimizer. -/
theorem parallel_split_energy (A : J → Operator D) (ha : ∀ j, (A j).PosDef)
    (R : Matrix D E ℂ) : splitEnergy A (splitMat A R) = Rᴴ * (parallelSum A * R) := by
  unfold splitEnergy
  simp_rw [Matrix.mul_assoc,split_dual A ha]
  rw [← Matrix.sum_mul, ← Matrix.conjTranspose_sum,split_sum A ha]

section KrausTransformer

variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Pull back the unique optimal output decomposition through a rectangular
Kraus operator, separately at each source flag. -/
def pulledSplit (K : (i : I) → Matrix E (F i) ℂ) (B : J → Operator E)
    (i : I) (j : J) : Matrix (F i) E ℂ := (K i)ᴴ * splitMat B (1 : Operator E) j

def splitDefect (A : (i : I) → J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : J → Operator E) (i : I) (j : J) : Matrix (F i) E ℂ :=
  pulledSplit K B i j - splitMat (A i) (K i)ᴴ j

omit [Fintype I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem pulled_sum (K : (i : I) → Matrix E (F i) ℂ) (B : J → Operator E)
    (hb : ∀ j, (B j).PosDef) (i : I) : ∑ j, pulledSplit K B i j = (K i)ᴴ := by
  unfold pulledSplit
  rw [← Matrix.mul_sum,split_sum B hb, Matrix.mul_one]

omit [∀ i, DecidableEq (F i)] in
theorem pulled_energy_sum (A : (i : I) → J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : J → Operator E) (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j) (hb : ∀ j, (B j).PosDef) :
    ∑ i, splitEnergy (A i) (pulledSplit K B i) = parallelSum B := by
  let W := splitMat B (1 : Operator E)
  have he (i j) : (pulledSplit K B i j)ᴴ * A i j * pulledSplit K B i j =
        (W j)ᴴ * (K i * A i j * (K i)ᴴ) * W j := by
    simp only [pulledSplit,W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  unfold splitEnergy
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (W j)ᴴ * B j * W j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Matrix.sum_mul, ← Matrix.mul_sum,hB]
    _ = _ := by
      simpa only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
        parallel_split_energy B hb (1 : Operator E)

/-- Explicit *unintegrated* PSD transformer gap in §5.1, with genuinely
heterogeneous rectangular source block dimensions. -/
theorem transformer_gap (A : (i : I) → J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : J → Operator E) (ha : ∀ i j, (A i j).PosDef)
    (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j) (hb : ∀ j, (B j).PosDef) :
    parallelSum B - (∑ i, K i * parallelSum (A i) * (K i)ᴴ) =
      ∑ i, splitEnergy (A i) (splitDefect A K B i) := by
  have h (i) : splitEnergy (A i) (splitDefect A K B i) =
      splitEnergy (A i) (pulledSplit K B i) - K i * parallelSum (A i) * (K i)ᴴ := by
    simpa only [splitDefect,Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      parallel_variance (A i) (ha i) _ (K i)ᴴ (pulled_sum K B hb i)
  simp_rw [h]
  rw [Finset.sum_sub_distrib,pulled_energy_sum A K B hB hb]

theorem transformer_positive (A : (i : I) → J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : J → Operator E) (ha : ∀ i j, (A i j).PosDef)
    (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j) (hb : ∀ j, (B j).PosDef) :
    (parallelSum B - (∑ i, K i * parallelSum (A i) * (K i)ᴴ)).PosSemidef := by
  rw [transformer_gap A K B ha hB hb]
  exact Matrix.posSemidef_sum _ (fun i _ => splitEnergy_nonneg _ (fun j => (ha i j).posSemidef) _)

/-- Equality on a single vector forces each rectangular minimizer to agree
on that vector, for *every* branch and denominator, not just their sum. -/
theorem transformer_equality_vectors (A : (i : I) → J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : J → Operator E) (ha : ∀ i j, (A i j).PosDef)
    (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j) (hb : ∀ j, (B j).PosDef)
    (v : E → ℂ) (he : star v ⬝ᵥ ((parallelSum B - (∑ i, K i * parallelSum (A i) * (K i)ᴴ)) *ᵥ v) = 0)
    (i : I) (j : J) :
    (K i)ᴴ *ᵥ (splitMat B 1 j *ᵥ v) = splitMat (A i) (K i)ᴴ j *ᵥ v := by
  let X := splitDefect A K B
  have eg : ∑ i, ∑ j, (star (X i j *ᵥ v) ⬝ᵥ (A i j *ᵥ (X i j *ᵥ v))) = 0 := by
    rw [transformer_gap A K B ha hB hb] at he
    simp only [splitEnergy,Matrix.sum_mulVec,dotProduct_sum] at he
    simpa only [X,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul] using he
  have nn (i j) : 0 ≤ star (X i j *ᵥ v) ⬝ᵥ (A i j *ᵥ (X i j *ᵥ v)) :=
    (ha i j).posSemidef.dotProduct_mulVec_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_nonneg (fun b _ => nn a b))).mp eg i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b (_ : b ∈ Finset.univ) => nn i b)).mp hi j (Finset.mem_univ _)
  have hz : X i j *ᵥ v = 0 := by
    by_contra h
    exact (ne_of_gt ((ha i j).dotProduct_mulVec_pos h)) hj
  exact sub_eq_zero.mp (by simpa only [X,splitDefect,pulledSplit,Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] using hz)

end KrausTransformer
end Release007.Harmonic

