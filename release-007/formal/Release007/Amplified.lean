import Release007.ParallelSum
import Release007.WordPositivity
import Release007.HarmonicWords
import Mathlib.Data.Fintype.Option

/-! # §5.1–5.2: the harmonic equality on a vacuum gives ordered words

All amplified operators are the ones in the paper, with word coordinate first.
This file relates the finite CP/parallel-sum equality to the concrete Fock
resolvents; equal quadratic value is required on the specified vector only.
-/
open scoped Matrix BigOperators ComplexOrder Kronecker Topology
open Filter
noncomputable section
namespace Release007.Harmonic

variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {d : ℕ}

def relative (A : Option J → Operator D) (j : J) : Operator D := (A (some j))⁻¹ * A none

def wordFactor (d : ℕ) (r : J → ℝ) : Option J → Operator (Word J d)
  | none => 1
  | some j => ((r j : ℂ) • hoppingMatrix j)⁻¹

def amplified (d : ℕ) (A : Option J → Operator D) (r : J → ℝ) (k : Option J) :
    Operator (Word J d × D) := wordFactor d r k ⊗ₖ A k

def ampliLift (d : ℕ) (L : Matrix E D ℂ) :
    Matrix (Word J d × E) (Word J d × D) ℂ := (1 : Operator (Word J d)) ⊗ₖ L

omit [Fintype J] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma ampliLift_eq (L : Matrix E D ℂ) : ampliLift (J := J) d L = liftMatrix L := by
  ext ⟨w,a⟩ ⟨u,b⟩
  change (1 : Operator (Word J d)) w u * L a b = (if w=u then L a b else 0)
  by_cases h : w=u <;> simp [Matrix.one_apply,h]

lemma scaledHop_pos (j : J) {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) • hoppingMatrix (d := d) j).PosDef :=
  (hoppingMatrix_pos j).smul ((Complex.zero_lt_real).mpr hr)

lemma factor_pos {r : J → ℝ} (hr : ∀ j, 0 < r j) (k : Option J) :
    (wordFactor d r k).PosDef := by
  cases k with
  | none => exact Matrix.PosDef.one
  | some j => exact (scaledHop_pos _ (hr j)).inv

omit [DecidableEq D] in
lemma amplified_pos (A : Option J → Operator D) (ha : ∀ j, (A j).PosDef)
    {r : J → ℝ} (hr : ∀ j, 0 < r j) (k : Option J) : (amplified d A r k).PosDef :=
  (factor_pos hr k).kronecker (ha k)

omit [Fintype D] [DecidableEq D] in
lemma summed_hopping (T : J → Operator D) :
    (∑ j, hoppingMatrix (d := d) j ⊗ₖ T j) = freeMatrix (1/4 : ℂ) T := by
  ext ⟨w,a⟩ ⟨u,b⟩
  simpa only [Matrix.sum_apply,Matrix.kronecker_apply,hoppingMatrix_apply] using
    (freeMatrix_tensor_sum (1/4 : ℂ) T w u a b).symm

/-- A general family of positive r, with no commensurability restrictions. -/
lemma amplified_anchor_rel (A : Option J → Operator D) (ha : ∀ j, (A j).PosDef)
    {r : J → ℝ} (hr : ∀ j, 0 < r j) :
    (∑ k, (amplified d A r k)⁻¹) * amplified d A r none =
      1 + ∑ j, (r j : ℂ) • (hoppingMatrix (d := d) j ⊗ₖ relative A j) := by
  rw [Matrix.sum_mul,Fintype.sum_option]
  have hu := (amplified_pos (d := d) A ha hr none).isUnit
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let R := (r j : ℂ) • hoppingMatrix (d := d) j
  haveI : Invertible R := (scaledHop_pos (d := d) j (hr j)).isUnit.invertible
  change (R⁻¹ ⊗ₖ A (some j))⁻¹ * (1 ⊗ₖ A none) = _
  rw [Matrix.inv_kronecker,Matrix.inv_inv_of_invertible,← Matrix.mul_kronecker_mul, Matrix.mul_one]
  exact Matrix.smul_kronecker ..

/-- Literal inverse (not a series or approximation) on the diagonal ray. -/
theorem amplified_anchor_split (A : Option J → Operator D) (ha : ∀ j, (A j).PosDef)
    {t : ℝ} (ht : 0 < t) :
    splitMat (amplified d A (fun _ => t)) 1 none =
      inversePencil (freeMatrix (d := d) (1/4 : ℂ) (relative A)) t := by
  unfold splitMat parallelSum
  rw [Matrix.mul_one, ← Matrix.mul_inv_rev,amplified_anchor_rel A ha (fun _ => ht)]
  simp only [← Finset.smul_sum,summed_hopping,inversePencil,pencil]

section Flag
variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

omit [Fintype E] [DecidableEq E] [∀ i, DecidableEq (F i)] in
theorem amplified_map (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j)
    (r : J → ℝ) (j : Option J) :
    ∑ i, (ampliLift (J := J) d (K i)) * amplified d (A i) r j * (ampliLift (J := J) d (K i))ᴴ =
      amplified d B r j := by
  unfold ampliLift amplified
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  ext ⟨w,a⟩ ⟨u,b⟩
  rw [← hB j]
  simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum]

def vacuumGap (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (r : J → ℝ) (v : E → ℂ) : ℝ :=
  let u : Word J d × E → ℂ := vacuum v
  (star u ⬝ᵥ ((parallelSum (amplified d B r) -
    ∑ i, ampliLift (J := J) d (K i) * parallelSum (amplified d (A i) r) *
         (ampliLift (J := J) d (K i))ᴴ) *ᵥ u)).re

omit [Fintype J] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma ampliLift_adjoint (L : Matrix E D ℂ) :
    (ampliLift (J := J) d L)ᴴ = liftMatrix Lᴴ := by
  rw [ampliLift, Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  exact ampliLift_eq (d := d) _

omit [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma lift_vacuum (L : Matrix E D ℂ) (v : D → ℂ) :
    liftMatrix (J := J) (d := d) L *ᵥ vacuum v = vacuum (L *ᵥ v) := by
  funext ⟨w,a⟩
  rw [liftMatrix_apply]
  by_cases h : w.val = [] <;> simp [vacuum,h,Matrix.mulVec,dotProduct]

omit [DecidableEq J] [Fintype E] [DecidableEq E] in
lemma splitMat_factor (A : Option J → Operator D) (R : Matrix D E ℂ) (j : Option J) :
    splitMat A R j = splitMat A 1 j * R := by simp [splitMat, Matrix.mul_assoc]

/-- This gap concerns the actual amplified channel in the manuscript. There
is no separately imposed resolvent identity and no global intertwiner input. -/
theorem vacuumGap_nonneg (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j, (A i j).PosDef)
    (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j) (hb : ∀ j, (B j).PosDef)
    {r : J → ℝ} (hr : ∀ j, 0 < r j) (v : E → ℂ) : 0 ≤ vacuumGap (d := d) A K B r v :=
  (Complex.nonneg_iff.mp ((transformer_positive _ _ _ (fun i => amplified_pos (A i) (ha i) hr)
    (amplified_map A K B hB r) (amplified_pos B hb hr)).dotProduct_mulVec_nonneg (vacuum v))).1

theorem vacuumGap_ordered_words (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j, (A i j).PosDef)
    (hB : ∀ j, ∑ i, K i * A i j * (K i)ᴴ = B j) (hb : ∀ j, (B j).PosDef)
    (v : E → ℂ) (h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), vacuumGap (d := d) A K B (fun _ => t) v = 0)
    (i : I) (s : List J) (hs : s.length ≤ d) :
    (K i)ᴴ *ᵥ (wordsMul (relative B) s *ᵥ v) =
      wordsMul (relative (A i)) s *ᵥ ((K i)ᴴ *ᵥ v) := by
  have ray : RayEq (freeMatrix (d := d) (1/4 : ℂ) (relative B))
      (freeMatrix (d := d) (1/4 : ℂ) (relative (A i))) (liftMatrix (K i)ᴴ) (vacuum v)
      (vacuum ((K i)ᴴ *ᵥ v)) := by
    filter_upwards [h0,self_mem_nhdsWithin] with t he ht
    have hp : 0 < t := ht
    let r := fun _ : J => t
    have hh := transformer_equality_vectors _ _ _ (fun k => amplified_pos (d := d) (A k) (ha k) (fun _ => hp))
      (amplified_map A K B hB r) (amplified_pos B hb (fun _ => hp)) (vacuum v) ?_ i none
    · rw [splitMat_factor _ (ampliLift (J := J) d (K i))ᴴ none,
        ← Matrix.mulVec_mulVec,ampliLift_adjoint,lift_vacuum,amplified_anchor_split B hb hp,
        amplified_anchor_split (A i) (ha i) hp] at hh
      exact hh
    · apply Complex.ext he
      exact (Complex.nonneg_iff.mp ((transformer_positive _ _ _
        (fun k => amplified_pos (d := d) (A k) (ha k) (fun _ => hp))
        (amplified_map A K B hB r) (amplified_pos B hb (fun _ => hp))).dotProduct_mulVec_nonneg (vacuum v))).2.symm
  have hx := ordered_word_intertwining (d := d) (1/4 : ℂ) (by norm_num) (relative B)
    (relative (A i)) (fun _ => 1) (K i)ᴴ v ((K i)ᴴ *ᵥ v) (by simpa using ray) s hs
  simpa using hx

end Flag
end Release007.Harmonic

