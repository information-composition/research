import Release007.FreeWords
import Mathlib.Analysis.Matrix.Order

/-! # §5.1: the word-space hopping operators are uniformly strictly positive -/
open scoped Matrix BigOperators ComplexOrder
noncomputable section
namespace Release007.Harmonic
variable {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ}

/-- Truncated left creation on the previously defined finite word Hilbert space. -/
def creation (j : J) : Operator (Word J d) := fun w u => if w.val = j::u.val then 1 else 0

theorem creation_gram (j : J) : (creation (d := d) j)ᴴ * creation j =
    Matrix.diagonal (fun w : Word J d => if w.val.length < d then (1 : ℂ) else 0) := by
  classical
  ext u v
  change (∑ w : Word J d, star (creation j w u) * creation j w v) = _
  by_cases hu : u.val.length < d
  · let child : Word J d := ⟨j::u.val,by simpa using hu⟩
    rw [Finset.sum_eq_single child]
    · by_cases he : u = v
      · subst v
        simp [creation,child,hu]
      · have hw : u.val ≠ v.val := fun e => he (Subtype.ext e)
        simp [child,creation,hw,Matrix.diagonal_apply_ne _ he]
    · intro w _ hw
      have e : w.val ≠ j :: u.val := fun h => hw (Subtype.ext h)
      simp [creation,e]
    · simp
  · have hz (w : Word J d) : w.val ≠ j :: u.val := by
      intro h
      have hlen := w.property
      rw [h,List.length_cons] at hlen
      omega
    simp only [creation,if_neg (hz _),star_zero,zero_mul,Finset.sum_const_zero]
    by_cases he : u = v
    · subst v; simp [hu]
    · simp [Matrix.diagonal_apply_ne _ he]

theorem creation_defect (j : J) :
    ((1 : Operator (Word J d)) - (creation j)ᴴ * creation j).PosSemidef := by
  rw [creation_gram]
  have eq : (1 : Operator (Word J d)) - Matrix.diagonal
      (fun w : Word J d => if w.val.length < d then (1 : ℂ) else 0) =
      Matrix.diagonal (fun w : Word J d => if w.val.length < d then (0 : ℂ) else 1) := by
    ext u v
    by_cases h : u = v
    · subst v; by_cases hl : u.val.length < d <;> simp [hl]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [eq]
  exact Matrix.PosSemidef.diagonal (fun w => by split <;> positivity)

lemma hopping_two_add (j : J) :
    ((1 : Operator (Word J d)) + 1 + (creation j + (creation j)ᴴ)).PosSemidef := by
  let C := creation (d := d) j
  change (1 + 1 + (C + Cᴴ)).PosSemidef
  have e : (1 : Operator (Word J d)) + 1 + (C + Cᴴ) = (1+C)ᴴ*(1+C) + (1-Cᴴ*C) := by
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.add_mul,Matrix.mul_add,
      Matrix.one_mul,Matrix.mul_one]
    abel
  rw [e]
  exact (Matrix.posSemidef_conjTranspose_mul_self (1+C)).add (creation_defect j)

lemma hopping_two_sub (j : J) :
    ((1 : Operator (Word J d)) + 1 - (creation j + (creation j)ᴴ)).PosSemidef := by
  let C := creation (d := d) j
  change (1 + 1 - (C + Cᴴ)).PosSemidef
  have e : (1 : Operator (Word J d)) + 1 - (C + Cᴴ) = (1-C)ᴴ*(1-C) + (1-Cᴴ*C) := by
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one]
    abel
  rw [e]
  exact (Matrix.posSemidef_conjTranspose_mul_self (1-C)).add (creation_defect j)

/-- The same hopping matrix used in each genuine resolvent, at the paper's ε. -/
def hoppingMatrix (j : J) : Operator (Word J d) :=
  1 + (1/4 : ℝ) • (creation j + (creation j)ᴴ)

omit [Fintype J] in
theorem hoppingMatrix_apply (j : J) (w u : Word J d) :
    hoppingMatrix j w u = hopping (1/4 : ℂ) j w u := by
  classical
  unfold hoppingMatrix hopping
  simp only [Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,creation,Matrix.conjTranspose_apply,Complex.real_smul]
  split_ifs <;> norm_num

theorem hoppingMatrix_lower (j : J) :
    (hoppingMatrix (d := d) j - (1/2 : ℝ) • 1).PosSemidef := by
  have h := (hopping_two_add (d := d) j).smul (show 0 ≤ (1/4 : ℝ) by norm_num)
  convert h using 1
  unfold hoppingMatrix
  simp only [smul_add]
  module

theorem hoppingMatrix_upper (j : J) :
    ((3/2 : ℝ) • (1 : Operator (Word J d)) - hoppingMatrix j).PosSemidef := by
  have h := (hopping_two_sub (d := d) j).smul (show 0 ≤ (1/4 : ℝ) by norm_num)
  convert h using 1
  unfold hoppingMatrix
  simp only [smul_sub,smul_add]
  module

theorem hoppingMatrix_pos (j : J) : (hoppingMatrix (d := d) j).PosDef := by
  have h := (Matrix.PosDef.one (n := Word J d) (R := ℂ)).smul (show 0 < (1/2 : ℝ) by norm_num)
  simpa only [add_sub_cancel] using h.add_posSemidef (hoppingMatrix_lower (d := d) j)

end Release007.Harmonic

