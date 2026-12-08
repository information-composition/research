import Release007.HarmonicTwist
/-! # All factor-vector slices of a raw isotypic multiplicity block -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {D E I O T : Type*} [Fintype D] [Fintype E] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T]

/-- Select the same factor-basis vector from every raw copy. The new
coordinate type I is the entire multiplicity space. -/
def factorSlice (U : I→Matrix D T ℂ) (l:T) : Matrix D I ℂ := fun a i => U i a l

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
lemma slice_gram_entry (U : I→Matrix D T ℂ) (V : O→Matrix D T ℂ) (k l:T) (i:I) (j:O) :
    ((factorSlice U k)ᴴ*factorSlice V l) i j = ((U i)ᴴ*V j) k l := rfl

theorem factorSlice_isometry (U : I→Matrix D T ℂ) (hU : ∀i j,(U i)ᴴ*U j=if i=j then 1 else 0)
    (l:T) : (factorSlice U l)ᴴ*factorSlice U l=1 := by
  ext i j
  rw [slice_gram_entry,hU]
  by_cases he : i=j <;> simp [he,Matrix.one_apply]

/-- Selecting *all* factors in the group accounts for the entire original
orthogonal projection of that group. -/
theorem factorSlice_complete (U : I→Matrix D T ℂ) :
    ∑l,factorSlice U l*(factorSlice U l)ᴴ = ∑i,U i*(U i)ᴴ := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,factorSlice]
  rw [Finset.sum_comm]

lemma slice_state_entry (U : I→Matrix D T ℂ) (V : O→Matrix D T ℂ) (H : Operator D)
    (k l:T) (i:I) (j:O) :
    ((factorSlice U k)ᴴ*H*factorSlice V l) i j = ((U i)ᴴ*H*V j) k l := rfl

/-- A jointly aligned isotypic group gives the actual scalar identity on the
multiplicity space, not a measurement in the original helper space. -/
theorem factorSlice_scalar (U : I→Matrix D T ℂ) (H : Operator D) (A : Operator T)
    (hU : ∀i j,(U i)ᴴ*H*U j=if i=j then A else 0) (l:T) :
    (factorSlice U l)ᴴ*H*factorSlice U l=A l l • (1:Operator I) := by
  ext i j
  rw [slice_state_entry,hU]
  by_cases he : i=j <;> simp [he,Matrix.one_apply,Matrix.smul_apply]

/-- Actual block expansion in one compatible raw group from a complete-on-
image projection and the Schur coefficients. A single rectangular K gives one
common multiplicity matrix for *every* factor basis label. -/
theorem factorSlice_transport (U : I→Matrix D T ℂ) (V : O→Matrix E T ℂ) (K : Matrix E D ℂ)
    (C : Matrix O I ℂ) (hp : ∀i,(∑o,V o*(V o)ᴴ)*(K*U i)=K*U i)
    (hc : ∀o i,(V o)ᴴ*K*U i=C o i • (1:Operator T)) (l:T) :
    K*factorSlice U l = factorSlice V l*C := by
  have h (i:I) : K*U i=∑o,C o i • V o := by
    rw [←hp i,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro o _
    calc
      _ = V o*((V o)ᴴ*K*U i) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc,Matrix.mul_smul,Matrix.mul_one]
  ext a i
  have he := congrFun (congrFun (h i) a) l
  simpa only [factorSlice,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using he

end Release007.Harmonic
