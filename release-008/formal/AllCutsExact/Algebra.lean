import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Matrix and all-orders algebra for §2 of the exact all-bipartition theorem.
This file proves the stated lemmas, not the paper's final general-rank bound. -/
namespace ICLab.AllCuts
open scoped Matrix BigOperators

/-- Rank cannot increase under simultaneous restriction or repetition of rows and columns. -/
theorem submatrix_rank_le {K ι κ ι' κ' : Type} [Field K] [Fintype κ]
    [Fintype κ'] (M : Matrix ι κ K) (f : ι' → ι) (g : κ' → κ) :
    (M.submatrix f g).rank ≤ M.rank := by
  rw [← Matrix.eRank_toNat_eq_rank, ← Matrix.eRank_toNat_eq_rank]
  apply ENat.toNat_le_toNat (Matrix.eRank_submatrix_le M f g)
  apply ne_of_lt
  exact M.eRank_le_card_width.trans_lt (by simp [ENat.card_eq_coe_fintype_card])

/-- A rank-deficient square matrix over a field has zero determinant. -/
theorem det_zero_of_rank_lt {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (h : M.rank < Fintype.card ι) : M.det = 0 := by
  by_contra hn
  exact (ne_of_lt h) (M.rank_of_isUnit ((M.isUnit_iff_isUnit_det).2
    (isUnit_iff_ne_zero.mpr hn)))

/-- Every two-by-two coordinate minor vanishes at rank at most one. -/
theorem minor2_eq_of_rank_le_one {K ι κ : Type} [Field K] [Fintype κ]
    (M : Matrix ι κ K) (h : M.rank ≤ 1) (i i' : ι) (j j' : κ) :
    M i j * M i' j' = M i j' * M i' j := by
  let Q := M.submatrix ![i,i'] ![j,j']
  have hQ : Q.rank ≤ 1 := (submatrix_rank_le M _ _).trans h
  have hd : Q.det = 0 := det_zero_of_rank_lt Q (by simpa using Nat.lt_succ_of_le hQ)
  simpa [Q, Matrix.det_fin_two, Matrix.submatrix, sub_eq_zero] using hd

/-- Scalar Schur reconstruction at an arbitrary invertible r×r pivot.
All r+1 rows and columns include the extra row, column and entry in D.
The hypothesis is an actual matrix rank bound, not a supplied zero Schur complement. -/
theorem schur_pivot_entry {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (B : Matrix ι Unit K) (C : Matrix Unit ι K)
    (D : Matrix Unit Unit K) [Invertible A]
    (h : (Matrix.fromBlocks A B C D).rank ≤ Fintype.card ι) :
    D () () = (C * ⅟A * B) () () := by
  have hd : (Matrix.fromBlocks A B C D).det = 0 :=
    det_zero_of_rank_lt _ (by simpa using Nat.lt_succ_of_le h)
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique (D - C * ⅟A * B)] at hd
  have hm := (mul_eq_zero.mp hd).resolve_left (Matrix.isUnit_det_of_invertible A).ne_zero
  exact sub_eq_zero.mp hm

/-- The Schur identity for any selected invertible coordinate minor of an arbitrary
rectangular rank-bounded matrix, without supplying a block-rank hypothesis. -/
theorem coordinate_schur_entry {K ι m n : Type} [Field K] [Fintype ι]
    [DecidableEq ι] [Fintype n] (M : Matrix m n K) (rows : ι → m) (cols : ι → n)
    [Invertible (M.submatrix rows cols)] (h : M.rank ≤ Fintype.card ι) (u : m) (v : n) :
    M u v = ((Matrix.of (fun (_ : Unit) j => M u (cols j)) *
      ⅟(M.submatrix rows cols) * Matrix.of (fun i (_ : Unit) => M (rows i) v)) :
      Matrix Unit Unit K) () () := by
  let A := M.submatrix rows cols
  let B : Matrix ι Unit K := fun i _ => M (rows i) v
  let C : Matrix Unit ι K := fun _ j => M u (cols j)
  let D : Matrix Unit Unit K := fun _ _ => M u v
  have heq : Matrix.fromBlocks A B C D =
      M.submatrix (Sum.elim rows (fun (_ : Unit) => u))
        (Sum.elim cols (fun (_ : Unit) => v)) := by
    ext x y
    cases x <;> cases y <;> rfl
  apply schur_pivot_entry A B C D
  rw [heq]
  exact (submatrix_rank_le _ _ _).trans h

section AllOrders
variable {ι M : Type} [DecidableEq ι] [Monoid M]
variable (F : Finset ι → M)
variable (split : ∀ a b : Finset ι, Disjoint a b → F (a ∪ b) = F a * F b)
include split

/-- Disjoint split factorization forces pairwise cross-site commutation,
even when matrices from a single site do not commute. -/
theorem singleton_commute (i j : ι) (h : i ≠ j) : Commute (F {i}) (F {j}) := by
  have hd : Disjoint ({i} : Finset ι) {j} := by simp [h]
  change F {i} * F {j} = F {j} * F {i}
  rw [← split _ _ hd, ← split _ _ hd.symm, Finset.union_comm]

/-- Product factorization in every ordering, in a possibly noncommutative monoid. -/
theorem eval_every_order (unit : F ∅ = 1) (sites : List ι) (h : sites.Nodup) :
    F sites.toFinset = (sites.map fun i => F {i}).prod := by
  induction sites with
  | nil => simpa using unit
  | cons i rest ih =>
    have hi : i ∉ rest.toFinset := by simpa using (List.nodup_cons.mp h).1
    have hd : Disjoint ({i} : Finset ι) rest.toFinset := by simpa using hi
    rw [List.toFinset_cons, ← Finset.singleton_union, split _ _ hd]
    simp [ih (List.nodup_cons.mp h).2]
end AllOrders
end ICLab.AllCuts
