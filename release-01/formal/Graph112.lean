import Lean

/-! # The 112-point elliptic quadric over the field with three elements

A natural number below 729 encodes six base-three coordinates. We retain the
isotropic representatives whose first nonzero coordinate is one. The public
counts below count points in this list using the polar equation directly.
-/

namespace Graph112

/-- Read the base-three digit at place value `place`. -/
def digit (x place : Nat) : Nat := x / place % 3

def quadratic (x : Nat) : Nat :=
  (digit x 1 * digit x 3 + digit x 9 * digit x 27 +
    digit x 81 ^ 2 + digit x 243 ^ 2) % 3

def normalized (x : Nat) : Bool :=
  ([1, 3, 9, 27, 81, 243].map (digit x)).find? (· != 0) == some 1

def vertices : List Nat :=
  (List.range 729).filter fun x => normalized x && quadratic x == 0

def polar (x y : Nat) : Nat :=
  (digit x 1 * digit y 3 + digit x 3 * digit y 1 +
    digit x 9 * digit y 27 + digit x 27 * digit y 9 +
    2 * (digit x 81 * digit y 81) + 2 * (digit x 243 * digit y 243)) % 3

def adjacent (x y : Nat) : Bool := x != y && polar x y == 0

theorem loopless (x : Nat) : adjacent x x = false := by simp [adjacent]

theorem symmetric (x y : Nat) : adjacent x y = adjacent y x := by
  have h : polar x y = polar y x := by
    simp only [polar, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  simp only [adjacent, h, bne_comm]

theorem vertices_nodup : vertices.Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

theorem vertex_count : vertices.length = 112 := by decide +kernel

/-- Store one incidence bit in each base-128 digit. -/
private def pack (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ 7 * pack p xs + (p x).toNat

private theorem pack_digits (a b : Nat) (x y : Bool) :
    (2 ^ 7 * a + x.toNat) &&& (2 ^ 7 * b + y.toNat) =
      2 ^ 7 * (a &&& b) + (x && y).toNat := by
  have small (t : Bool) : t.toNat < 2 ^ 7 := by cases t <;> decide
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (small _) j]
  by_cases h : j < 7
  · cases x <;> cases y <;> simp [h]
  · simp [h]

private theorem pack_inter (p q : Nat → Bool) (xs : List Nat) :
    pack p xs &&& pack q xs = pack (fun x => p x && q x) xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp only [pack, pack_digits, ih]

/-- The sum of at most 112 binary digits is recovered modulo 127. -/
private theorem pack_count_mod (p : Nat → Bool) (xs : List Nat) :
    pack p xs % 127 = xs.countP p % 127 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pack, List.countP_cons]
    change (128 * pack p xs + (p x).toNat) % 127 = _
    have h : (128 * pack p xs) % 127 = pack p xs % 127 := by omega
    cases hp : p x <;> simp [Nat.add_mod, h, ih]

private theorem unpack (p : Nat → Bool) :
    pack p vertices % 127 = vertices.countP p := by
  rw [pack_count_mod, Nat.mod_eq_of_lt]
  have h := List.countP_le_length (p := p) (l := vertices)
  rw [vertex_count] at h
  omega

local elab "quadricVertices%" : term => pure (Lean.toExpr vertices)
private def pts : List Nat := quadricVertices%
private theorem pts_correct : vertices = pts := by decide +kernel

private def row (x : Nat) : Nat × Nat := (x, pack (adjacent x) pts)

/- The elaborator supplies literal data for quick lookup. The kernel checks
both the data against the equation and the counts against the data. -/
local elab "quadricRows%" : term => pure (Lean.toExpr (vertices.map row))
private def rows : List (Nat × Nat) := quadricRows%

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rows_correct : vertices.map row = rows := by
  rw [pts_correct]
  decide +kernel

private def expected (x y : Nat) : Nat :=
  if x == y then 30 else if adjacent x y then 2 else 10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem table_checked :
    rows.all (fun a => rows.all (fun b =>
      (a.2 &&& b.2) % 127 == expected a.1 b.1)) = true := by decide +kernel

/-- Count the common neighbors directly from coordinates, including the
diagonal case where the count is the degree. -/
theorem common_neighbors {x y : Nat} (hx : x ∈ vertices) (hy : y ∈ vertices) :
    vertices.countP (fun z => adjacent x z && adjacent y z) =
      if x = y then 30 else if adjacent x y then 2 else 10 := by
  have mem_row {u : Nat} (hu : u ∈ vertices) : row u ∈ rows :=
    rows_correct ▸ List.mem_map_of_mem hu
  have h := List.all_eq_true.mp (List.all_eq_true.mp table_checked (row x) (mem_row hx))
    (row y) (mem_row hy)
  simpa only [row, ← pts_correct, pack_inter, unpack, beq_iff_eq, expected] using h

theorem degree {x : Nat} (hx : x ∈ vertices) : vertices.countP (adjacent x) = 30 := by
  simpa using common_neighbors hx hx

/-- Entrywise adjacency-matrix identity `A² + 8 A = 20 I + 10 J`. -/
theorem adjacency_square {x y : Nat} (hx : x ∈ vertices) (hy : y ∈ vertices) :
    vertices.countP (fun z => adjacent x z && adjacent z y) +
      8 * (adjacent x y).toNat = (if x = y then 20 else 0) + 10 := by
  have h : (fun z => adjacent x z && adjacent z y) =
      (fun z => adjacent x z && adjacent y z) :=
    funext fun z => congrArg (fun b => adjacent x z && b) (symmetric z y)
  rw [h, common_neighbors hx hy]
  by_cases eq : x = y
  · subst y
    simp [loopless]
  · cases edge : adjacent x y <;> simp [eq]

#print axioms vertex_count
#print axioms vertices_nodup
#print axioms adjacency_square
#print axioms common_neighbors
#print axioms degree

end Graph112
