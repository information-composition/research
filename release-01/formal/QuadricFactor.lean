import Graph112
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sets

/-! An integer Gram factor for the elliptic quadric. Each pivot entry below
gives a vertex, a pivot divisor, and a positive weight. Elimination produces
candidate coordinates. The kernel then checks their Gram entries directly. -/

namespace Graph112

set_option maxRecDepth 4096

abbrev Vertex := ↥vertices.toFinset

def conf (x y : Vertex) : Prop := x = y ∨ adjacent x.val y.val = true

/-- Positive numerator matrix `8 I - 4 A + J`. -/
def gramEntry (x y : Nat) : Int :=
  if x == y then 9 else if adjacent x y then -3 else 1

def denominator : Nat := 6126120

private def pivots : List (Nat × Int × Nat) := [
  (1,6126120,680680), (3,2722720,136136), (43,2450448,111384),
  (79,2227680,92820), (88,2042040,78540), (121,1884960,67320),
  (157,1750320,58344), (169,1633632,51051), (202,1531530,45045),
  (238,4324320,360360), (259,6126120,875160), (277,3500640,291720),
  (291,4084080,408408), (346,1225224,37128), (394,1113840,30940),
  (427,1021020,26180), (475,942480,22440), (309,2333760,145860),
  (268,3063060,340340), (307,4084080,680680), (355,6126120,2042040)]

private def dot : List Nat → List Int → List Int → Int
  | w :: ws, a :: as, b :: bs => w * a * b + dot ws as bs
  | _, _, _ => 0

private abbrev Row := Nat × List Int

private def extend (state : List Nat × List Row) (step : Nat × Int × Nat) :
    List Nat × List Row :=
  let (ws, rs) := state
  let (pivot, divisor, weight) := step
  let prior := ((rs.find? (fun r => r.1 == pivot)).get!).2
  (weight :: ws, rs.map (fun (x, cs) =>
    let entry := (denominator : Int) * gramEntry x pivot - dot ws cs prior
    (x, entry / divisor :: cs)))

private def generate : List Row :=
  (pivots.foldl extend ([], vertices.map fun x => (x, []))).2

local elab "factorTable%" : term => pure (Lean.toExpr generate)
private def table : List Row := factorTable%
private def weights := (pivots.map fun s => s.2.2).reverse

private theorem table_keys : table.map Prod.fst = vertices := by decide +kernel
private theorem table_shape : table.all (fun a => a.2.length == 21) = true := by decide +kernel

private def validRow (a : Row) : Bool :=
  table.all fun b =>
    dot weights a.2 b.2 == (denominator : Int) * gramEntry a.1 b.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem table_exact : table.all validRow = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem existsRow (u : Vertex) : ∃ cs, (u.val, cs) ∈ table := by
  have h : u.val ∈ table.map Prod.fst := by
    rw [table_keys]
    exact List.mem_toFinset.mp u.property
  obtain ⟨⟨x, cs⟩, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨cs, hx⟩

private noncomputable def coords (u : Vertex) := (existsRow u).choose

private theorem coords_mem (u : Vertex) : (u.val, coords u) ∈ table :=
  (existsRow u).choose_spec

private theorem coords_length (u : Vertex) : (coords u).length = 21 := by
  exact beq_iff_eq.mp (List.all_eq_true.mp table_shape _ (coords_mem u))

private theorem dot_eq_sum {n : Nat} (w : List Nat) (a b : List Int)
    (hw : w.length = n) (ha : a.length = n) (hb : b.length = n) :
    dot w a b = ∑ i : Fin n, (w[i.val]! : Int) * a[i.val]! * b[i.val]! := by
  induction n generalizing w a b with
  | zero =>
    simp_all [dot]
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons w ws =>
      cases a with
      | nil => simp at ha
      | cons a as =>
        cases b with
        | nil => simp at hb
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hw ha hb
          rw [Fin.sum_univ_succ, dot, ih ws as bs hw ha hb]
          rfl

def weight (i : Fin 21) : Nat := weights[i.val]!
noncomputable def coordinate (u : Vertex) (i : Fin 21) : Int := (coords u)[i.val]!

/-- Positive weights and 21 integer coordinates realize the entire Gram matrix. -/
theorem factor_gram (x y : Vertex) :
    ∑ i : Fin 21, (weight i : Int) * coordinate x i * coordinate y i =
      (denominator : Int) * gramEntry x.val y.val := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp table_exact _ (coords_mem x))
    _ (coords_mem y)
  unfold weight coordinate
  rw [← dot_eq_sum weights (coords x) (coords y) (by decide)
      (coords_length x) (coords_length y)]
  exact beq_iff_eq.mp h

theorem weight_positive (i : Fin 21) : 0 < weight i := by
  have h : ∀ j : Fin 21, 0 < weight j := by decide +kernel
  exact h i

#print axioms factor_gram

end Graph112
