import Graph112
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Lovász number of the 112-point elliptic quadric

We use the real trace-one positive semidefinite program. Adjacent vertices
have zero entries. The objective is the sum of all entries.
-/

noncomputable section
namespace QuadricTheta

attribute [local irreducible] Graph112.vertices

open Graph112 Matrix
open scoped BigOperators Matrix

abbrev V := ↥Graph112.vertices.toFinset
abbrev Mat := Matrix V V ℝ

private theorem mem (v : V) : v.val ∈ vertices := List.mem_toFinset.mp v.property

private theorem cardV : vertices.toFinset.card = 112 := by
  rw [List.toFinset_card_of_nodup vertices_nodup, vertex_count]

private def A : Mat := fun i j => if adjacent i.val j.val then 1 else 0
private def J : Mat := fun _ _ => 1

private theorem sum_indicator (p : Nat → Bool) :
    (∑ i : V, (if p i.val then (1 : ℝ) else 0)) = (vertices.countP p : ℝ) := by
  rw [Finset.sum_coe_sort vertices.toFinset (fun x => if p x then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← List.toFinset_filter, List.toFinset_card_of_nodup (vertices_nodup.filter _),
    List.countP_eq_length_filter]

private theorem row_sum (i : V) : ∑ j, A i j = 30 := by
  change (∑ j : V, if adjacent i.val j.val then (1 : ℝ) else 0) = _
  rw [sum_indicator, degree (mem i)]
  norm_num

private theorem A_symm (i j : V) : A i j = A j i := by simp only [A, symmetric i.val j.val]

private theorem A_sq : A * A = (20 : ℝ) • (1 : Mat) - (8 : ℝ) • A + (10 : ℝ) • J := by
  ext i j
  have h := common_neighbors (mem i) (mem j)
  have prod (k : V) : A i k * A k j =
      (if (adjacent i.val k.val && adjacent j.val k.val) then (1 : ℝ) else 0) := by
    rw [A_symm k j]
    cases h₁ : adjacent i.val k.val <;> cases h₂ : adjacent j.val k.val <;> simp [A, h₁, h₂]
  rw [Matrix.mul_apply]
  simp_rw [prod]
  rw [sum_indicator (fun z => adjacent i.val z && adjacent j.val z), h]
  by_cases e : i = j
  · subst j
    norm_num [A, J, loopless]
  · have ne : i.val ≠ j.val := fun q => e (Subtype.ext q)
    cases a : adjacent i.val j.val <;> norm_num [A, J, Matrix.one_apply, e, ne, a]

private theorem AJ : A * J = (30 : ℝ) • J := by
  ext i j
  simpa [Matrix.mul_apply, J] using row_sum i

private theorem JA : J * A = (30 : ℝ) • J := by
  ext i j
  simpa [Matrix.mul_apply, J, A_symm _ j] using row_sum j

private theorem JJ : J * J = (112 : ℝ) • J := by
  ext i j
  simp [Matrix.mul_apply, J, cardV]

private def comb (a b c : ℝ) : Mat := a • (1 : Mat) + b • A + c • J

private theorem comb_star (a b c : ℝ) : (comb a b c)ᴴ = comb a b c := by
  ext i j
  simp [Matrix.conjTranspose_apply, comb, Matrix.one_apply, A_symm j i, eq_comm, J]

private theorem comb_square (a b c : ℝ) :
    comb a b c * comb a b c =
      comb (a^2 + 20*b^2) (2*a*b - 8*b^2) (2*a*c + 10*b^2 + 60*b*c + 112*c^2) := by
  simp only [comb, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, A_sq, AJ, JA, JJ]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/- The matrix R gives the primal certificate. The dual slack is S. Both
are positive scalar multiples of their own squares. -/
private def R : Mat := comb 2 (-1) (1/4)
private def S : Mat := comb 28 (14/5) (-1)
private def primal : Mat := (1/336 : ℝ) • comb 2 (-1) 1

private theorem R_square : R * R = (12 : ℝ) • R := by
  rw [R, comb_square]
  ext i j
  simp only [comb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem S_square : S * S = (168/5 : ℝ) • S := by
  rw [S, comb_square]
  ext i j
  simp only [comb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem scaled_square_psd (M : Mat) (c : ℝ) (hc : 0 < c)
    (hs : Mᴴ = M) (h : M * M = c • M) : M.PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self M
  rw [hs, h] at hp
  simpa [smul_smul, ne_of_gt hc] using hp.smul (inv_nonneg.mpr hc.le)

private theorem primal_psd : primal.PosSemidef := by
  have hR := scaled_square_psd R 12 (by norm_num) (comb_star ..) R_square
  have hJ := scaled_square_psd J 112 (by norm_num) (by ext; simp [J]) JJ
  have h : comb 2 (-1) 1 = R + (3/4 : ℝ) • J := by
    ext i j
    simp only [R, comb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold primal
  rw [h]
  exact (hR.add (hJ.smul (by norm_num : (0 : ℝ) ≤ 3/4))).smul (by norm_num)

/-- Feasible matrices of the trace-one Lovász semidefinite program. -/
def Feasible (X : Mat) : Prop :=
  X.PosSemidef ∧ X.trace = 1 ∧ ∀ i j : V, adjacent i.val j.val = true → X i j = 0

/-- Sum of all entries. -/
def objective (X : Mat) : ℝ := ∑ i, ∑ j, X i j

private theorem objective_trace (X : Mat) : (J * X).trace = objective X := by
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, J, objective] using
    (Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))
      (f := fun i j => X j i))

private theorem trace_J : J.trace = 112 := by simp [Matrix.trace, Matrix.diag, J, cardV]

private theorem primal_feasible : Feasible primal := by
  refine ⟨primal_psd, ?_, ?_⟩
  · have hA : A.trace = 0 := by simp [Matrix.trace, Matrix.diag, A, loopless]
    norm_num [primal, comb, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, cardV, hA, trace_J]
  · intro i j e
    have ne : i ≠ j := by rintro rfl; simp [loopless] at e
    simp [primal, comb, ne, A, J, e]

private theorem primal_value : objective primal = 28 := by
  rw [← objective_trace]
  norm_num [primal, comb, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    JA, JJ, Matrix.trace_add, Matrix.trace_smul, trace_J]

private theorem value_le {X : Mat} (h : Feasible X) : objective X ≤ 28 := by
  obtain ⟨hp, ht, he⟩ := h
  have hAX : (A * X).trace = 0 := by
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro i _
    change (∑ k, A i k * X k i) = 0
    apply Finset.sum_eq_zero
    intro j _
    cases hij : adjacent i.val j.val with
    | false => simp [A, hij]
    | true => simp [A, hij, he j i ((symmetric j.val i.val).trans hij)]
  have hS := (hp.conjTranspose_mul_mul_same S).trace_nonneg
  rw [show Sᴴ = S from comb_star .., Matrix.trace_mul_cycle, S_square, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul] at hS
  have hdual : (S * X).trace = 28 - objective X := by
    simp [S, comb, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      ht, hAX, objective_trace, sub_eq_add_neg]
  rw [hdual] at hS
  linarith

/-- The value 28 is attained and is an upper bound for every feasible matrix. -/
theorem theta_isGreatest : IsGreatest (objective '' {X : Mat | Feasible X}) 28 :=
  ⟨⟨primal, primal_feasible, primal_value⟩, by
    rintro _ ⟨X, hX, rfl⟩
    exact value_le hX⟩

/-- The Lovász number is the supremum of the feasible objectives. -/
def lovaszTheta : ℝ := sSup (objective '' {X : Mat | Feasible X})

theorem lovaszTheta_eq : lovaszTheta = 28 := theta_isGreatest.csSup_eq

#print axioms lovaszTheta_eq

end QuadricTheta
