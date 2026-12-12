import CatalystSize.FixedInstrumentRows
import CatalystSize.StationaryCofactors
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial returns for the fixed instrument -/

open Polynomial
open scoped Matrix Polynomial

noncomputable section
namespace Release010.FixedInstrument

def d : ℝ[X] := (X - C (3 / 20)) ^ 2 + C (1 / 25)

def p1 : ℝ[X] := C (1 / 2) * d + (X - C (1 / 4)) * (X - C (3 / 20)) * C (1 / 8)

def inputNumerator (x : Fin 3) : ℝ[X] :=
  (![p1, (X - C (1 / 4)) * d, C (1 / 4) * (d - p1)] : Fin 3 → ℝ[X]) x

def plusNumerator : ℝ[X] := X * p1

def rowDenominator : ℝ[X] := ∑ x, inputNumerator x

theorem eval_p1 (u : ℝ) : p1.eval u = response u * denominator u := by
  have hd : denominator u ≠ 0 := by unfold denominator; positivity
  have he : d.eval u = denominator u := by simp [d, denominator]
  simp [p1, he, response, a, e]
  field_simp [hd]

private theorem p1_pos {u : ℝ} (hu : (a : ℝ) < u) : 0 < p1.eval u := by
  rw [eval_p1]
  exact mul_pos (response_pos hu) (by unfold denominator; positivity)

theorem eval_inputNumerator {u : ℝ} (hu : (a : ℝ) < u) (x : Fin 3) :
    (inputNumerator x).eval u = p1.eval u * (![1, v u, w u] : Fin 3 → ℝ) x := by
  have hd : denominator u ≠ 0 := by unfold denominator; positivity
  have he : d.eval u = denominator u := by simp [d, denominator]
  fin_cases x <;> simp [inputNumerator, he, eval_p1, v, w, a] <;>
    field_simp [(response_pos hu).ne']

theorem eval_rowDenominator {u : ℝ} (hu : (a : ℝ) < u) :
    rowDenominator.eval u = p1.eval u * weight u := by
  simp [rowDenominator, Fin.sum_univ_three, eval_inputNumerator hu, weight]
  ring

theorem rowDenominator_pos {u : ℝ} (hu : (a : ℝ) < u) : 0 < rowDenominator.eval u := by
  rw [eval_rowDenominator hu]
  exact mul_pos (p1_pos hu) (weight_pos hu)

theorem eval_inputNumerator_eq {u : ℝ} (hu : (a : ℝ) < u) (x : Fin 3) :
    (inputNumerator x).eval u = rowDenominator.eval u * input u x := by
  rw [eval_inputNumerator hu, eval_rowDenominator hu, input]
  field_simp [(weight_pos hu).ne']

theorem eval_plusNumerator_eq {u : ℝ} (hu : (a : ℝ) < u) :
    plusNumerator.eval u = rowDenominator.eval u * output u 0 := by
  rw [eval_rowDenominator hu, output, plusNumerator, eval_mul, eval_X]
  change u * p1.eval u = p1.eval u * weight u * (u / weight u)
  field_simp [(weight_pos hu).ne']

private theorem degree_d : d.natDegree ≤ 2 := by
  unfold d
  refine (natDegree_add_le_of_le (m := 2) (n := 2) ?_ ?_).trans (by decide)
  · exact (natDegree_pow_le ..).trans (by
      have h : (X - C (3 / 20) : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le_of_le (m := 1) (n := 0) (by simp) (by simp)).trans (by decide)
      omega)
  · simp

private theorem degree_p1 : p1.natDegree ≤ 2 := by
  have h (r : ℝ) : (X - C r : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le_of_le (m := 1) (n := 0) (by simp) (by simp)).trans (by decide)
  unfold p1
  refine (natDegree_add_le_of_le (m := 2) (n := 2) ?_ ?_).trans (by decide)
  · exact (natDegree_mul_le ..).trans (by simpa using degree_d)
  · refine (natDegree_mul_le ..).trans ?_
    rw [natDegree_C, add_zero]
    exact (natDegree_mul_le ..).trans (by have := h (1 / 4); have := h (3 / 20); omega)

theorem degree_inputNumerator (x : Fin 3) : (inputNumerator x).natDegree ≤ 3 := by
  fin_cases x
  · exact degree_p1.trans (by decide)
  · change ((X - C (1 / 4)) * d).natDegree ≤ 3
    have h : (X - C (1 / 4) : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le_of_le (m := 1) (n := 0) (by simp) (by simp)).trans (by decide)
    exact (natDegree_mul_le ..).trans (by have := degree_d; omega)
  · change (C (1 / 4) * (d - p1)).natDegree ≤ 3
    exact (natDegree_mul_le ..).trans (by
      simpa using (natDegree_sub_le_of_le degree_d degree_p1).trans (by decide : 2 ≤ 3))

private theorem degree_plusNumerator : plusNumerator.natDegree ≤ 3 :=
  (natDegree_mul_le ..).trans (by rw [natDegree_X]; have := degree_p1; omega)

section Matrices

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

def cleared (B : Fin 3 → Matrix Z Z ℝ) : Matrix Z Z ℝ[X] :=
  ∑ x, inputNumerator x • (B x).map C

def clearedLaplacian (B : Fin 3 → Matrix Z Z ℝ) : Matrix Z Z ℝ[X] :=
  rowDenominator • 1 - cleared B

def stationaryPolynomial (B : Fin 3 → Matrix Z Z ℝ) (j : Z) : ℝ[X] :=
  (clearedLaplacian B).adjugate j j

omit [Fintype Z] [DecidableEq Z] in
theorem eval_cleared (B : Fin 3 → Matrix Z Z ℝ) {u : ℝ} (hu : (a : ℝ) < u) :
    (cleared B).map (evalRingHom u) = rowDenominator.eval u • inputAverage B (input u) := by
  ext j k
  simp only [cleared, inputAverage, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    coe_evalRingHom, smul_eq_mul, eval_finset_sum, eval_mul, eval_C,
    eval_inputNumerator_eq hu, Finset.mul_sum, mul_assoc]

omit [Fintype Z] in
theorem eval_clearedLaplacian (B : Fin 3 → Matrix Z Z ℝ) {u : ℝ} (hu : (a : ℝ) < u) :
    (clearedLaplacian B).map (evalRingHom u) =
      rowDenominator.eval u • (1 - inputAverage B (input u)) := by
  have h (j k : Z) := congrFun (congrFun (eval_cleared B hu) j) k
  ext j k
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom] at h
  by_cases hjk : j = k <;>
    simp [clearedLaplacian, hjk, h, mul_sub]

theorem eval_stationaryPolynomial (B : Fin 3 → Matrix Z Z ℝ) {u : ℝ} (hu : (a : ℝ) < u)
    (j : Z) :
    (stationaryPolynomial B j).eval u =
      rowDenominator.eval u ^ (Fintype.card Z - 1) *
        ((1 : Matrix Z Z ℝ) - inputAverage B (input u)).adjugate j j := by
  change ((evalRingHom u).mapMatrix (clearedLaplacian B).adjugate) j j = _
  rw [RingHom.map_adjugate]
  change ((clearedLaplacian B).map (evalRingHom u)).adjugate j j = _
  rw [eval_clearedLaplacian B hu, Matrix.adjugate_smul, Matrix.smul_apply,
    smul_eq_mul]

omit [Fintype Z] [DecidableEq Z] in
private theorem degree_cleared (B : Fin 3 → Matrix Z Z ℝ) (j k : Z) :
    ((cleared B) j k).natDegree ≤ 3 := by
  simp only [cleared, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le ..).trans (by simpa using degree_inputNumerator x)

omit [Fintype Z] in
private theorem degree_clearedLaplacian (B : Fin 3 → Matrix Z Z ℝ) (j k : Z) :
    ((clearedLaplacian B) j k).natDegree ≤ 3 := by
  simp only [clearedLaplacian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (natDegree_sub_le_of_le (m := 3) ?_ (degree_cleared B j k)).trans (by decide)
  have h : ((1 : Matrix Z Z ℝ[X]) j k).natDegree = 0 := by
    by_cases hjk : j = k <;> simp [Matrix.one_apply, hjk]
  exact (natDegree_mul_le ..).trans (by
    rw [h, add_zero]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => degree_inputNumerator x)

theorem degree_stationaryPolynomial (B : Fin 3 → Matrix Z Z ℝ) (j : Z) :
    (stationaryPolynomial B j).natDegree ≤ 3 * (Fintype.card Z - 1) := by
  classical
  let L := clearedLaplacian B
  let M := L.updateRow j (Pi.single j 1)
  change (L.adjugate j j).natDegree ≤ _
  rw [Matrix.adjugate_apply]
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  change (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree ≤ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (σ.symm j)), Equiv.apply_symm_apply]
  have hroot : (M j (σ.symm j)).natDegree = 0 := by
    rw [show M j (σ.symm j) = (Pi.single j 1 : Z → ℝ[X]) (σ.symm j) by simp [M]]
    by_cases hh : σ.symm j = j <;> simp [Pi.single_apply, hh]
  rw [hroot, add_zero]
  have hb (i) (hi : i ∈ (Finset.univ : Finset Z).erase (σ.symm j)) :
      (M (σ i) i).natDegree ≤ 3 := by
    have hj : σ i ≠ j := fun h => (Finset.mem_erase.mp hi).1 (σ.eq_symm_apply.mpr h)
    simpa [M, Matrix.updateRow_apply, hj, L] using degree_clearedLaplacian B (σ i) i
  simpa [Finset.card_erase_of_mem (Finset.mem_univ (σ.symm j)), Nat.mul_comm] using
    Finset.sum_le_sum hb

def returnPolynomial (B T : Fin 3 → Matrix Z Z ℝ) (j : Z) : ℝ[X] :=
  (cleared B *ᵥ stationaryPolynomial T) j - plusNumerator * stationaryPolynomial T j

theorem degree_returnPolynomial (B T : Fin 3 → Matrix Z Z ℝ) (j : Z) :
    (returnPolynomial B T j).natDegree ≤ 3 * Fintype.card Z := by
  have hj : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨j⟩
  have h (p q : ℝ[X]) (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3 * (Fintype.card Z - 1)) :
      (p * q).natDegree ≤ 3 * Fintype.card Z :=
    (natDegree_mul_le ..).trans (by omega)
  unfold returnPolynomial
  refine (natDegree_sub_le_of_le (m := 3 * Fintype.card Z)
    ?_ (h _ _ degree_plusNumerator (degree_stationaryPolynomial T j))).trans (max_self _).le
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    h _ _ (degree_cleared B j k) (degree_stationaryPolynomial T k)

theorem eval_returnPolynomial (B T : Fin 3 → Matrix Z Z ℝ) {u : ℝ} (hu : (a : ℝ) < u) (j : Z) :
    (returnPolynomial B T j).eval u = rowDenominator.eval u *
      ((inputAverage B (input u) *ᵥ fun k => (stationaryPolynomial T k).eval u) j -
        output u 0 * (stationaryPolynomial T j).eval u) := by
  have he (k : Z) := congrFun (congrFun (eval_cleared B hu) j) k
  simp only [Matrix.map_apply, coe_evalRingHom, Matrix.smul_apply, smul_eq_mul] at he
  simp [returnPolynomial, Matrix.mulVec, dotProduct, eval_finset_sum, he, eval_plusNumerator_eq hu,
    mul_sub, Finset.mul_sum, mul_assoc]

end Matrices

end Release010.FixedInstrument
