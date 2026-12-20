import CatalystSize.Normalized
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The ternary qubit of Addendum Theorem 1

The stationary and outcome identities are on the whole complex matrices.
-/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.Ternary

def control {F : Type*} [Field F] (t : F) : F := t ^ 4 / (1 + t ^ 2)
def signal {F : Type*} [Field F] (t : F) : F := t ^ 3 / (1 + t ^ 2)

def direction {F : Type*} [Field F] (t : F) : Fin 3 → F :=
  ![32 * t + control t, -32 * t + control t, -2 * control t]

def input {F : Type*} [Field F] (δ t : F) (x : Fin 3) : F := 1 / 3 + δ * direction t x

def sign {F : Type*} [Field F] (y : Fin 2) : F := (![1, -1] : Fin 2 → F) y

def output {F : Type*} [Field F] (δ t : F) (y : Fin 2) : F :=
  1 / 2 + sign y * (1 / 1024) * δ ^ 2 * signal t

def stationary (t : ℝ) : Qubit :=
  !![1 / 2, (1 - (t : ℂ) * Complex.I) / (4 * (1 + (t : ℂ) ^ 2));
     (1 + (t : ℂ) * Complex.I) / (4 * (1 + (t : ℂ) ^ 2)), 1 / 2]

def sigma : Qubit := !![1 / 2, 1 / 4; 1 / 4, 1 / 2]

abbrev QubitMap := Module.End ℂ Qubit

def entry (i j : Fin 2) : Qubit →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ i j

private def matrixMap (a b c d : Qubit →ₗ[ℂ] ℂ) : QubitMap where
  toFun S := !![a S, b S; c S, d S]
  map_add' S T := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r S := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matrixMap_apply (a b c d : Qubit →ₗ[ℂ] ℂ) (S : Qubit) :
    matrixMap a b c d S = !![a S, b S; c S, d S] := rfl

def reset : QubitMap := (Matrix.traceLinearMap (α := ℂ) (n := Fin 2) (R := ℂ)).smulRight sigma

/-- The commutator `-(i/2)[Z,S]`, in matrix entries. -/
def rotation : QubitMap :=
  matrixMap 0 ((-Complex.I) • entry 0 1) (Complex.I • entry 1 0) 0

/-- The constant outcome correction of the addendum in matrix entries. -/
def constantOutcome : QubitMap :=
  let y := Complex.I • (entry 0 1 - entry 1 0)
  let v := -(1 / 2 : ℂ) • (entry 0 0 + entry 1 1) + (entry 0 1 + entry 1 0)
  matrixMap (-(5 / 4 : ℂ) • y) (-y - (Complex.I / 2) • v)
    (-y + (Complex.I / 2) • v) (-(5 / 4 : ℂ) • y)

/-- The direction `Id + (XS + SX)/4`, in matrix entries. -/
def linearOutcome : QubitMap :=
  let u := (1 / 4 : ℂ) • (entry 0 1 + entry 1 0)
  let v := (1 / 4 : ℂ) • (entry 0 0 + entry 1 1)
  matrixMap (entry 0 0 + u) (entry 0 1 + v) (entry 1 0 + v) (entry 1 1 + u)

def s (x : Fin 3) : ℝ := (![1 / 64, -1 / 64, 0] : Fin 3 → ℝ) x
def e (x : Fin 3) : ℝ := (![1 / 6, 1 / 6, -1 / 3] : Fin 3 → ℝ) x

def total (δ : ℝ) (x : Fin 3) : QubitMap :=
  (1 - (δ : ℂ) ^ 2) • LinearMap.id + (δ : ℂ) ^ 2 • reset + (δ * s x : ℂ) • rotation

def branch (δ : ℝ) (y : Fin 2) (x : Fin 3) : QubitMap :=
  (1 / 2 : ℂ) • total δ x + ((sign y * (1 / 1024) * δ ^ 2 : ℝ) : ℂ) • constantOutcome +
    ((sign y * (1 / 1024) * δ : ℝ) : ℂ) • ((s x : ℂ) • linearOutcome + (e x : ℂ) • rotation)

theorem input_sum (δ t : ℝ) : ∑ x, input δ t x = 1 := by
  simp [Fin.sum_univ_succ, input, direction]
  ring

theorem output_sum (δ t : ℝ) : ∑ y, output δ t y = 1 := by
  simp [Fin.sum_univ_succ, output, sign]
  ring

theorem input_s (δ t : ℝ) : ∑ x, input δ t x * s x = δ * t := by
  simp [Fin.sum_univ_succ, input, direction, s]
  ring

theorem input_e (δ t : ℝ) : ∑ x, input δ t x * e x = δ * control t := by
  simp [Fin.sum_univ_succ, input, direction, e]
  ring

private theorem denominator_ne (t : ℝ) : 1 + (t : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (show 1 + t ^ 2 ≠ 0 by positivity)

theorem stationary_trace (t : ℝ) : (stationary t).trace = 1 := by
  norm_num [stationary, Matrix.trace, Fin.sum_univ_succ]

theorem stationary_pencil (t : ℝ) :
    stationary t - (t : ℂ) • rotation (stationary t) = sigma := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stationary, rotation, sigma, matrixMap_apply, entry] <;>
    field_simp [denominator_ne t] <;> ring_nf <;> simp [Complex.I_sq]

theorem outcome_pencil (t : ℝ) : constantOutcome (stationary t) +
    (t : ℂ) • linearOutcome (stationary t) + (control t : ℂ) • rotation (stationary t) =
      (signal t : ℂ) • stationary t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stationary, constantOutcome, linearOutcome, rotation, matrixMap_apply, entry,
      Matrix.smul_apply, control, signal] <;>
    field_simp [denominator_ne t] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem sum_branches (δ : ℝ) (x : Fin 3) : ∑ y, branch δ y x = total δ x := by
  simp [Fin.sum_univ_succ, branch, sign]
  module

theorem branch_trace_preserving (δ : ℝ) (x : Fin 3) (S : Qubit) :
    ∑ y, (branch δ y x S).trace = S.trace := by
  have h := LinearMap.congr_fun (sum_branches δ x) S
  rw [LinearMap.sum_apply] at h
  rw [← Matrix.trace_sum, h]
  simp [total, reset, rotation, matrixMap_apply, Matrix.trace, Fin.sum_univ_succ, sigma]
  ring

/-- The two full matrix product equations of Addendum Theorem 1, §2. -/
theorem branch_product (δ t : ℝ) (y : Fin 2) :
    ∑ x, ((input δ t x : ℝ) : ℂ) • branch δ y x (stationary t) =
      ((output δ t y : ℝ) : ℂ) • stationary t := by
  let b : ℂ := ((sign y / 1024 : ℝ) : ℂ)
  let H := stationary t
  let K := rotation H
  let B₀ := constantOutcome H
  let B₁ := linearOutcome H
  let d : ℂ := δ
  let p (x : Fin 3) : ℂ := (input δ t x : ℝ)
  have hp : ∑ x, p x = 1 := by
    dsimp [p]
    exact_mod_cast input_sum δ t
  have hps : ∑ x, p x * (s x : ℂ) = d * (t : ℂ) := by
    dsimp [p, d]
    exact_mod_cast input_s δ t
  have hpe : ∑ x, p x * (e x : ℂ) = d * ((control t : ℝ) : ℂ) := by
    dsimp [p, d]
    exact_mod_cast input_e δ t
  have hreset : reset H = sigma := by simp [reset, H, stationary_trace]
  have hbranch (x : Fin 3) : branch δ y x H =
      ((1 - d ^ 2) / 2) • H + (d ^ 2 / 2) • sigma +
      (d / 2) • ((s x : ℂ) • K) + (b * d ^ 2) • B₀ +
      (b * d) • ((s x : ℂ) • B₁) + (b * d) • ((e x : ℂ) • K) := by
    simp only [branch, total, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hreset, K, B₀, B₁, b, d]
    push_cast
    module
  have hσ : sigma = H - (t : ℂ) • K := (stationary_pencil t).symm
  have hB : B₀ + (t : ℂ) • B₁ + ((control t : ℝ) : ℂ) • K = ((signal t : ℝ) : ℂ) • H := by
    simp only [control, signal] at *
    push_cast
    exact outcome_pencil t
  change ∑ x, p x • branch δ y x H = _
  simp only [hbranch, smul_add, Finset.sum_add_distrib]
  simp_rw [smul_comm (p _) (d / 2), smul_comm (p _) (b * d),
    smul_comm (p _) ((1 - d ^ 2) / 2), smul_comm (p _) (d ^ 2 / 2),
    smul_comm (p _) (b * d ^ 2)]
  simp_rw [← Finset.smul_sum, smul_smul, ← Finset.sum_smul, hp, hps, hpe, one_smul]
  have hout : ((output δ t y : ℝ) : ℂ) = 1 / 2 + b * d ^ 2 * ((signal t : ℝ) : ℂ) := by
    simp only [output, b, d]
    push_cast
    ring
  rw [hout, hσ]
  have he : (1 / 2 : ℂ) • H + (b * d ^ 2) • (B₀ + (t : ℂ) • B₁ + ((control t : ℝ) : ℂ) • K) =
      (1 / 2 + b * d ^ 2 * ((signal t : ℝ) : ℂ)) • H := by rw [hB, smul_smul, add_smul]
  rw [← he]
  module

#print axioms stationary_pencil
#print axioms outcome_pencil
#print axioms branch_trace_preserving
#print axioms branch_product

end Release010.Ternary
