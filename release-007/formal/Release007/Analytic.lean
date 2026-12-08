import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite positive moment realization (Release 007, §4.3)
This file formalizes the *algebraic* positive-quotient and exact-vertex
normalization steps of (14), as distinguished from the approximation and
operator-theoretic parts of Lemma 4.2.  No positivity claim is made at
physical zeros; every log-coordinate comparison below uses positive raw entries.
-/
noncomputable section
open scoped BigOperators
namespace Release007.Analytic

variable {I J L : Type*}

/-- Finite raw classical table evaluated at real exponents, in log coordinates.
On positive tables this is the sum of products of real powers, including negative exponents. -/
def moment [Fintype I] [Fintype L] (P : I → L → ℝ) (α : I → ℝ) : ℝ :=
  ∑ l, Real.exp (∑ i, α i * Real.log (P i l))

theorem moment_eq_powers [Fintype I] [Fintype L] (P : I → L → ℝ)
    (h : ∀ i l, 0 < P i l) (α : I → ℝ) :
    moment P α = ∑ l, ∏ i, (P i l) ^ (α i) := by
  classical
  unfold moment
  apply Finset.sum_congr rfl
  intro l _
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (h i l), mul_comm]

theorem moment_pos [Fintype I] [Fintype L] [Nonempty L] (P : I → L → ℝ) (α : I → ℝ) :
    0 < moment P α :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

def vertex [DecidableEq I] (i : I) : I → ℝ := fun k => if k = i then 1 else 0

theorem moment_vertex [Fintype I] [Fintype L] [DecidableEq I]
    (P : I → L → ℝ) (hp : ∀ i l, 0 < P i l) (i : I) :
    moment P (vertex i) = ∑ l, P i l := by
  classical
  unfold moment vertex
  simp [ite_mul, Real.exp_log (hp _ _)]

/-- Multiplication of each row by exp b scales the whole raw moment by exp(α·b). -/
theorem moment_rowScale [Fintype I] [Fintype L]
    (P : I → L → ℝ) (h : ∀ i l, 0 < P i l) (α b : I → ℝ) :
    moment (fun i l => Real.exp (b i) * P i l) α =
      Real.exp (∑ i, α i * b i) * moment P α := by
  classical
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [Real.log_mul (Real.exp_pos _).ne' (h _ _).ne', Real.log_exp, mul_add]
  rw [Finset.sum_add_distrib, Real.exp_add]

/-- Column of an exponential-polynomial moment table.  The same weight is
repeated along every row: the exponent sum one is indispensable here. -/
def atom (w : L → ℝ) (v : L → I → ℝ) : I → L → ℝ :=
  fun i l => w l * Real.exp (v l i)

theorem moment_atom [Fintype I] [Fintype L] (w : L → ℝ) (hw : ∀ l, 0 < w l)
    (v : L → I → ℝ) (α : I → ℝ) (hα : ∑ i, α i = 1) :
    moment (atom w v) α = ∑ l, w l * Real.exp (∑ i, α i * v l i) := by
  classical
  unfold moment atom
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [Real.log_mul (hw _).ne' (Real.exp_pos _).ne', Real.log_exp, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hα, one_mul, Real.exp_add, Real.exp_log (hw _)]

/-- Any positive samples on the same support define a *globally bounded* quotient.
This controls unbounded exterior orders, not just the compact approximation domain. -/
theorem moment_atom_quotient_bounds [Fintype I] [Fintype L] [Nonempty L]
    (w F : L → ℝ) (v : L → I → ℝ) (α : I → ℝ) (hα : ∑ i, α i = 1)
    (hw : ∀ l, 0 < w l) (hF : ∀ l, 0 < F l)
    (lo hi : ℝ) (hlo : ∀ l, lo ≤ F l) (hhi : ∀ l, F l ≤ hi) :
    lo ≤ moment (atom (fun l => F l * w l) v) α / moment (atom w v) α ∧
    moment (atom (fun l => F l * w l) v) α / moment (atom w v) α ≤ hi := by
  classical
  have hden := moment_pos (atom w v) α
  constructor
  · apply (le_div_iff₀ hden).2
    rw [moment_atom _ (fun l => mul_pos (hF l) (hw l)) _ _ hα,
      moment_atom _ hw _ _ hα, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hlo l)
      (mul_pos (hw l) (Real.exp_pos _)).le
  · apply (div_le_iff₀ hden).2
    rw [moment_atom _ (fun l => mul_pos (hF l) (hw l)) _ _ hα,
      moment_atom _ hw _ _ hα, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hhi l)
      (mul_pos (hw l) (Real.exp_pos _)).le

/-- Logistic coordinate used to compactify the ambient exponent plane. -/
def logistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

theorem one_sub_logistic (x : ℝ) : 1 - logistic x = 1 / (1 + Real.exp x) := by
  unfold logistic
  field_simp
  linarith [Real.exp_pos x]

/-- Common grid, weight, and exponent columns in (14).
`none` is the dependent last exponent. -/
abbrev Grid (I : Type*) (n : ℕ) := I → Fin (n+1)

def gridWeight [Fintype I] (n : ℕ) (m : Grid I n) : ℝ :=
  ∏ i, ((n.choose (m i).val : ℕ) : ℝ)

def gridExp (n : ℕ) (m : Grid I n) : Option I → ℝ
  | none => 0
  | some i => (m i).val

theorem gridWeight_pos [Fintype I] (n : ℕ) (m : Grid I n) : 0 < gridWeight n m := by
  apply Finset.prod_pos
  intro i _
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (m i).isLt)

def tensorBernstein [Fintype I] [DecidableEq I] (n : ℕ)
    (F : Grid I n → ℝ) (z : I → ℝ) : ℝ :=
  ∑ m, F m * ∏ i,
    (((n.choose (m i).val : ℕ) : ℝ) * z i ^ (m i).val * (1 - z i) ^ (n-(m i).val))

theorem logistic_basis (n : ℕ) (k : Fin (n+1)) (x : ℝ) :
    ((n.choose k.val : ℕ) : ℝ) * logistic x ^ k.val * (1 - logistic x) ^ (n-k.val) =
     (((n.choose k.val : ℕ) : ℝ) * Real.exp x ^ k.val) / (1 + Real.exp x)^n := by
  rw [one_sub_logistic, logistic, div_pow, div_pow, one_pow]
  have he : k.val + (n-k.val) = n := by omega
  calc
    _ = ((n.choose k.val : ℝ) * Real.exp x ^ k.val) /
        ((1 + Real.exp x)^k.val * (1 + Real.exp x)^(n-k.val)) := by ring
    _ = _ := by rw [← pow_add, he]

theorem sum_choose_exp (n : ℕ) (x : ℝ) :
    (∑ k : Fin (n+1), (n.choose k.val : ℝ) * Real.exp x ^ k.val) =
      (1 + Real.exp x)^n := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (n.choose k : ℝ) * Real.exp x ^ k) (n + 1), add_comm (1 : ℝ), add_pow]
  simp only [one_pow, mul_comm, one_mul]

/-- Exact multidimensional Bernstein numerator divided by the *same* product
denominator independently of the samples. -/
theorem logistic_bernstein_quotient [Fintype I] [DecidableEq I] (n : ℕ)
    (F : Grid I n → ℝ) (x : I → ℝ) :
    tensorBernstein n F (logistic ∘ x) =
      (∑ m, F m * ∏ i, ((n.choose (m i).val : ℝ) * Real.exp (x i) ^ (m i).val)) /
      ∏ i, (1 + Real.exp (x i)) ^ n := by
  classical
  unfold tensorBernstein
  simp_rw [Function.comp_apply, logistic_basis, Finset.prod_div_distrib, mul_div_assoc']
  rw [Finset.sum_div]

/-- At arbitrary real exponent coordinates the atom from a grid point is
a product of ordinary powers; no coordinates need be nonnegative. -/
theorem grid_dot_exp [Fintype I] (n : ℕ) (m : Grid I n) (α : Option I → ℝ) :
    Real.exp (∑ i, α i * gridExp n m i) = ∏ i, Real.exp (α (some i)) ^ (m i).val := by
  classical
  rw [Fintype.sum_option]
  simp only [gridExp, mul_zero, zero_add, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, Real.exp_nat_mul]

def denominatorTable [Fintype I] (n : ℕ) : Option I → Grid I n → ℝ :=
  atom (gridWeight n) (gridExp n)

def sampledTable [Fintype I] (n : ℕ) (F : Grid I n → ℝ) : Option I → Grid I n → ℝ :=
  atom (fun m => F m * gridWeight n m) (gridExp n)

theorem positive_denominatorTable [Fintype I] (n : ℕ) (i : Option I) (m : Grid I n) :
    0 < denominatorTable n i m := mul_pos (gridWeight_pos _ _) (Real.exp_pos _)

theorem positive_sampledTable [Fintype I] (n : ℕ) (F : Grid I n → ℝ) (hF : ∀ m, 0 < F m)
    (i : Option I) (m : Grid I n) : 0 < sampledTable n F i m :=
  mul_pos (mul_pos (hF _) (gridWeight_pos _ _)) (Real.exp_pos _)

theorem moment_sampledTable [Fintype I] [DecidableEq I] (n : ℕ) (F : Grid I n → ℝ)
    (hF : ∀ m, 0 < F m) (α : Option I → ℝ) (hα : ∑ i, α i = 1) :
    moment (sampledTable n F) α =
      ∑ m : Grid I n, F m * ∏ i, ((n.choose (m i).val : ℝ) * Real.exp (α (some i)) ^ (m i).val) := by
  classical
  unfold sampledTable
  rw [moment_atom _ (fun m => mul_pos (hF m) (gridWeight_pos n m)) _ _ hα]
  apply Finset.sum_congr rfl
  intro m _
  rw [grid_dot_exp, Finset.prod_mul_distrib, ← mul_assoc, gridWeight]

theorem moment_denominatorTable [Fintype I] [DecidableEq I] (n : ℕ) (α : Option I → ℝ)
    (hα : ∑ i, α i = 1) :
    moment (denominatorTable n) α = ∏ i, (1 + Real.exp (α (some i)))^n := by
  classical
  unfold denominatorTable
  rw [moment_atom _ (gridWeight_pos n) _ _ hα]
  simp_rw [grid_dot_exp, gridWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (k : Fin (n+1)) => (n.choose k.val : ℝ) * Real.exp (α (some i)) ^ k.val)]
  simp only [sum_choose_exp]

/-- Eq. (14): an actual *finite positive classical table* for each positive sample
family, with one common positive denominator table for ALL families.
The variable `α none` is any last coordinate satisfying the exponent-plane constraint. -/
theorem eq14 [Fintype I] [DecidableEq I] (n : ℕ) (F : Grid I n → ℝ)
    (hF : ∀ m, 0 < F m) (α : Option I → ℝ) (hα : ∑ i, α i = 1) :
    tensorBernstein n F (fun i => logistic (α (some i))) =
    moment (sampledTable n F) α / moment (denominatorTable n) α := by
  rw [moment_sampledTable _ _ hF _ hα, moment_denominatorTable _ _ hα]
  exact logistic_bernstein_quotient n F (fun i => α (some i))

/-- The logistic Bernstein table quotient never escapes the full range of the
original samples, at ANY point on the unbounded exponent plane. -/
theorem eq14_global_bounds [Fintype I] [DecidableEq I] (n : ℕ) (F : Grid I n → ℝ)
    (hF : ∀ m, 0 < F m) (α : Option I → ℝ) (hα : ∑ i, α i = 1)
    (lo hi : ℝ) (hlo : ∀ m, lo ≤ F m) (hhi : ∀ m, F m ≤ hi) :
    lo ≤ moment (sampledTable n F) α / moment (denominatorTable n) α ∧
    moment (sampledTable n F) α / moment (denominatorTable n) α ≤ hi := by
  exact moment_atom_quotient_bounds _ _ _ _ hα (gridWeight_pos n) hF lo hi hlo hhi

def mass [Fintype L] (P : I → L → ℝ) (i : I) := ∑ l, P i l

theorem mass_pos [Fintype L] [Nonempty L] (P : I → L → ℝ) (hp : ∀ i l, 0 < P i l) (i : I) :
    0 < mass P i := Finset.sum_pos (fun l _ => hp i l) Finset.univ_nonempty

def shift [Fintype L] (S T : I → L → ℝ) (i : I) : ℝ := Real.log (mass S i / mass T i)

def corrected [Fintype L] (S T : I → L → ℝ) (i : I) (l : L) : ℝ :=
  Real.exp (shift S T i) * T i l

theorem corrected_pos [Fintype L] (S T : I → L → ℝ) (ht : ∀ i l, 0 < T i l) (i : I) (l : L) :
    0 < corrected S T i l := mul_pos (Real.exp_pos _) (ht _ _)

/-- Row normalization after Eq.14 is exact, even when the raw masses vary by row. -/
theorem mass_corrected [Fintype L] [Nonempty L]
    (S T : I → L → ℝ) (hs : ∀ i l, 0 < S i l) (ht : ∀ i l, 0 < T i l) (i : I) :
    mass (corrected S T) i = mass S i := by
  have ht' := mass_pos T ht i
  change (∑ l, Real.exp (shift S T i) * T i l) = mass S i
  rw [← Finset.mul_sum, shift, Real.exp_log (div_pos (mass_pos S hs i) ht')]
  exact div_mul_cancel₀ _ ht'.ne'

/-- The exact row correction has the claimed exponential tilt everywhere. -/
theorem corrected_ratio [Fintype I] [Fintype L] (S T : I → L → ℝ) (ht : ∀ i l, 0 < T i l) (α : I → ℝ) :
    moment (corrected S T) α / moment S α =
       Real.exp (∑ i, α i * shift S T i) * (moment T α / moment S α) := by
  change moment (fun i l => Real.exp (shift S T i) * T i l) α / moment S α = _
  rw [moment_rowScale _ ht, mul_div_assoc]

/-- Exact vertices are preserved for the corrected ratio, not merely approximated. -/
theorem corrected_ratio_vertex [Fintype I] [Fintype L] [Nonempty L] [DecidableEq I]
    (S T : I → L → ℝ) (hs : ∀ i l, 0 < S i l) (ht : ∀ i l, 0 < T i l) (i : I) :
    moment (corrected S T) (vertex i) / moment S (vertex i) = 1 := by
  rw [moment_vertex _ (corrected_pos _ _ ht), moment_vertex _ hs]
  change mass (corrected S T) i / mass S i = 1
  rw [mass_corrected _ _ hs ht, div_self (mass_pos _ hs i).ne']

/-- Global linear control of the log tilt explicitly independent of the
Bernstein degree; for exterior α the ℓ¹ coefficient sum is 1+2t. -/
theorem abs_dot_le [Fintype I] (α b : I → ℝ) (η : ℝ) (hb : ∀ i, |b i| ≤ η) :
    |∑ i, α i * b i| ≤ (∑ i, |α i|) * η := by
  calc
    _ ≤ ∑ i, |α i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |α i| * η := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

#print axioms eq14
#print axioms eq14_global_bounds
#print axioms mass_corrected
#print axioms corrected_ratio_vertex
#print axioms abs_dot_le
end Release007.Analytic
