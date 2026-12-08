import Release007.Analytic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Finite dimensional tensor Bernstein convergence (Release 007, §4.3)

For a function on the finite cube, use the product binomial distribution.
A coordinate marginal computation bounds its total squared displacement by
`card I / (4 n)`. Uniform continuity yields a joint degree for the entire cube.
-/
noncomputable section
open scoped BigOperators unitInterval Topology
open Filter
namespace Release007.Analytic

variable {D K : Type*} [Fintype D] [DecidableEq D]

/-- A product distribution reproduces each coordinate-marginal integral,
regardless of the number of factors. -/
theorem product_marginal [Fintype K] (p : D → K → ℝ) (h : ∀ i, ∑ k, p i k = 1)
    (a : D) (g : K → ℝ) :
    (∑ m : D → K, g (m a) * ∏ i, p i (m i)) = ∑ k, g k * p a k := by
  classical
  let q (i : D) (k : K) := if i = a then g k else (1 : ℝ)
  have he (m : D → K) : (∏ i, q i (m i)) = g (m a) := by simp [q]
  calc
    _ = ∑ m : D → K, ∏ i, q i (m i) * p i (m i) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.prod_mul_distrib, he]
    _ = ∏ i, ∑ k, q i k * p i k := (Fintype.prod_sum (fun (i : D) (k : K) => q i k * p i k)).symm
    _ = ∏ i, if i = a then (∑ k, g k * p a k) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = a
      · subst i
        simp [q]
      · simp [q, hi, h]
    _ = _ := by simp

abbrev Cube (D : Type*) := D → unitInterval

def nodes (n : ℕ) (m : Grid D n) : Cube D := fun i => bernstein.z (m i)

def prob (n : ℕ) (x : Cube D) (m : Grid D n) : ℝ := ∏ i, bernstein n (m i) (x i)

omit [DecidableEq D] in
theorem prob_nonneg (n : ℕ) (x : Cube D) (m : Grid D n) : 0 ≤ prob n x m :=
  Finset.prod_nonneg (fun _ _ => bernstein_nonneg)

theorem prob_sum (n : ℕ) (x : Cube D) : ∑ m, prob n x m = 1 := by
  classical
  unfold prob
  rw [← Fintype.prod_sum (fun i (k : Fin (n+1)) => bernstein n k (x i))]
  simp [bernstein.probability]

def distanceSq (x y : Cube D) : ℝ := ∑ i, ((x i : ℝ) - (y i : ℝ))^2

omit [DecidableEq D] in
theorem distanceSq_nonneg (x y : Cube D) : 0 ≤ distanceSq x y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem tensor_variance (n : ℕ) (hn : n ≠ 0) (x : Cube D) :
    ∑ m, distanceSq x (nodes n m) * prob n x m =
      ∑ i, ((x i : ℝ) * (1 - (x i : ℝ)) / n) := by
  classical
  unfold distanceSq nodes
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ k : Fin (n+1), ((x i : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein n k (x i) := by
      exact product_marginal (fun i (k : Fin (n+1)) => bernstein n k (x i))
        (fun _ => bernstein.probability _ _) i (fun k => ((x i : ℝ) - (bernstein.z k : ℝ))^2)
    _ = _ := bernstein.variance hn _

theorem tensor_variance_le (n : ℕ) (hn : n ≠ 0) (x : Cube D) :
    ∑ m, distanceSq x (nodes n m) * prob n x m ≤ (Fintype.card D : ℝ)/(4 * n) := by
  rw [tensor_variance n hn]
  calc
    _ ≤ ∑ _i : D, (1/4 : ℝ) / n := by
      apply Finset.sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      nlinarith [sq_nonneg ((x i : ℝ) - 1/2)]
    _ = _ := by simp; ring

def cubeApprox (n : ℕ) (F : Cube D → ℝ) (x : Cube D) : ℝ :=
  ∑ m, F (nodes n m) * prob n x m

theorem cubeApprox_eq_bernstein (n : ℕ) (F : Cube D → ℝ) (x : Cube D) :
    cubeApprox n F x = tensorBernstein n (F ∘ nodes n) (fun i => (x i : ℝ)) := by
  simp [cubeApprox, tensorBernstein, prob, bernstein_apply]

omit [DecidableEq D] in
/-- Small cube neighborhoods use the sup metric.  Outside such a neighborhood,
one squared displacement is at least δ². -/
theorem distanceSq_of_far (x y : Cube D) (δ : ℝ) (hδ : 0 < δ) (h : ¬ dist x y < δ) :
    δ^2 ≤ distanceSq x y := by
  classical
  rw [dist_pi_lt_iff hδ] at h
  push_neg at h
  obtain ⟨i, hi⟩ := h
  change δ ≤ dist (x i : ℝ) (y i : ℝ) at hi
  rw [Real.dist_eq] at hi
  calc
    δ^2 ≤ |(x i : ℝ) - (y i : ℝ)|^2 := by gcongr
    _ = ((x i : ℝ) - (y i : ℝ))^2 := sq_abs _
    _ ≤ distanceSq x y :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ((x j : ℝ) - y j))
        (Finset.mem_univ i)

/-- An explicit uniform value-approximation estimate valid for any raw
function with a given oscillation and local modulus of continuity. -/
theorem cube_error (n : ℕ) (hn : n ≠ 0) (F : Cube D → ℝ)
    (M ε δ : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hbound : ∀ x y, |F y - F x| ≤ M)
    (hnear : ∀ x y, dist x y < δ → |F y - F x| ≤ ε)
    (x : Cube D) :
    |cubeApprox n F x - F x| ≤ ε + (M/δ^2) * ((Fintype.card D : ℝ)/(4*n)) := by
  classical
  have hcoef : 0 ≤ M / δ^2 := div_nonneg hM (sq_nonneg _)
  have hpoint (y : Cube D) : |F y - F x| ≤ ε + (M/δ^2) * distanceSq x y := by
    by_cases h : dist x y < δ
    · exact (hnear x y h).trans (le_add_of_nonneg_right (mul_nonneg hcoef (distanceSq_nonneg _ _)))
    · have hh := mul_le_mul_of_nonneg_left (distanceSq_of_far x y δ hδ h) hcoef
      rw [div_mul_cancel₀ M (ne_of_gt (sq_pos_of_pos hδ))] at hh
      linarith [hbound x y]
  have hrepr : cubeApprox n F x - F x = ∑ m, (F (nodes n m) - F x) * prob n x m := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, prob_sum, mul_one, cubeApprox]
  calc
    _ = |∑ m, (F (nodes n m) - F x) * prob n x m| := by rw [hrepr]
    _ ≤ ∑ m, |(F (nodes n m) - F x) * prob n x m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, (ε + (M/δ^2) * distanceSq x (nodes n m)) * prob n x m := by
      apply Finset.sum_le_sum
      intro m _
      rw [abs_mul, abs_of_nonneg (prob_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (hpoint _) (prob_nonneg _ _ _)
    _ = ε + (M/δ^2) * ∑ m, distanceSq x (nodes n m) * prob n x m := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, prob_sum, mul_one]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (tensor_variance_le n hn x) hcoef) _

/-- Actual uniform convergence of the finite product Bernstein samples in
every finite dimension, not a coordinatewise statement. -/
theorem cube_uniform (F : C(Cube D, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Cube D, |cubeApprox n F x - F x| < ε := by
  classical
  obtain ⟨δ,hδ,hd⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous F.continuous)
      (ε/2) (by positivity)
  have hb (x y : Cube D) : |F y - F x| ≤ 2 * ‖F‖ := by
    calc
      _ ≤ |F y| + |F x| := abs_sub _ _
      _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)
      _ = _ := by ring
  let C : ℝ := 2 * ‖F‖ / δ^2 * Fintype.card D / 4
  have ht := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (half_pos hε)
  filter_upwards [ht, eventually_ne_atTop (0 : ℕ)] with n hn hn0 x
  have h := cube_error n hn0 F (2*‖F‖) (ε/2) δ (by positivity) (by positivity) hδ hb
    (fun x y hxy => by
      rw [abs_sub_comm]
      exact (hd hxy).le) x
  have hh : 2 * ‖F‖ / δ^2 * (Fintype.card D / (4 * (n : ℝ))) = C / n := by
    dsimp [C]
    ring
  rw [hh] at h
  linarith

def logisticUnit (x : ℝ) : unitInterval := ⟨logistic x, by
  constructor
  · exact div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_pos x])
  · exact (div_le_one (by linarith [Real.exp_pos x] : 0 < 1 + Real.exp x)).2 (by linarith)⟩

/-- Simultaneous positive approximation on arbitrarily many but finitely many
flags. The common denominator table does *not* depend on the flag.
After logistic compactification, the error is uniform even over all exponents.
It is applied to cube extensions of cutoff-dependent profiles in the paper. -/
theorem common_positive_uniform {Flag : Type*} [Fintype Flag]
    (F : Flag → C(Cube D, ℝ)) (hF : ∀ c x, 0 < F c x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Flag, ∀ α : Option D → ℝ, (∑ i, α i = 1) →
      |(moment (sampledTable n (fun m => F c (nodes n m))) α / moment (denominatorTable n) α)
        - F c (fun i => logisticUnit (α (some i)))| < ε := by
  classical
  have hf : ∀ᶠ n : ℕ in atTop, ∀ c : Flag, ∀ x : Cube D,
      |cubeApprox n (F c) x - F c x| < ε :=
    Filter.eventually_all.2 fun c => cube_uniform (F c) ε hε
  filter_upwards [hf] with n hn c α hα
  have h := hn c (fun i => logisticUnit (α (some i)))
  rw [cubeApprox_eq_bernstein] at h
  change |tensorBernstein n (fun m => F c (nodes n m)) (fun i => logistic (α (some i))) - _| < ε at h
  rw [eq14 _ _ (fun m => hF c (nodes n m)) _ hα] at h
  exact h

#print axioms common_positive_uniform
#print axioms tensor_variance
#print axioms cube_error
#print axioms cube_uniform
end Release007.Analytic
