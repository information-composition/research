import Release007.AnalyticConvergence
import Mathlib.Topology.ContinuousMap.Compact
/-! Parametric Bernstein approximation, isolating one coordinate for the
derivative estimate. This file is part of the private Release007 formalization. -/
noncomputable section
open scoped BigOperators unitInterval Topology
open Filter
namespace Release007.Analytic

variable {D K Y : Type*} [Fintype D] [DecidableEq D]

/-- Positive finite averaging is a contraction in the sup norm; entries may have either sign. -/
theorem weighted_diff_bound [Fintype K] (w f g : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∑ k, w k = 1) (η : ℝ) (he : ∀ k, |f k - g k| ≤ η) :
    |∑ k, f k * w k - ∑ k, g k * w k| ≤ η := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, |f k * w k - g k * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, η * w k := by
      apply Finset.sum_le_sum
      intro k _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_right (he k) (hw k)
    _ = η := by rw [← Finset.mul_sum, hs, mul_one]

theorem cube_contraction (n : ℕ) (f g : Cube D → ℝ) (η : ℝ)
    (he : ∀ x, |f x - g x| ≤ η) (x : Cube D) :
    |cubeApprox n f x - cubeApprox n g x| ≤ η :=
  weighted_diff_bound _ _ _ (prob_nonneg n x) (prob_sum n x) η (fun _ => he _)

theorem cube_sub (n : ℕ) (f g : Cube D → ℝ) (x : Cube D) :
    cubeApprox n (fun u => f u - g u) x = cubeApprox n f x - cubeApprox n g x := by
  simp [cubeApprox, sub_mul, Finset.sum_sub_distrib]

theorem cube_smul (n : ℕ) (c : ℝ) (f : Cube D → ℝ) (x : Cube D) :
    cubeApprox n (fun u => c * f u) x = c * cubeApprox n f x := by
  simp [cubeApprox, Finset.mul_sum, mul_assoc]

theorem cube_uniform_family [PseudoMetricSpace Y] [CompactSpace Y]
    (F : C(Y × Cube D, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Y, ∀ x : Cube D,
      |cubeApprox n (fun z => F (y,z)) x - F (y,x)| < ε := by
  classical
  obtain ⟨δ,hδ,hd⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous F.continuous)
      (ε/2) (by positivity)
  have hb (y : Y) (x u : Cube D) : |F (y,u) - F (y,x)| ≤ 2 * ‖F‖ := by
    calc
      _ ≤ |F (y,u)| + |F (y,x)| := abs_sub _ _
      _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)
      _ = _ := by ring
  let C : ℝ := 2 * ‖F‖ / δ^2 * Fintype.card D / 4
  have ht := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const (half_pos hε)
  filter_upwards [ht, eventually_ne_atTop (0 : ℕ)] with n hn hn0 y x
  have h := cube_error n hn0 (fun z => F (y,z)) (2*‖F‖) (ε/2) δ
    (by positivity) (by positivity) hδ (hb y)
    (fun z u hzu => by
      rw [abs_sub_comm]
      apply le_of_lt
      apply hd (a := (y,z)) (b := (y,u))
      simpa [Prod.dist_eq] using hzu) x
  have hh : 2 * ‖F‖ / δ^2 * (Fintype.card D / (4 * (n : ℝ))) = C / n := by
    dsimp [C]
    ring
  rw [hh] at h
  linarith

/-- One-variable Bernstein convergence with a compact parameter space, using the
existing Banach-valued Bernstein approximation in mathlib. -/
theorem outer_uniform [TopologicalSpace Y] [CompactSpace Y]
    (F : C(unitInterval × Y, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : unitInterval, ∀ y : Y,
      |∑ k : Fin (n+1), F (bernstein.z k,y) * bernstein n k x - F (x,y)| < ε := by
  have h := Metric.tendsto_nhds.mp (bernsteinApproximation_uniform F.curry) ε hε
  filter_upwards [h] with n hn x y
  have hx := (ContinuousMap.dist_lt_iff hε).mp hn x
  have hy := (ContinuousMap.dist_lt_iff hε).mp hx y
  simpa [Real.dist_eq, bernsteinApproximation.apply, Finset.sum_apply, smul_eq_mul, mul_comm]
    using hy

/-- Separate the first coordinate, allowing different Bernstein degrees n and m. -/
def rectApprox (n m : ℕ) (F : unitInterval × Cube D → ℝ)
    (x : unitInterval) (y : Cube D) : ℝ :=
  ∑ k : Fin (n+1), cubeApprox m (fun z => F (bernstein.z k,z)) y * bernstein n k x

theorem rect_uniform_mixed (F : C(unitInterval × Cube D, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : unitInterval, ∀ y : Cube D,
      |rectApprox n (n+1) F x y - F (x,y)| < ε := by
  have he := cube_uniform_family F (ε/2) (by positivity)
  have he' : ∀ᶠ n : ℕ in atTop, ∀ a : unitInterval, ∀ y : Cube D,
      |cubeApprox (n+1) (fun z => F (a,z)) y - F (a,y)| < ε/2 :=
    (tendsto_add_atTop_nat 1).eventually he
  filter_upwards [he', outer_uniform F (ε/2) (by positivity)] with n hn1 hn2 x y
  let t := ∑ k : Fin (n+1), F (bernstein.z k,y) * bernstein n k x
  have hb : |rectApprox n (n+1) F x y - t| ≤ ε/2 :=
    weighted_diff_bound _ _ _ (fun _ => bernstein_nonneg) (bernstein.probability n x)
      _ (fun k => (hn1 (bernstein.z k) y).le)
  calc
    _ ≤ |rectApprox n (n+1) F x y - t| + |t - F (x,y)| := abs_sub_le _ _ _
    _ < _ := by linarith [hn2 x y]

#print axioms rect_uniform_mixed
end Release007.Analytic
