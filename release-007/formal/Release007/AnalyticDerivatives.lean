import Release007.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
/-! # Positive Bernstein derivative formula, Release 007 §4.3
We use honest polynomial derivatives (not a syntactic formal derivative supplied as a hypothesis).
-/
noncomputable section
open scoped BigOperators Polynomial unitInterval Topology
open Polynomial Filter
namespace Release007.Analytic

/-- A Bernstein polynomial on real sample values, as an actual real polynomial. -/
def polynomialApprox (n : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1), C (f k) * bernsteinPolynomial ℝ n k

private theorem sum_step {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R)
    (h : f (n+1) = 0) :
    (∑ k ∈ Finset.range (n+1), f (k+1)) + f 0 = ∑ k ∈ Finset.range (n+1), f k := by
  calc
    _ = ∑ k ∈ Finset.range ((n+1)+1), f k := (Finset.sum_range_succ' f (n+1)).symm
    _ = _ := by rw [Finset.sum_range_succ, h, add_zero]

/-- Finite-difference derivative formula, including both endpoint terms. -/
theorem derivative_polynomialApprox (n : ℕ) (f : ℕ → ℝ) :
    (polynomialApprox (n+1) f).derivative =
    polynomialApprox n (fun k => (n+1 : ℝ) * (f (k+1) - f k)) := by
  classical
  let b := bernsteinPolynomial ℝ n
  let a : ℝ[X] := (n : ℝ[X]) + 1
  have hz : b (n+1) = 0 := bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self _)
  have hshift := sum_step n (fun k => C (f k) * b k) (by simp [hz])
  unfold polynomialApprox
  rw [map_sum, Finset.sum_range_succ']
  simp_rw [Polynomial.derivative_C_mul]
  rw [bernsteinPolynomial.derivative_zero]
  simp_rw [bernsteinPolynomial.derivative_succ_aux]
  simp only [Nat.add_sub_cancel, Nat.cast_succ, map_mul, map_sub, map_add, map_natCast, map_one]
  change ((∑ k ∈ Finset.range (n+1), C (f (k+1)) * (a * (b k - b (k+1)))) +
    C (f 0) * (-a * b 0)) = ∑ k ∈ Finset.range (n+1), a * (C (f (k+1)) - C (f k)) * b k
  have hleft (k : ℕ) : C (f (k+1)) * (a * (b k - b (k+1))) =
      a * (C (f (k+1)) * b k - C (f (k+1)) * b (k+1)) := by ring
  have hright (k : ℕ) : a * (C (f (k+1)) - C (f k)) * b k =
      a * (C (f (k+1)) * b k - C (f k) * b k) := by ring
  simp_rw [hleft, hright, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hshift]
  ring

theorem polynomialApprox_eval (n : ℕ) (f : ℕ → ℝ) (x : unitInterval) :
    (polynomialApprox n f).eval (x : ℝ) =
      ∑ k : Fin (n+1), f k * bernstein n k x := by
  unfold polynomialApprox
  rw [Polynomial.eval_finset_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [bernstein_apply, bernsteinPolynomial]

theorem polynomialApprox_hasDerivAt (n : ℕ) (f : ℕ → ℝ) (x : unitInterval) :
    HasDerivAt (fun t : ℝ => (polynomialApprox (n+1) f).eval t)
      (∑ k : Fin (n+1), (((n+1 : ℝ) * (f (k.val+1) - f k.val)) * bernstein n k x)) (x : ℝ) := by
  convert (polynomialApprox (n+1) f).hasDerivAt (x : ℝ) using 1
  rw [derivative_polynomialApprox, polynomialApprox_eval]

/-- Both endpoints k/(n+1), (k+1)/(n+1) bracket the degree-n sample k/n.
This is what permits comparing degree-(n+1) secants with a degree-n derivative approximation. -/
theorem node_bracket (n : ℕ) (hn : n ≠ 0) (k : Fin (n+1)) :
    0 ≤ (k.val : ℝ)/(n+1) ∧
    (k.val : ℝ)/(n+1) ≤ (k.val : ℝ)/n ∧
    (k.val : ℝ)/n ≤ ((k.val : ℝ)+1)/(n+1) ∧
    ((k.val : ℝ)+1)/(n+1) ≤ 1 ∧
    ((k.val : ℝ)+1)/(n+1) - (k.val : ℝ)/(n+1) = (1:ℝ)/(n+1) := by
  have nh : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have nh' : (0:ℝ) < n+1 := by linarith
  have kh : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have kn : (k.val : ℝ) ≤ n := by exact_mod_cast k.is_le
  refine ⟨div_nonneg kh nh'.le, (div_le_div_iff₀ nh' nh).2 ?_,
    (div_le_div_iff₀ nh nh').2 ?_, (div_le_one nh').2 ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith
  · ring

/-- Uniform secant-to-derivative convergence in one distinguished coordinate,
uniform also in arbitrary parameters Y. The assumption on the derivative is
ordinary `HasDerivAt`, not convergence of differences. -/
theorem uniform_forward_diff {Y : Type*} [PseudoMetricSpace Y]
    (f g : ℝ → Y → ℝ) (hd : ∀ t y, HasDerivAt (fun s => f s y) (g t y) t)
    (hu : UniformContinuous (fun p : unitInterval × Y => g p.1 p.2))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin (n+1), ∀ y : Y,
      |(n+1 : ℝ) * (f (((k.val : ℝ)+1)/(n+1)) y - f ((k.val : ℝ)/(n+1)) y)
        - g ((k.val : ℝ)/n) y| < ε := by
  classical
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const hδ
  filter_upwards [ht, eventually_ne_atTop (0 : ℕ)] with n hn h0 k y
  have nh : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nh' : (0:ℝ) < n+1 := by linarith
  obtain ⟨ha,har,hrb,hb,hs⟩ := node_bracket n h0 k
  let a : ℝ := (k.val : ℝ)/(n+1)
  let b : ℝ := ((k.val : ℝ)+1)/(n+1)
  let r : ℝ := (k.val : ℝ)/n
  have hs' : b-a = 1/(n+1) := hs
  have hab : a < b := sub_pos.mp (hs' ▸ (one_div_pos.mpr nh'))
  obtain ⟨c, ⟨hac,hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope
    (fun s => f s y) (fun s => g s y) hab
    (fun t _ => (hd t y).continuousAt.continuousWithinAt)
    (fun t _ => hd t y)
  have hval : g c y = (n+1 : ℝ) * (f b y - f a y) := by
    rw [hc, hs', div_div_eq_mul_div]
    ring
  have hwidth : b-a < δ := by
    rw [hs']
    exact lt_of_le_of_lt (one_div_le_one_div_of_le nh (by linarith)) hn
  let c' : unitInterval := ⟨c, ha.trans hac.le, hcb.le.trans hb⟩
  let r' : unitInterval := ⟨r, ha.trans har, hrb.trans hb⟩
  have hdist : dist (c',y) (r',y) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change |c-r| < δ
    apply abs_lt.mpr
    constructor <;> linarith
  have near := hm hdist
  change |g c y - g r y| < ε at near
  rw [hval] at near
  exact near

#print axioms uniform_forward_diff
#print axioms derivative_polynomialApprox
#print axioms polynomialApprox_hasDerivAt
end Release007.Analytic
