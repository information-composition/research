import Release007.AnalyticDerivatives
import Release007.AnalyticMixed

/-! # Uniform coordinate-derivative convergence for finite tensor Bernstein polynomials
In a finite cube, mark the differentiated coordinate (`none`); arbitrary many
other coordinates are indexed by `D`. We identify the polynomial in that coordinate
exactly, and show convergence of its genuine derivative uniformly in all coordinates.
-/
noncomputable section
open scoped BigOperators Polynomial unitInterval Topology
open Polynomial Filter
namespace Release007.Analytic
variable {D K : Type*} [Fintype D] [DecidableEq D]

theorem optionGridSum [Fintype K] (g : K → (D → K) → ℝ) :
    (∑ m : Option D → K, g (m none) (fun i => m (some i))) =
      ∑ k, ∑ m : D → K, g k m := by
  classical
  let e := Equiv.piOptionEquivProd (α := D) (β := fun _ => K)
  calc
    _ = ∑ p : K × (D → K), g p.1 p.2 :=
      e.sum_comp (fun p : K × (D → K) => g p.1 p.2)
    _ = _ := Fintype.sum_prod_type _

/-- Samples of a scalar function on the distinguished coordinate and the residual cube. -/
def jointSamples (n : ℕ) (f : ℝ → Cube D → ℝ) (m : Grid (Option D) n) : ℝ :=
  f (((m none).val : ℝ)/n) (nodes n (fun i => m (some i)))

def coordinates (t : ℝ) (y : Cube D) : Option D → ℝ
  | none => t
  | some i => y i

def rectPoly (n : ℕ) (f : ℝ → Cube D → ℝ) (y : Cube D) : ℝ[X] :=
  polynomialApprox n (fun k => cubeApprox n (fun z => f ((k:ℝ)/n) z) y)

/-- The actual tensor Bernstein polynomial, at arbitrary real t along the
distinguished coordinate, is exactly the slice polynomial. -/
theorem tensor_eq_rectPoly (n : ℕ) (f : ℝ → Cube D → ℝ) (t : ℝ) (y : Cube D) :
    tensorBernstein n (jointSamples n f) (coordinates t y) = (rectPoly n f y).eval t := by
  classical
  let basis (k : Fin (n+1)) (x : ℝ) :=
    (n.choose k.val : ℝ) * x ^ k.val * (1-x) ^ (n-k.val)
  have hy (i : D) (k : Fin (n+1)) : basis k (y i) = bernstein n k (y i) := (bernstein_apply _ _ _).symm
  have hx (k : Fin (n+1)) : (bernsteinPolynomial ℝ n k.val).eval t = basis k t := by
    simp [basis, bernsteinPolynomial]
  unfold tensorBernstein jointSamples
  change (∑ m : Grid (Option D) n, f (((m none).val : ℝ)/n)
    (nodes n (fun i => m (some i))) * ∏ j, basis (m j) (coordinates t y j)) = _
  simp_rw [Fintype.prod_option, coordinates, hy]
  rw [optionGridSum (fun k z => f ((k.val : ℝ)/n) (nodes n z) *
      (basis k t * ∏ i, bernstein n (z i) (y i)))]
  unfold rectPoly polynomialApprox
  rw [Polynomial.eval_finset_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hx]
  unfold cubeApprox prob
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The *same* tensor Bernstein polynomials whose values are controlled by
`cube_uniform` converge in a distinguished coordinate derivative, uniformly in
that coordinate and all the other coordinates. Only actual differentiability
and joint continuity of that partial derivative on the cube are assumed. -/
theorem tensor_derivative_uniform (f g : ℝ → Cube D → ℝ)
    (hd : ∀ t y, HasDerivAt (fun s => f s y) (g t y) t)
    (hc : Continuous (fun p : unitInterval × Cube D => g p.1 p.2))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : unitInterval, ∀ y : Cube D,
      |deriv (fun t => tensorBernstein (n+1) (jointSamples (n+1) f) (coordinates t y))
        (x : ℝ) - g x y| < ε := by
  classical
  let G : C(unitInterval × Cube D,ℝ) := ⟨_, hc⟩
  have hfd := uniform_forward_diff f g hd (CompactSpace.uniformContinuous_of_continuous hc)
    (ε/2) (half_pos hε)
  filter_upwards [hfd, rect_uniform_mixed G (ε/2) (half_pos hε)] with n hf hg x y
  let slope (k : Fin (n+1)) (u : Cube D) := (n+1 : ℝ) *
    (f (((k.val:ℝ)+1)/(n+1)) u - f ((k.val:ℝ)/(n+1)) u)
  have hder : deriv (fun t => tensorBernstein (n+1) (jointSamples (n+1) f) (coordinates t y)) (x : ℝ) =
       ∑ k : Fin (n+1), cubeApprox (n+1) (slope k) y * bernstein n k x := by
    simp_rw [tensor_eq_rectPoly]
    unfold rectPoly
    rw [(polynomialApprox_hasDerivAt _ _ _).deriv]
    apply Finset.sum_congr rfl
    intro k _
    simp [slope, cube_smul, cube_sub]
  rw [hder]
  have hb : |∑ k : Fin (n+1), cubeApprox (n+1) (slope k) y * bernstein n k x -
          rectApprox n (n+1) G x y| ≤ ε/2 := by
    apply weighted_diff_bound (fun k : Fin (n+1) => bernstein n k x)
      (fun k => cubeApprox (n+1) (slope k) y)
      (fun k => cubeApprox (n+1) (fun u => G (bernstein.z k,u)) y) (fun _ => bernstein_nonneg)
      (bernstein.probability n x)
    intro k
    exact cube_contraction _ _ _ _ (fun u => (hf k u).le) _
  calc
    _ ≤ |∑ k : Fin (n+1), cubeApprox (n+1) (slope k) y * bernstein n k x -
             rectApprox n (n+1) G x y| + |rectApprox n (n+1) G x y - G (x,y)| :=
      abs_sub_le _ _ _
    _ < _ := by linarith [hg x y]

#print axioms tensor_eq_rectPoly
#print axioms tensor_derivative_uniform
end Release007.Analytic
