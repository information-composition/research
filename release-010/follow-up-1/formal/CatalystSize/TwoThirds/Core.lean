import CatalystSize.TwoThirds.Poly

/-! # The analytic core of D2: a continuing class serves only nearby nodes

Interface between the class reduction (`Classes.lean`) and the analysis of §§3.2-3.5.
A *continuing* class of size `n ≤ m` comes with real polynomial outcome eigenvalues `Q y`
of degree at most four summing to the cleared total `F = B S`. The class supplies a common
complex eigenvector of the cleared pencils at every complex parameter, and a positive common
eigenvector of the raw pencils at every real parameter where all raw inputs are positive.
The conclusion: two nodes in `[u/4, u/2]` with error at most `3δ` are closer than
`n u/(1024 m)`. -/

open Polynomial

noncomputable section
namespace Release010.TwoThirds

/-- The hypotheses delivered by a continuing class. -/
structure ContinuingClass (m : ℕ) (Z : Type*) [Fintype Z] where
  B : Fin 2 → Fin 3 → Z → Z → ℝ
  B_nonneg : ∀ y x j k, 0 ≤ B y x j k
  col : ∀ x k, ∑ y, ∑ j, B y x j k = 1
  Q : Fin 2 → ℝ[X]
  Q_deg : ∀ y, (Q y).natDegree ≤ 4
  Q_sum : Q 0 + Q 1 = Fp m
  cx : ∀ z : ℂ, ∃ w : Z → ℂ, w ≠ 0 ∧ ∀ y j,
    ∑ x, ∑ k, (Pin m x).eval₂ Complex.ofRealHom z * (B y x j k : ℂ) * w k =
      (Q y).eval₂ Complex.ofRealHom z * w j
  far : ∀ t : ℝ, (Bp m).eval t ≠ 0 → (∀ x, 0 < raw m t x) → ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
    ∀ y j, ∑ x, ∑ k, raw m t x * B y x j k * r k = (Q y).eval t / (Bp m).eval t * r j

/-- The raw plus-output error of the class at a real parameter. -/
def ContinuingClass.err {m : ℕ} {Z : Type*} [Fintype Z] (K : ContinuingClass m Z) (t : ℝ) : ℝ :=
  (K.Q 0).eval t / (Bp m).eval t - rawOut m t 0

end Release010.TwoThirds
