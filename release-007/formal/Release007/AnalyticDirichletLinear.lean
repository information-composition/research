import Release007.AnalyticDirichlet
/-! # Actual affine pushforward under arbitrary linear maps
In particular, probing a convexly mixed denominator matrix with one fixed
ray has the true scalar Dirichlet law of its ray values. -/
noncomputable section
namespace Release007.Analytic
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
theorem dirAvg_map_linear (L : E→ₗ[ℝ] F) (n : ℕ) (p : Fin (n+1)→ℝ) (v : Fin (n+1)→E)
    (f : F→ℝ) :
    dirAvg n p (fun i=>L (v i)) f=dirAvg n p v (fun y=>f (L y)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [dirAvg,dirAvg,ih]
    congr 1
    funext y
    apply betaAvg_congr
    intro x hx
    simp [blend]
#print axioms dirAvg_map_linear
end Release007.Analytic