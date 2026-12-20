import CatalystSize.TwoThirds.Table

/-! # Constants at the complex pole `t = i`

`θ = 1/(ρ₁ - ρ₀)` (paper `d`), `P_x = e_x ρ_x θ` (so `P₀ = -ρ₀θ`, `P₁ = ρ₁θ`, `P₀ + P₁ = 1`),
`R_x = |P_x|`, `ν_x = ω_x P_x / R_x`. -/

open Complex

noncomputable section
namespace Release010.TwoThirds

/-- `θ = 1/(ρ₁ - ρ₀) = γ₀γ₁/(γ₀ - γ₁)`. -/
def th (m : ℕ) : ℂ := 1 / (rho m 1 - rho m 0)

/-- The residue weights at `i`: `P_x = e_x ρ_x θ`. -/
def PP (m : ℕ) (x : Fin 2) : ℂ := (sg x : ℂ) * rho m x * th m

/-- `R_x = |P_x|`. -/
def RR (m : ℕ) (x : Fin 2) : ℝ := ‖PP m x‖

/-- The unit direction `ν_x = ω_x P_x / R_x`. -/
def nu (m : ℕ) (x : Fin 2) : ℂ := om m x * PP m x / (RR m x : ℂ)

/-- The tilt log-ratio `t₀ = log (4/3)`. -/
def tz : ℝ := Real.log (4 / 3)

end Release010.TwoThirds
