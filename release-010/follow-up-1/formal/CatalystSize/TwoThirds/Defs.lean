import CatalystSize.Approximate

/-! # The two-angle table of D2 at word length one

Paper notation (`proof/D2-lower-bound.md` §3, `r = 1`, `u = m^(-1/2)`), with Lean outcome `0` the plus
outcome (paper mark 2) and outcome `1` the minus outcome (paper mark 1). Physical input `0`
emits plus, input `1` emits minus and input `2` is the measuring input. -/

open Complex

noncomputable section
namespace Release010.TwoThirds

/-- The constant `c = 2^-320`. -/
def cst : ℝ := (2 : ℝ) ^ (-320 : ℤ)

/-- The rotation speed `u = m^(-1/2)`. -/
def uu (m : ℕ) : ℝ := 1 / Real.sqrt m

/-- The second rotation speed `v = u + 1/(D m)`, `D = 2^32`. -/
def vv (m : ℕ) : ℝ := uu m + 1 / (2 ^ 32 * (m : ℝ))

/-- The reset probability `η = c u⁴/m² = c/m⁴`. -/
def eta (m : ℕ) : ℝ := cst / (m : ℝ) ^ 4

/-- The tolerance `δ = c u/m`. -/
def dlt (m : ℕ) : ℝ := cst * uu m / m

/-- `h_j = e_j s_j`. -/
def hh (m : ℕ) : Fin 2 → ℝ := ![-(vv m), uu m]

/-- `s_j`. -/
def ss (m : ℕ) : Fin 2 → ℝ := ![vv m, uu m]

/-- `e_j`. -/
def sg : Fin 2 → ℝ := ![-1, 1]

/-- The real poles `Y_j`. -/
def YY (m : ℕ) : Fin 2 → ℝ := ![eta m / (16 * vv m), -(eta m) / (4 * uu m)]

/-- The offset `j - 1`. -/
def off : Fin 2 → ℝ := ![1, 0]

/-- The rotation phase `ω_j = (1 - i h_j)/(1 + i h_j)`. -/
def om (m : ℕ) (y : Fin 2) : ℂ := (1 - I * hh m y) / (1 + I * hh m y)

/-- `γ_j = 1 - (1-η) ω_j`. -/
def gam (m : ℕ) (y : Fin 2) : ℂ := 1 - (1 - (eta m : ℂ)) * om m y

/-- `1/γ_j`. -/
def rho (m : ℕ) (y : Fin 2) : ℂ := 1 / gam m y

/-- The disk coordinate of the hypothesis, `x = a/(1+it)` with `a = 1/2`. -/
def xx (t : ℝ) : ℂ := (1 / 2 : ℂ) / (1 + I * t)

/-- The measured emission `g_j = 1/2 + 2 Re(β_j x)`, `β_j = e_j i/8`, in closed real form. -/
def gg (y : Fin 2) (t : ℝ) : ℝ := 1 / 2 + sg y * t / (8 * (1 + t ^ 2))

/-- The raw input weight `A_j = (j-1) + t/(4h_j(1-Y_j t)) - 2 Re(β_j(x-a)/γ_j)` in closed
real form. -/
def AA (m : ℕ) (y : Fin 2) (t : ℝ) : ℝ :=
  off y + t / (4 * hh m y * (1 - YY m y * t)) -
    sg y * t * ((rho m y).re + t * (rho m y).im) / (8 * (1 + t ^ 2))

/-- The raw physical input `(A_2, A_1, 1)` in Lean input order. -/
def raw (m : ℕ) (t : ℝ) : Fin 3 → ℝ := ![AA m 0 t, AA m 1 t, 1]

/-- The normaliser `S = 1 + A_1 + A_2`. -/
def SS (m : ℕ) (t : ℝ) : ℝ := 1 + AA m 0 t + AA m 1 t

/-- The raw output `A_j + g_j`. -/
def rawOut (m : ℕ) (t : ℝ) (y : Fin 2) : ℝ := AA m y t + gg y t

/-- The normalised input row. -/
def pRow (m : ℕ) (t : ℝ) (x : Fin 3) : ℝ := raw m t x / SS m t

/-- The normalised output row. -/
def qRow (m : ℕ) (t : ℝ) (y : Fin 2) : ℝ := rawOut m t y / SS m t

/-- The `8m` equally spaced nodes in `(u/4, u/2)`. -/
def node (m : ℕ) (k : Fin (8 * m)) : ℝ :=
  uu m / 4 + ((k : ℝ) + 1 / 2) * (uu m / (32 * m))

/-- The table on `8m` hypotheses. -/
def tabP (m : ℕ) (k : Fin (8 * m)) (x : Fin 3) : ℝ := pRow m (node m k) x

def tabQ (m : ℕ) (k : Fin (8 * m)) (y : Fin 2) : ℝ := qRow m (node m k) y

/-- The hypothesis density with both diagonal entries `1/2` and upper entry `x/2`. -/
def qstate (t : ℝ) : Qubit :=
  !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]

end Release010.TwoThirds
