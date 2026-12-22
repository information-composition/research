import CatalystSize.Approximate

/-! # PR #3 raw chart (helper copy)

These are definitionally the same as the definitions in `CatalystSize/PR3CubeRoot.lean`;
the main file restates them verbatim and transfers results by `rfl`. -/

noncomputable section
namespace Release010.Approximate.PR3H

noncomputable def D (z : ℝ) : ℝ := 5*z^2 - 6*z + 5
noncomputable def Nf (z : ℝ) : ℝ := 4 * D z + (1 - z) * (5 - 3*z)
noncomputable def f (z : ℝ) : ℝ := Nf z / (8 * D z)
noncomputable def S (z : ℝ) : ℝ := 1/4 + (3/4) * z * f z
noncomputable def row (z : ℝ) : Fin 3 → ℝ :=
  ![z * f z / S z, (1/4) * (1 - z) / S z, (1/4) * z * (1 - f z) / S z]
noncomputable def out (z : ℝ) : Fin 2 → ℝ :=
  ![(1/4) * f z / S z, 1 - (1/4) * f z / S z]

end Release010.Approximate.PR3H
