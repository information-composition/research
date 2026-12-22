import CatalystSize.PR3CubeRoot.Final
import CatalystSize.PR3CubeRoot.Quantum

/-! # FIXED PR #3: every finite selection has `M_ε ≤ ⌈2^120 ε^(-1/3)⌉`

The exact-product chart of the PR #3 instrument (see ../pr3-cube-root.md) with `a = 1/4`, `ζ = (3+4i)/5`.
The proof (AG1–AG3) is in `CatalystSize/PR3CubeRoot/`, on definitionally equal copies of the
definitions below (namespace `PR3H`):
* `Tangent`: one-label retained tangent pieces near the roots of `L` (section P);
* `Polygon`, `Mixture`: the `N`-gon encoding, shift mixtures and rank-one operations (R);
* `CubicAlg`: the modified operations (AG2) and the exact input-one change, `key_identity` (AG3);
* `CubicGood`: one cubic piece on `N` labels with error `b (z-t)^3`;
* `Arm`, `ArmCover`, `Final`: octave shells around the roots `(11-4√7)/3` and `1`, the count;
* `Quantum`: the faithful qubit witness with the actual PR #3 maps. -/

namespace Release010.Approximate.PR3

noncomputable def D (z : ℝ) : ℝ := 5*z^2 - 6*z + 5
noncomputable def Nf (z : ℝ) : ℝ := 4 * D z + (1 - z) * (5 - 3*z)
noncomputable def f (z : ℝ) : ℝ := Nf z / (8 * D z)
noncomputable def S (z : ℝ) : ℝ := 1/4 + (3/4) * z * f z
/-- normalized input row (p0, p1, p2) = (z f, a(1-z), a z (1-f)) / S -/
noncomputable def row (z : ℝ) : Fin 3 → ℝ :=
  ![z * f z / S z, (1/4) * (1 - z) / S z, (1/4) * z * (1 - f z) / S z]
/-- output row (plus, minus) = (a f / S, 1 - a f / S) -/
noncomputable def out (z : ℝ) : Fin 2 → ℝ :=
  ![(1/4) * f z / S z, 1 - (1/4) * f z / S z]

theorem row_eq_helper : row = PR3H.row := rfl
theorem out_eq_helper : out = PR3H.out := rfl

theorem cost_le_cube_root {k : ℕ} (z : Fin k → ℝ)
    (hz : ∀ i, 0 < z i ∧ z i < 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Mε (fun i => row (z i)) (fun i => out (z i)) ε ≤
      ((⌈(2:ℝ)^(120:ℕ) * ε ^ (-(1/3 : ℝ))⌉₊ : ℕ) : ℕ∞) := by
  rw [row_eq_helper, out_eq_helper]
  exact PR3H.cost_le_cube_root z hz hε hε1

theorem chart_faithful {k : ℕ} (z : Fin k → ℝ)
    (hz : ∀ i, 0 < z i ∧ z i < 1) :
    Nonempty (FaithfulQubitWitness (fun i => row (z i)) (fun i => out (z i))) := by
  rw [row_eq_helper, out_eq_helper]
  exact PR3H.chart_faithful z hz

end Release010.Approximate.PR3

#print axioms Release010.Approximate.PR3.cost_le_cube_root
#print axioms Release010.Approximate.PR3.chart_faithful
