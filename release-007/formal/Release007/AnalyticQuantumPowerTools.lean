import Release007.AnalyticQuantumPowerTrace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
/-! # Matrix CFC tools for the actual sandwiched power in (11) -/
noncomputable section
open Matrix Unitary Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem trace_cfc_of_charpoly {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly=B.charpoly) (f : ℝ→ℝ) : (cfc f A).trace.re=(cfc f B).trace.re := by
  rw [trace_cfc_real hA,trace_cfc_real hB]
  rw [(hA.eigenvalues_eq_eigenvalues_iff hB).2 h]

theorem trace_rpow_wwstar (W : Mat I) (s : ℝ) :
    (((W*Wᴴ)^s).trace).re=(((Wᴴ*W)^s).trace).re := by
  have h₁ : (W*Wᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have h₂ : (Wᴴ*W).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  rw [CFC.rpow_eq_cfc_real h₁.nonneg,CFC.rpow_eq_cfc_real h₂.nonneg]
  exact trace_cfc_of_charpoly h₁.1 h₂.1 (Matrix.charpoly_mul_comm ..) _

theorem pd_smul_rpow {A : Mat I} (hA : A.PosDef) {c : ℝ} (hc : 0<c) (r : ℝ) :
    (c • A)^r=c^r • (A^r) := by
  have hA₀ := hA.posSemidef.nonneg
  have hcA : 0≤ c • A := smul_nonneg hc.le hA₀
  have hfin : (spectrum ℝ A).Finite := by rw [hA.1.spectrum_real_eq_range_eigenvalues];exact finite_range _
  rw [CFC.rpow_eq_cfc_real hcA,CFC.rpow_eq_cfc_real hA₀,
    ←cfc_comp_smul (p:=IsSelfAdjoint) (R:=ℝ) c (fun x : ℝ=>x^r) A ((hfin.image _).continuousOn _) hA.1,
    ←cfc_smul (p:=IsSelfAdjoint) (R:=ℝ) (c^r) (fun x : ℝ=>x^r) A (hfin.continuousOn _)]
  apply cfc_congr
  intro x hx
  have hx₀ : 0≤x := by
    rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨j,rfl⟩ := hx;exact (hA.eigenvalues_pos _).le
  exact Real.mul_rpow hc.le hx₀

/-- A negative fractional power is order reversing on positive definite
matrices when its absolute exponent lies in [0,1]. -/
theorem pd_negative_antitone {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef)
    (hab : A≤B) {r : ℝ} (hr : r∈Icc (0:ℝ) 1) : B^(-r)≤A^(-r) := by
  letI : CStarAlgebra (Mat I) := {}
  have hInv : B^(-1:ℝ)≤A^(-1:ℝ) := CStarAlgebra.rpow_neg_one_le_rpow_neg_one hab hA.isStrictlyPositive
  have h := (CFC.monotone_rpow (A:=Mat I) hr) hInv
  simpa only [CFC.rpow_rpow B (-1:ℝ) r hB.isUnit (by norm_num) hB.posSemidef.nonneg,
    CFC.rpow_rpow A (-1:ℝ) r hA.isUnit (by norm_num) hA.posSemidef.nonneg,neg_one_mul] using h

#print axioms trace_rpow_wwstar
#print axioms pd_smul_rpow
#print axioms pd_negative_antitone
end Release007.Analytic.QuantumHinge