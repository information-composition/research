import Release007.AnalyticMatrixTails
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Finite genuine sign breakpoints for a noncommuting affine pencil
The sign-band exceptional set is computed from one nonzero determinant
polynomial. No continuity of ordered eigenvalues, simple spectrum, or
algebraic input coefficients are required. -/
noncomputable section
open Matrix Set Polynomial
open scoped Polynomial Matrix ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

def entryPencil (A B : Mat I) : Matrix I I ℂ[X] := fun i j => C (A i j)-X*C (B i j)

theorem eval_det_pencil (A B : Mat I) (t : ℝ) :
    (entryPencil A B).det.eval (t:ℂ)=(A-t • B).det := by
  have h := (evalRingHom (t:ℂ)).map_det (entryPencil A B)
  convert h using 1
  congr 1
  ext i j
  simp [entryPencil,Complex.real_smul]
  ring

theorem nonzero_det_polynomial {A B : Mat I} (hA : A.PosDef) : (entryPencil A B).det≠0 := by
  intro h
  have e := eval_det_pencil A B 0
  rw [h] at e
  exact hA.det_pos.ne' (by simpa using e.symm)

theorem finite_singular_thresholds {A B : Mat I} (hA : A.PosDef) (hB : B.IsHermitian) :
    {t : ℝ | ∃i,(pencil_hermitian hA.1 hB t).eigenvalues i=0}.Finite := by
  classical
  let p := (entryPencil A B).det
  have hp : p≠0 := nonzero_det_polynomial hA
  have hfin := (Polynomial.finite_setOf_isRoot hp).preimage (f:=Complex.ofReal) Complex.ofReal_injective.injOn
  apply hfin.subset
  intro t h
  obtain ⟨i,hi⟩ := h
  change p.eval (t:ℂ)=0
  rw [show p.eval (t:ℂ)=(A-t • B).det from eval_det_pencil A B t,
      (pencil_hermitian hA.1 hB t).det_eq_prod_eigenvalues]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]

#print axioms finite_singular_thresholds
end Release007.Analytic.QuantumHinge
