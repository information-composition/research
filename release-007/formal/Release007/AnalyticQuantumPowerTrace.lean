import Release007.AnalyticQuantumHinge
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
/-! # Tracial monotonicity of all real powers ≥ 1, not operator monotonicity
Different matrices need NOT commute. In the smaller matrix's eigenbasis the
larger matrix's diagonal is mixed by the doubly-stochastic squared unitary
entries. Scalar Jensen and the Loewner inequality on diagonal entries suffice. -/
noncomputable section
set_option maxHeartbeats 900000
open Matrix Unitary Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

def unitWeight (U : unitary (Mat I)) (i j : I) := Complex.normSq ((U:Mat I) i j)

theorem rotate_diag (U : unitary (Mat I)) (d : I→ℝ) (i : I) :
    ((conjStarAlgAut ℂ (Mat I) U (diagonalPencil d)) i i).re = ∑j,unitWeight U i j*d j := by
  change (((U:Mat I)*diagonalPencil d*(U:Mat I)ᴴ) i i).re=_
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [diagonalPencil,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.mul_re,Complex.mul_im,
    unitWeight,Complex.normSq_apply];ring

theorem unitWeight_row (U : unitary (Mat I)) (i : I) : ∑j,unitWeight U i j=1 := by
  have h := rotate_diag U (fun _=>1) i
  have h1 : diagonalPencil (fun _ : I=>1)=1 := by ext a b;by_cases he:a=b <;> simp [diagonalPencil,he,Matrix.one_apply]
  simpa only [h1,map_one,Matrix.one_apply_eq,Complex.one_re,mul_one] using h.symm

theorem unitWeight_col (U : unitary (Mat I)) (j : I) : ∑i,unitWeight U i j=1 := by
  have h := unitWeight_row (star U) j
  simpa [unitWeight,star_eq_conjTranspose,Matrix.conjTranspose_apply] using h

theorem trace_cfc_real {A : Mat I} (hA : A.IsHermitian) (f : ℝ→ℝ) :
    (cfc f A).trace.re=∑i,f (hA.eigenvalues i) := by
  rw [hA.cfc_eq,IsHermitian.cfc,rotate_trace]
  simp [Matrix.trace,Complex.re_sum]

/-- Trace preserves Loewner order after applying any scalar increasing, convex
real function on the positive half-line, without alleging operator monotonicity. -/
theorem trace_convex_mono {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (hab : A≤B)
    (f : ℝ→ℝ) (hf : ConvexOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0)) :
    (cfc f A).trace.re ≤ (cfc f B).trace.re := by
  rw [trace_cfc_real hA.1,trace_cfc_real hB.1]
  let V := hA.1.eigenvectorUnitary
  let U := star V*hB.1.eigenvectorUnitary
  let D := diagonalPencil hA.1.eigenvalues
  let T := conjStarAlgAut ℂ (Mat I) (star V)
  have hD : T A = D := by
    change conjStarAlgAut ℂ (Mat I) (star hA.1.eigenvectorUnitary) A = _
    exact hA.1.conjStarAlgAut_star_eigenvectorUnitary
  have hT : T B=conjStarAlgAut ℂ (Mat I) U (diagonalPencil hB.1.eigenvalues) := by
    change conjStarAlgAut ℂ _ (star V) B=_
    exact (congrArg (conjStarAlgAut ℂ (Mat I) (star V)) hB.1.spectral_theorem).trans
      (conjStarAlgAut_mul_apply (star V) hB.1.eigenvectorUnitary _).symm
  have hpos : (T B - T A).PosSemidef := by
    rw [←map_sub]
    change (((star V:unitary (Mat I)):Mat I)*(B-A)*((star V:unitary (Mat I)):Mat I)ᴴ).PosSemidef
    exact (show (B-A).PosSemidef from hab).mul_mul_conjTranspose_same _
  have hrow (i : I) : hA.1.eigenvalues i≤∑j,unitWeight U i j*hB.1.eigenvalues j := by
    have h : 0≤((T B-T A) i i).re := (RCLike.nonneg_iff.1 (hpos.diag_nonneg (i:=i))).1
    rw [Matrix.sub_apply,Complex.sub_re,hD,hT,rotate_diag] at h
    simpa [D,diagonalPencil] using sub_nonneg.1 h
  have hbound (i : I) : f (hA.1.eigenvalues i)≤∑j,unitWeight U i j*f (hB.1.eigenvalues j) := by
    apply (hm (hA.eigenvalues_nonneg i) ((hA.eigenvalues_nonneg i).trans (hrow i)) (hrow i)).trans
    simpa only [smul_eq_mul] using hf.map_sum_le (fun j _=>Complex.normSq_nonneg _) (unitWeight_row U i)
      (fun j _ => (hB.eigenvalues_nonneg j : hB.1.eigenvalues j∈Ici 0))
  apply (Finset.sum_le_sum (fun i _=>hbound i)).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,unitWeight_col,one_mul]

theorem trace_rpow_mono {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (hab : A≤B)
    (s : ℝ) (hs : 1≤s) : ((A^s).trace).re≤((B^s).trace).re := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg,CFC.rpow_eq_cfc_real hB.nonneg]
  exact trace_convex_mono hA hB hab _ (convexOn_rpow hs)
    (fun _ hx _ _ hxy=>Real.rpow_le_rpow hx hxy (by linarith))

#print axioms trace_convex_mono
#print axioms trace_rpow_mono
end Release007.Analytic.QuantumHinge