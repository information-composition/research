import Release007.AnalyticMatrixTails
import Release007.AnalyticKrausEquality
/-! # The minus sign in the common-grid reduction
The negative trace hinge is the positive trace hinge minus the raw trace,
including at singular thresholds. On nonsingular bands its maximizing projector
is the complementary projector. -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem effect_complement {E : Mat I} (h : Effect E) : Effect (1-E) :=
  ⟨h.2,by simpa using h.1⟩

private theorem trace_flip (E X : Mat I) :
     ((1-E)*(-X)).trace.re=(E*X).trace.re-X.trace.re := by
  simp [Matrix.sub_mul,Matrix.trace_sub]

theorem negative_affine {X : Mat I} (hX : X.IsHermitian) :
    positiveTrace hX.neg=positiveTrace hX-X.trace.re := by
  have plus := projector_attains hX
  have minus := projector_attains hX.neg
  have lo := true_positive_trace hX.neg (1-positiveProjector hX) (effect_complement plus.1)
  rw [trace_flip,plus.2.2] at lo
  have hi := true_positive_trace hX (1-positiveProjector hX.neg) (effect_complement minus.1)
  have flip := trace_flip (positiveProjector hX.neg) (-X)
  rw [neg_neg] at flip
  rw [flip,minus.2.2] at hi
  simp only [Matrix.trace_neg,Complex.neg_re] at hi
  linarith

theorem negative_projector {X : Mat I} (hX : X.IsHermitian) (hn : X.det≠0) :
    positiveProjector hX.neg=1-positiveProjector hX := by
  symm
  apply unique_maximizer hX.neg (effect_complement (projector_attains hX).1)
  · intro i hi
    have hdet : (-X).det≠0 := by rw [Matrix.det_neg];exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
    apply hdet;rw [hX.neg.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · rw [trace_flip,(projector_attains hX).2.2,negative_affine]

#print axioms negative_affine
#print axioms negative_projector
end Release007.Analytic.QuantumHinge
