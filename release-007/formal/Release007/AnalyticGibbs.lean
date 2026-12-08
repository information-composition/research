import Release007.InductionRelativeRigidity
import Release007.AnalyticQuantumCompact
/-! # Unnormalized finite-dimensional Gibbs principle for the genuine center

For arbitrary noncommuting faithful tuples, the trace exponential of their
weighted matrix logs is the maximum of R ↦ tr R − ∑ αᵢD(R∥Hᵢ) over faithful
unnormalized R.  The proof of Klein's inequality uses the actual two spectral
bases and the scalar tangent inequality for log. No entropy axiom. -/
noncomputable section
open Matrix Set NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Center
open Release007.Induction.Relative
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

private theorem reverse_ratio {A B : Operator I} (a : Spec A) (b : Spec B) (i j : I) :
    weight b a j i = weight a b i j*ratio a b i j := by
  have he : b.Uᴴ*a.U=(a.Uᴴ*b.U)ᴴ := by simp
  have hnorm : Complex.normSq ((b.Uᴴ*a.U) j i)=Complex.normSq ((a.Uᴴ*b.U) i j) := by
    rw [he];simp [Matrix.conjTranspose_apply,Complex.star_def]
  unfold weight ratio
  rw [hnorm];field_simp [(b.pos j).ne'] <;> ring

/-- Klein's inequality with the correct raw trace terms, including
unnormalized matrices with different trace. -/
theorem klein (A B : Operator I) (ha : A.PosDef) (hb : B.PosDef) :
    B.trace.re-A.trace.re≤Graded.rawKL B A := by
  let a:=canonical A ha;let b:=canonical B hb
  rw [rawKL_sum a b hb.isHermitian,mass_sum a b,mass_sum b a,Finset.sum_comm (f:=fun i j=>weight b a j i),
    ←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro j _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum;intro i _
  have hw : 0≤weight a b i j := mul_nonneg (b.pos j).le (Complex.normSq_nonneg _)
  have hs:=Real.log_le_sub_one_of_pos (div_pos (a.pos i) (b.pos j))
  rw [reverse_ratio a b i j]
  change weight a b i j-weight a b i j*ratio a b i j≤weight a b i j*(-Real.log (ratio a b i j))
  have H : 1-ratio a b i j≤ -Real.log (ratio a b i j) := by dsimp only [ratio];linarith
  simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left H hw

def logMean (H : K→Operator I) (α : K→ℝ) := ∑i,α i • CFC.log (H i)
def optimizer (H : K→Operator I) (α : K→ℝ) := NormedSpace.exp (logMean H α)
def moment (H : K→Operator I) (α : K→ℝ) := (optimizer H α).trace.re
def freeEnergy (H : K→Operator I) (α : K→ℝ) (R : Operator I) := R.trace.re-∑i,α i*Graded.rawKL R (H i)

theorem logMean_selfAdjoint (H : K→Operator I) (α : K→ℝ) : IsSelfAdjoint (logMean H α) := by
  apply isSelfAdjoint_sum;intro i _
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all (α i)) (cfc_predicate _ _)

theorem optimizer_pos (H : K→Operator I) (α : K→ℝ) : (optimizer H α).PosDef := by
  unfold optimizer
  rw [←CFC.real_exp_eq_normedSpace_exp (logMean_selfAdjoint H α)]
  apply Matrix.IsStrictlyPositive.posDef
  exact (cfc_isStrictlyPositive_iff Real.exp _ Real.continuous_exp.continuousOn (logMean_selfAdjoint H α)).2
    (fun x _=>Real.exp_pos x)

theorem log_optimizer (H : K→Operator I) (α : K→ℝ) : CFC.log (optimizer H α)=logMean H α :=
    CFC.log_exp _ (logMean_selfAdjoint H α)

theorem cost_sum (H : K→Operator I) {α : K→ℝ} (ht : ∑i,α i=1) (R : Operator I) :
    (∑i,α i*Graded.rawKL R (H i))=Graded.rawKL R (optimizer H α) := by
  unfold Graded.rawKL
  rw [log_optimizer]
  simp only [logMean,Matrix.mul_sub,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_sum,
    Matrix.trace_smul,Complex.sub_re,Complex.re_sum,Complex.smul_re,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,←Finset.sum_mul,ht,one_mul]

/-- The whole raw Gibbs variational theorem; both inequality for every
faithful candidate and actual attainment by a faithful, unnormalized optimizer. -/
theorem gibbs (H : K→Operator I) {α : K→ℝ} (ht : ∑i,α i=1) :
    (∀R : Operator I,R.PosDef→freeEnergy H α R≤moment H α) ∧
    freeEnergy H α (optimizer H α)=moment H α := by
  constructor
  · intro R hr
    have hk:=klein (optimizer H α) R (optimizer_pos H α) hr
    unfold freeEnergy moment
    rw [cost_sum H ht];linarith
  · unfold freeEnergy moment
    rw [cost_sum H ht]
    simp [Graded.rawKL]

#print axioms klein
#print axioms optimizer_pos
#print axioms gibbs
end Release007.Analytic.Center