import Release007.Amplified
import Mathlib.Topology.Instances.Matrix

/-! # Pointwise positive harmonic kernel and integrable upper envelopes -/
open scoped Matrix BigOperators ComplexOrder Kronecker Topology
open Filter
noncomputable section
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {d : ℕ}

def quadratic (M : Operator D) (v : D → ℂ) : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re

omit [DecidableEq D] in
lemma quadratic_nonneg {M : Operator D} (h : M.PosSemidef) (v : D → ℂ) : 0 ≤ quadratic M v :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1

omit [DecidableEq D] in
lemma quadratic_sub (A B : Operator D) (v : D → ℂ) :
    quadratic (A-B) v = quadratic A v - quadratic B v := by
  simp only [quadratic,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

omit [DecidableEq D] in
lemma quadratic_sum {I : Type*} [Fintype I] (A : I → Operator D) (v : D → ℂ) :
    quadratic (∑ i,A i) v = ∑ i, quadratic (A i) v := by
  simp only [quadratic,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]

omit [DecidableEq D] in
lemma quadratic_real_smul (c : ℝ) (A : Operator D) (v : D → ℂ) :
    quadratic ((c : ℂ) • A) v = c * quadratic A v := by
  simp only [quadratic,Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]

omit [DecidableEq D] [DecidableEq E] in
lemma quadratic_mul_push (K : Matrix D E ℂ) (A : Operator E) (v : D → ℂ) :
    quadratic (K*A*Kᴴ) v = quadratic A (Kᴴ *ᵥ v) := by
  simp only [quadratic,Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]

theorem parallelSum_le_summand [Nonempty J] (A : J → Operator D) (ha : ∀ j,(A j).PosDef) (k : J) :
    (A k - parallelSum A).PosSemidef := by
  classical
  let U := fun j : J => if j=k then (1:Operator D) else 0
  have hu : ∑ j,U j = 1 := by simp [U]
  have hE : splitEnergy A U = A k := by
    unfold splitEnergy
    rw [Finset.sum_eq_single k]
    · simp [U]
    · intro i _ hi; simp [U,hi]
    · simp
  have h := splitEnergy_nonneg A (fun j => (ha j).posSemidef) (fun j => U j - splitMat A 1 j)
  rw [parallel_variance A ha U 1 hu, hE,Matrix.conjTranspose_one,Matrix.mul_one, Matrix.one_mul] at h
  exact h

def expParam (z : J → ℝ) (j : J) : ℝ := Real.exp (z j)

def testKernel (A : Option J → Operator D) (z : J → ℝ) (v : D → ℂ) : ℝ :=
  quadratic (parallelSum (amplified d A (expParam z))) (vacuum v)

lemma testKernel_nonneg (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef)
    (z : J → ℝ) (v : D → ℂ) : 0 ≤ testKernel (d := d) A z v :=
  quadratic_nonneg (parallelSum_pos _ (amplified_pos A ha (fun j => Real.exp_pos (z j)))).posSemidef _

omit [Fintype D] [DecidableEq D] in
lemma amplified_exp_component (A : Option J → Operator D) (z : J → ℝ) (j : J) :
    amplified d A (expParam z) (some j) =
      (Real.exp (-(z j)) : ℂ) • ((hoppingMatrix (d := d) j)⁻¹ ⊗ₖ A (some j)) := by
  let c : ℂ := Real.exp (z j)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  letI : Invertible c := invertibleOfNonzero hc
  change (c • hoppingMatrix j)⁻¹ ⊗ₖ A (some j) = _
  rw [Matrix.inv_smul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (hoppingMatrix_pos _).isUnit),
    invOf_eq_inv,Matrix.smul_kronecker]
  simp [c,Real.exp_neg]

lemma testKernel_envelope (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (v : D → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z, testKernel (d := d) A z v ≤ C) ∧
      ∀ z j, testKernel (d := d) A z v ≤ C * Real.exp (-(z j)) := by
  classical
  let u : Word J d × D → ℂ := vacuum v
  let upper : Option J → ℝ
    | none => quadratic ((1 : Operator (Word J d)) ⊗ₖ A none) u
    | some j => quadratic ((hoppingMatrix (d := d) j)⁻¹ ⊗ₖ A (some j)) u
  let C := ∑ j : Option J, |upper j|
  have hC : ∀ k, upper k ≤ C := fun k =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |upper j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k))
  have H (z : J → ℝ) (k : Option J) :
      testKernel (d := d) A z v ≤ quadratic (amplified d A (expParam z) k) u := by
    have h := quadratic_nonneg (parallelSum_le_summand _ (amplified_pos A ha (fun j => Real.exp_pos (z j))) k) u
    rw [quadratic_sub] at h
    exact sub_nonneg.mp h
  refine ⟨C,Finset.sum_nonneg (fun _ _ => abs_nonneg _),fun z => (H z none).trans (hC none),?_⟩
  intro z j
  have h := H z (some j)
  rw [amplified_exp_component,quadratic_real_smul] at h
  exact h.trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC (some j)) (Real.exp_nonneg _))

section Continuity
variable {X : Type*} [TopologicalSpace X]
lemma cont_pd_inv {M : X → Operator D} (hm : Continuous M) (hp : ∀ x,(M x).PosDef) :
    Continuous (fun x => (M x)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (continuousAt_matrix_inv (M x) ?_).comp hm.continuousAt
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mp (hp x).isUnit
  rw [← hu]
  exact NormedRing.inverse_continuousAt u

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma continuous_kronecker_const {M : X → Operator D} (hm : Continuous M) (A : Operator E) :
    Continuous (fun x => M x ⊗ₖ A) := by
  apply continuous_matrix
  intro i j
  exact (hm.matrix_elem i.1 j.1).mul continuous_const

lemma testKernel_continuous (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (v : D → ℂ) :
    Continuous (fun z => testKernel (d := d) A z v) := by
  let u : Word J d × D → ℂ := vacuum v
  have hf (k : Option J) : Continuous (fun z : J → ℝ => wordFactor d (expParam z) k) := by
    cases k with
    | none => exact continuous_const
    | some j =>
      change Continuous (fun z : J → ℝ => ((Real.exp (z j) : ℂ) • hoppingMatrix (d := d) j)⁻¹)
      apply cont_pd_inv _ (fun z : J → ℝ => scaledHop_pos j (Real.exp_pos (z j)))
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply j))).smul continuous_const
  have hA (k : Option J) : Continuous (fun z : J → ℝ => amplified d A (expParam z) k) :=
    continuous_kronecker_const (hf k) _
  have invert (k : Option J) := cont_pd_inv (hA k) (fun z => amplified_pos A ha (fun j => Real.exp_pos (z j)) k)
  have hsum := continuous_finset_sum Finset.univ (fun k _ => invert k)
  have total := cont_pd_inv hsum (fun z => inverseSum_pos _ (amplified_pos A ha (fun j => Real.exp_pos (z j))))
  exact Complex.continuous_re.comp (continuous_const.dotProduct (total.matrix_mulVec (continuous_const (y:=u))))

end Continuity
end Release007.Harmonic

