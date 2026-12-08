import Release007.HarmonicHomogeneity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # §5: genuine finite positive matrix for the integral harmonic mean -/
open MeasureTheory
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {d : ℕ}

def vacuumFrame (d : ℕ) : Matrix (Word J d × D) D ℂ :=
  fun w a => if w.1.val = [] then (1 : Operator D) w.2 a else 0

omit [Fintype J] [DecidableEq J] in
lemma vacuum_frame_mul (v : D → ℂ) : (vacuumFrame (J := J) d) *ᵥ v = vacuum v := by
  funext ⟨w,a⟩
  by_cases h : w.val = []
  · simpa only [vacuumFrame,vacuum,Matrix.mulVec,dotProduct,if_pos h] using congrFun (Matrix.one_mulVec v) a
  · simp [vacuumFrame,vacuum,h,Matrix.mulVec,dotProduct]

omit [Fintype J] [DecidableEq J] in
lemma vacuum_frame_injective : Function.Injective (vacuumFrame (J := J) d (D := D)).mulVec := by
  intro v w h
  simp only [vacuum_frame_mul] at h
  funext a
  simpa [vacuum] using congrFun h ((⟨[],Nat.zero_le _⟩ : Word J d),a)

def sampleMatrix (A : Option J → Operator D) (z : J → ℝ) : Operator D :=
  (vacuumFrame (J := J) d)ᴴ * parallelSum (amplified d A (expParam z)) * vacuumFrame d

lemma sampleMatrix_pd (A : Option J → Operator D) (ha : ∀ j, (A j).PosDef) (z : J → ℝ) :
    (sampleMatrix (d := d) A z).PosDef := (parallelSum_pos _ (amplified_pos A ha (fun j => Real.exp_pos (z j)))).conjTranspose_mul_mul_same vacuum_frame_injective

lemma sampleMatrix_quadratic (A : Option J → Operator D) (z : J → ℝ) (v : D → ℂ) :
    quadratic (sampleMatrix (d := d) A z) v = testKernel (d := d) A z v := by
  have hw := quadratic_mul_push (vacuumFrame (J := J) d (D := D))ᴴ (parallelSum (amplified d A (expParam z))) v
  simpa only [Matrix.conjTranspose_conjTranspose,vacuum_frame_mul,sampleMatrix,testKernel] using hw

lemma sampleMatrix_cont (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) :
    Continuous (sampleMatrix (d := d) A) := by
  have hf (k : Option J) : Continuous (fun z : J → ℝ => wordFactor d (expParam z) k) := by
    cases k with
    | none => exact continuous_const
    | some j =>
      change Continuous (fun z : J → ℝ => ((Real.exp (z j) : ℂ) • hoppingMatrix (d := d) j)⁻¹)
      apply cont_pd_inv _ (fun z : J → ℝ => scaledHop_pos j (Real.exp_pos (z j)))
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply j))).smul continuous_const
  have hA (k : Option J) : Continuous (fun z : J → ℝ => amplified d A (expParam z) k) :=
    continuous_kronecker_const (hf k) _
  have hinv (k : Option J) := cont_pd_inv (hA k) (fun z => amplified_pos A ha (fun j => Real.exp_pos (z j)) k)
  have hsum := continuous_finset_sum Finset.univ (fun k _ => hinv k)
  have htot := cont_pd_inv hsum (fun z => inverseSum_pos _ (amplified_pos A ha (fun j => Real.exp_pos (z j))))
  exact (continuous_const.matrix_mul htot).matrix_mul continuous_const

/-- An elementary integrability bound. The sharper factor 1/2 is unnecessary. -/
lemma norm_entry_le_diags {M : Operator D} (hm : M.PosSemidef) (a b : D) :
    ‖M a b‖ ≤ (M a a).re + (M b b).re := by
  open scoped MatrixOrder in
    obtain ⟨V,hV⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := M)).mp hm.nonneg
  change M = Vᴴ * V at hV
  rw [hV]
  have hdiag (k : D) : ((Vᴴ * V) k k).re = ∑ i, ‖V i k‖ ^ 2 := by
    simp only [Matrix.mul_apply, Complex.re_sum,Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := V i k)).symm).trans (Complex.normSq_eq_norm_sq _)
  rw [hdiag,hdiag,Matrix.mul_apply,←Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [norm_mul,Matrix.conjTranspose_apply,norm_star]
  nlinarith [sq_nonneg (‖V i a‖ - ‖V i b‖),sq_nonneg ‖V i a‖,sq_nonneg ‖V i b‖]

lemma diagonal_quadratic (M : Operator D) (a : D) : (M a a).re = quadratic M (Pi.single a 1) := by
  simp [quadratic, dotProduct, Pi.single_apply]

def integratedMatrix (d : ℕ) (u : J → ℝ) (A : Option J → Operator D) : Operator D :=
  fun a b => ∫ z : J → ℝ, (logWeight u z : ℂ) * sampleMatrix (d := d) A z a b

lemma matrixEntry_integrable [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ k,(A k).PosDef) (a b : D) :
    Integrable (fun z => (logWeight u z : ℂ) * sampleMatrix (d := d) A z a b) := by
  have hi (i : D) := harmonic_integrable (d := d) u hu hs A ha (Pi.single i 1)
  apply ((hi a).add (hi b)).mono'
    (((Complex.continuous_ofReal.comp (logWeight_cont u)).mul ((sampleMatrix_cont A ha).matrix_elem a b)).aestronglyMeasurable)
  filter_upwards with z
  have hd (i : D) := (diagonal_quadratic (sampleMatrix (d := d) A z) i).trans (sampleMatrix_quadratic A z (Pi.single i 1))
  have hl := norm_entry_le_diags (sampleMatrix_pd (d := d) A ha z).posSemidef a b
  rw [hd,hd] at hl
  change ‖(logWeight u z : ℂ) * sampleMatrix (d := d) A z a b‖ ≤ logWeight u z * testKernel (d := d) A z (Pi.single a 1) + logWeight u z * testKernel (d := d) A z (Pi.single b 1)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤logWeight u z from Real.exp_nonneg _)]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hl (show 0≤logWeight u z from Real.exp_nonneg _)

section MatrixIntegral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [DecidableEq D] in
theorem quadratic_matrix_integral (M : X → Operator D) (hm : ∀ a b,Integrable (fun x => M x a b) μ)
    (v : D → ℂ) :
    quadratic (fun a b => ∫ x,M x a b ∂μ) v = ∫ x,quadratic (M x) v ∂μ := by
  let f := fun x a b => star (v a) * (M x a b * v b)
  have hF (a b : D) : Integrable (fun x => f x a b) μ := ((hm a b).mul_const (v b)).const_mul _
  have point (x) : star v ⬝ᵥ (M x *ᵥ v) = ∑ a,∑ b, f x a b := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply, Finset.mul_sum,f]
  have hi : Integrable (fun x => star v ⬝ᵥ (M x *ᵥ v)) μ := by
    simp_rw [point]
    exact integrable_finset_sum _ (fun a _ => integrable_finset_sum _ fun b _ => hF a b)
  have hcomplex : (∫ x, star v ⬝ᵥ (M x *ᵥ v) ∂μ) =
      star v ⬝ᵥ ((fun a b => ∫ x,M x a b ∂μ) *ᵥ v) := by
    simp_rw [point]
    rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ fun b _ => hF a b)]
    simp_rw [integral_finset_sum _ (fun b _ => hF _ b)]
    simp only [f,integral_const_mul, integral_mul_const,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
  unfold quadratic
  rw [← hcomplex]
  exact (integral_re hi).symm

end MatrixIntegral

theorem integratedMatrix_quadratic [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ k,(A k).PosDef) (v : D → ℂ) :
    quadratic (integratedMatrix d u A) v = harmonicForm d u A v := by
  let M := fun z : J → ℝ => (logWeight u z : ℂ) • sampleMatrix (d := d) A z
  change quadratic (fun a b => ∫ z, M z a b) v = _
  rw [quadratic_matrix_integral M (matrixEntry_integrable u hu hs A ha)]
  simp only [M,quadratic_real_smul,sampleMatrix_quadratic,harmonicForm]

theorem integratedMatrix_hermitian (u : J → ℝ) (A : Option J → Operator D) (ha : ∀ k,(A k).PosDef) :
    (integratedMatrix d u A).IsHermitian := by
  apply Matrix.ext
  intro a b
  change (starRingEnd ℂ) (∫ z, (logWeight u z : ℂ) * sampleMatrix (d := d) A z b a) =
    ∫ z,(logWeight u z : ℂ) * sampleMatrix (d := d) A z a b
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,Complex.conj_ofReal]
  exact congrArg (fun x => (logWeight u z : ℂ) * x) ((sampleMatrix_pd (d := d) A ha z).isHermitian.apply a b)

theorem integratedMatrix_pd [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ k,(A k).PosDef) : (integratedMatrix d u A).PosDef := by
  have hh := integratedMatrix_hermitian (d := d) u A ha
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hh
  intro x hx
  apply Complex.pos_iff.mpr
  refine ⟨?_,(hh.im_star_dotProduct_mulVec_self _).symm⟩
  change 0 < quadratic (integratedMatrix d u A) x
  rw [integratedMatrix_quadratic u hu hs A ha]
  exact harmonic_pos u hu hs A ha x hx

theorem integratedMatrix_transformer [Nonempty J] {I : Type*} [Fintype I] {F : I → Type*}
    [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]
    (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hB : ∀ j, ∑ i,K i*A i j*(K i)ᴴ = B j) (hb : ∀ j,(B j).PosDef) :
    ((integratedMatrix d u B) - ∑ i,K i * integratedMatrix d u (A i) * (K i)ᴴ).PosSemidef := by
  have hT := (integratedMatrix_pd (d := d) u hu hs B hb).isHermitian
  have hsrc := Matrix.posSemidef_sum Finset.univ (fun i _ =>
    (integratedMatrix_pd (d := d) u hu hs (A i) (ha i)).posSemidef.mul_mul_conjTranspose_same (K i))
  have hh := hT.sub hsrc.isHermitian
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro x
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,(hh.im_star_dotProduct_mulVec_self _).symm⟩
  change 0 ≤ quadratic _ x
  rw [quadratic_sub,quadratic_sum,integratedMatrix_quadratic u hu hs B hb]
  simp_rw [quadratic_mul_push,integratedMatrix_quadratic u hu hs _ (ha _)]
  exact sub_nonneg.mpr (harmonic_transformer u hu hs A K B ha hB hb x)

theorem integratedMatrix_equality_words [Nonempty J] {I : Type*} [Fintype I] {F : I → Type*}
    [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]
    (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hB : ∀ j, ∑ i,K i*A i j*(K i)ᴴ = B j) (hb : ∀ j,(B j).PosDef) (v : E → ℂ)
    (he : quadratic ((integratedMatrix d u B) - ∑ i,K i * integratedMatrix d u (A i) * (K i)ᴴ) v = 0)
    (i : I) (s : List J) (hword : s.length ≤ d) :
    (K i)ᴴ *ᵥ (wordsMul (relative B) s *ᵥ v) = wordsMul (relative (A i)) s *ᵥ ((K i)ᴴ *ᵥ v) := by
  apply harmonic_equality_ordered_words u hu hs A K B ha hB hb v _ i s hword
  rw [quadratic_sub,quadratic_sum,integratedMatrix_quadratic u hu hs B hb] at he
  simp_rw [quadratic_mul_push,integratedMatrix_quadratic u hu hs _ (ha _)] at he
  exact sub_eq_zero.mp he

end Release007.Harmonic

