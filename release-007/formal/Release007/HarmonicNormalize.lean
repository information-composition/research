import Release007.HarmonicOperator

/-! # §5.1: normalized operator-valued mean, exactly fixing equal tuples -/
open MeasureTheory
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {d : ℕ}

def nilWord (J : Type*) (d : ℕ) : Word J d := ⟨[],Nat.zero_le d⟩

omit [DecidableEq J] [Fintype E] [DecidableEq E] in
lemma mul_vacuumFrame (M : Matrix E (Word J d × D) ℂ) (a : E) (b : D) :
    (M * vacuumFrame (J := J) (D := D) d) a b = M a (nilWord J d,b) := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single (nilWord J d)]
  · simp [nilWord,vacuumFrame,Matrix.one_apply]
  · intro w _ hw
    have e : w.val ≠ [] := fun h => hw (Subtype.ext h)
    simp [vacuumFrame,e]
  · simp

omit [DecidableEq J] [Fintype E] [DecidableEq E] in
lemma adjointFrame_mul (M : Matrix (Word J d × D) E ℂ) (a : D) (b : E) :
    ((vacuumFrame (J := J) (D := D) d)ᴴ * M) a b = M (nilWord J d,a) b := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single (nilWord J d)]
  · simp [nilWord,vacuumFrame,Matrix.one_apply, Matrix.conjTranspose_apply]
  · intro w _ hw
    have e : w.val ≠ [] := fun h => hw (Subtype.ext h)
    simp [vacuumFrame,Matrix.conjTranspose_apply,e]
  · simp

lemma common_kronecker_parallel {I : Type*} [Fintype I] (F : I → Operator E) (A : Operator D)
    (ha : A.PosDef) : parallelSum (fun j => F j ⊗ₖ A) = parallelSum F ⊗ₖ A := by
  haveI : Invertible A := ha.isUnit.invertible
  unfold parallelSum
  simp_rw [Matrix.inv_kronecker]
  have eq : (∑ j, (F j)⁻¹ ⊗ₖ A⁻¹) = (∑ j,(F j)⁻¹) ⊗ₖ A⁻¹ := by
    ext ⟨w,a⟩ ⟨v,b⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  rw [eq,Matrix.inv_kronecker,Matrix.inv_inv_of_invertible]

def auxiliaryScalar (d : ℕ) (z : J → ℝ) : ℂ :=
  parallelSum (wordFactor d (expParam z)) (nilWord J d) (nilWord J d)

lemma sampleMatrix_constant (A : Operator D) (ha : A.PosDef) (z : J → ℝ) :
    sampleMatrix (d := d) (fun _ : Option J => A) z = auxiliaryScalar d z • A := by
  ext a b
  unfold sampleMatrix
  rw [mul_vacuumFrame,adjointFrame_mul]
  change parallelSum (fun j => wordFactor d (expParam z) j ⊗ₖ A) _ _ = _
  rw [common_kronecker_parallel _ A ha]
  rfl

/-- Common scalar, independent of original physical Hilbert dimension and tuple. -/
def normalizer (d : ℕ) (u : J → ℝ) : ℂ :=
  ∫ z, (logWeight u z : ℂ) * auxiliaryScalar d z

theorem integrated_constant (d : ℕ) (u : J → ℝ) (A : Operator D) (ha : A.PosDef) :
    integratedMatrix d u (fun _ : Option J => A) = normalizer d u • A := by
  ext a b
  simp only [integratedMatrix,sampleMatrix_constant A ha,Matrix.smul_apply,smul_eq_mul,
    ← mul_assoc,integral_mul_const,normalizer]

theorem normalizer_pos [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1) :
    0 < normalizer d u := by
  let M := (1 : Operator Unit)
  have hh := (integratedMatrix_pd (d := d) u hu hs (fun _ : Option J => M)
    (fun _ => Matrix.PosDef.one)).diag_pos (i := ())
  rw [integrated_constant d u M Matrix.PosDef.one] at hh
  simpa [M,Matrix.smul_apply,smul_eq_mul] using hh

/-- The actual finite matrix representing the normalized means in (15). -/
def normalizedMean (d : ℕ) (u : J → ℝ) (A : Option J → Operator D) : Operator D :=
  (normalizer d u)⁻¹ • integratedMatrix d u A

theorem mean_equal_tuple [Nonempty J] (d : ℕ) (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Operator D) (ha : A.PosDef) : normalizedMean d u (fun _ => A) = A := by
  rw [normalizedMean,integrated_constant d u A ha,smul_smul,inv_mul_cancel₀ (normalizer_pos u hu hs).ne',one_smul]

theorem normalizedMean_pd [Nonempty J] (d : ℕ) (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) : (normalizedMean d u A).PosDef :=
  (integratedMatrix_pd u hu hs A ha).smul (inv_pos.mpr (normalizer_pos u hu hs))

open scoped MatrixOrder in
omit [DecidableEq D] in
/-- A complex Hermitian matrix is determined by the real parts of all its
quadratic forms, using the Loewner order in *both* directions. -/
lemma hermitian_ext_quadratic {A B : Operator D} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : ∀ v,quadratic A v = quadratic B v) : A = B := by
  apply le_antisymm
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hb.sub ha)
    intro v
    apply Complex.nonneg_iff.mpr
    exact ⟨by change 0≤quadratic (B-A) v; rw [quadratic_sub,he v,sub_self],
      ((hb.sub ha).im_star_dotProduct_mulVec_self v).symm⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ha.sub hb)
    intro v
    apply Complex.nonneg_iff.mpr
    exact ⟨by change 0≤quadratic (A-B) v; rw [quadratic_sub,he v,sub_self],
      ((ha.sub hb).im_star_dotProduct_mulVec_self v).symm⟩

theorem normalized_homogeneous [Nonempty J] (d : ℕ) (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (p : Option J → ℝ) (hp : ∀ j,0<p j) (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) :
    normalizedMean d u (scaleFamily p A) = ((scaleWeight u p : ℝ) : ℂ) • normalizedMean d u A := by
  have ha' (k) : (scaleFamily p A k).PosDef := (ha k).smul (Complex.zero_lt_real.mpr (hp k))
  have hw : 0<scaleWeight u p := by rw [scaleWeight_eq u p hp]; exact div_pos (hp none) (Real.exp_pos _)
  have eq : integratedMatrix d u (scaleFamily p A) = (scaleWeight u p : ℂ) • integratedMatrix d u A := by
    apply hermitian_ext_quadratic (integratedMatrix_hermitian u _ ha')
      ((integratedMatrix_pd u hu hs A ha).smul (Complex.zero_lt_real.mpr hw)).isHermitian
    intro v
    rw [integratedMatrix_quadratic u hu hs _ ha',quadratic_real_smul,integratedMatrix_quadratic u hu hs A ha]
    exact harmonic_homogeneous u p hp A ha v
  rw [normalizedMean,eq,normalizedMean,smul_comm]

section CP
variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]

lemma normalize_gap (u : J → ℝ) (A : (i : I) → Option J → Operator (F i))
    (K : (i : I) → Matrix E (F i) ℂ) (B : Option J → Operator E) :
    normalizedMean d u B - ∑ i,K i * normalizedMean d u (A i) * (K i)ᴴ =
      (normalizer d u)⁻¹ • (integratedMatrix d u B - ∑ i,K i * integratedMatrix d u (A i) * (K i)ᴴ) := by
  simp only [normalizedMean, Matrix.mul_smul,Matrix.smul_mul,smul_sub,Finset.smul_sum]

/-- Operator Loewner form of (17) for the properly scalar-normalized mean. -/
theorem normalized_transformer [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hB : ∀ j, ∑ i,K i*A i j*(K i)ᴴ = B j) (hb : ∀ j,(B j).PosDef) :
    (normalizedMean d u B - ∑ i,K i * normalizedMean d u (A i) * (K i)ᴴ).PosSemidef := by
  rw [normalize_gap]
  exact (integratedMatrix_transformer u hu hs A K B ha hB hb).smul (inv_pos.mpr (normalizer_pos u hu hs)).le

/-- Single-vector equality in the *normalized matrix* comparison implies
all words on each original branch. -/
theorem normalized_equality_words [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hB : ∀ j, ∑ i,K i*A i j*(K i)ᴴ = B j) (hb : ∀ j,(B j).PosDef) (v : E → ℂ)
    (he : quadratic (normalizedMean d u B - ∑ i,K i * normalizedMean d u (A i) * (K i)ᴴ) v = 0)
    (i : I) (s : List J) (hword : s.length ≤ d) :
    (K i)ᴴ *ᵥ (wordsMul (relative B) s *ᵥ v) = wordsMul (relative (A i)) s *ᵥ ((K i)ᴴ *ᵥ v) := by
  let c := (normalizer d u)⁻¹
  have hc : 0 < c := inv_pos.mpr (normalizer_pos u hu hs)
  have hcR : (c.re : ℂ) = c := Complex.ext rfl (Complex.pos_iff.mp hc).2
  rw [normalize_gap] at he
  change quadratic (c • _) v = 0 at he
  rw [← hcR,quadratic_real_smul] at he
  exact integratedMatrix_equality_words u hu hs A K B ha hB hb v
    ((mul_eq_zero.mp he).resolve_left (Complex.pos_iff.mp hc).1.ne') i s hword
end CP
end Release007.Harmonic

