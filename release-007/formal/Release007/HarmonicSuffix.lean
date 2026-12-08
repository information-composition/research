import Release007.HarmonicApex
import Release007.GeneralizedApex
import Release007.InductionFrames
/-! # Strict descent and construction of the next orthogonal suffix in §5.3 -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Harmonic
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ}

/-- Compression of the mean is dominated by the new mean of the compressed
tuple. This is not in general an equality. -/
theorem mean_compression (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef)
    (C : Matrix D E ℂ) (hc : Function.Injective C.mulVec) :
    (normalizedMean d u (fun j => Cᴴ * A j * C) - Cᴴ * normalizedMean d u A * C).PosSemidef := by
  let K := fun _ : Unit => Cᴴ
  have hB (j) : ∑ i : Unit,K i * A j * (K i)ᴴ = Cᴴ * A j * C := by simp [K]
  have h := transformer_all (d:=d) u hu hs (F := fun _ : Unit => D) (fun _ => A) K
    _ (fun _ => ha) hB (fun j => (ha j).conjTranspose_mul_mul_same hc)
  simpa [K] using h

omit [DecidableEq D] [DecidableEq E] in
/-- Restriction of a positive semidefinite form to a frame disjoint from
its entire nullspace is genuinely strictly positive. -/
lemma compression_pos_def {S : Operator D} (hs : S.PosSemidef) (C : Matrix D E ℂ)
    (hdis : ∀ x, S *ᵥ (C *ᵥ x) = 0 → x=0) : (Cᴴ*S*C).PosDef := by
  have hn := hs.conjTranspose_mul_mul_same C
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hn.isHermitian
  intro x hx
  apply lt_of_le_of_ne (hn.dotProduct_mulVec_nonneg x)
  intro hz
  have hq : quadratic (Cᴴ*S*C) x = 0 := congrArg Complex.re hz.symm
  have q : quadratic S (C *ᵥ x) = 0 := by
    have hh := quadratic_mul_push Cᴴ S x
    simp only [Matrix.conjTranspose_conjTranspose] at hh
    exact hh.symm.trans hq
  exact hx (hdis x ((quadratic_zero_iff hs _).mp q))

/-- Once the old top contact space has been removed, its old height is a
strict positive-definite bound for the new compressed tuple. -/
theorem strict_suffix_gap (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (H : Operator D)
    (M : ℝ) (hM : 0<M) (hgap : ((M:ℂ) • normalizedMean d u A-H).PosSemidef)
    (C : Matrix D E ℂ) (hinj : Function.Injective C.mulVec)
    (hdis : ∀ x, ((M:ℂ) • normalizedMean d u A-H) *ᵥ (C*ᵥx)=0 → x=0) :
    ((M:ℂ) • normalizedMean d u (fun j => Cᴴ*A j*C) - Cᴴ*H*C).PosDef := by
  have h1 := (mean_compression (d:=d) u hu hs A ha C hinj).smul (Complex.zero_le_real.mpr hM.le)
  have h2 := compression_pos_def hgap C hdis
  have heq : (M:ℂ) • normalizedMean d u (fun j => Cᴴ*A j*C) - Cᴴ*H*C =
      ((M:ℂ) • (normalizedMean d u (fun j => Cᴴ*A j*C) - Cᴴ*normalizedMean d u A*C)) +
      Cᴴ * ((M:ℂ) • normalizedMean d u A-H) * C := by
    rw [smul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    abel
  rw [heq]
  exact Matrix.PosDef.posSemidef_add h1 h2

omit [DecidableEq E] in
/-- Any certified contact height for a faithful pair is strictly below any
positive-definite upper bound for that same pair. -/
theorem contact_lt_strict_bound {M N : ℝ} {G H : Operator E} (hg : G.PosDef)
    (hstrict : ((M:ℂ) • G - H).PosDef) {v : E → ℂ} (hv : v≠0)
    (hcontact : ((N:ℂ) • G-H) *ᵥ v=0) : N < M := by
  have h1 := quadratic_pos hstrict hv
  have h2 := quadratic_pos hg hv
  have h0 : quadratic ((N:ℂ) • G-H) v = 0 := by simp only [quadratic,hcontact,dotProduct_zero,Complex.zero_re]
  rw [quadratic_sub,quadratic_real_smul] at h1 h0
  exact (mul_lt_mul_iff_left₀ h2).mp (by linarith)

/-- An explicit nonzero next suffix has *some attained* top height strictly
less than M, not merely each of a list of test heights. -/
theorem suffix_attained_descent [Nonempty E] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (H : Operator D) (hH : H.PosDef)
    (M : ℝ) (hM : 0<M) (hgap : ((M:ℂ) • normalizedMean d u A-H).PosSemidef)
    (C : Matrix D E ℂ) (hinj : Function.Injective C.mulVec)
    (hdis : ∀ x, ((M:ℂ) • normalizedMean d u A-H) *ᵥ (C*ᵥx)=0 → x=0) :
    ∃ N : ℝ, 0 < N ∧ N < M ∧
      ((N:ℂ) • normalizedMean d u (fun j => Cᴴ*A j*C) - Cᴴ*H*C).PosSemidef ∧
      ∃ v : E → ℂ, v≠0 ∧ ((N:ℂ) • normalizedMean d u (fun j => Cᴴ*A j*C) - Cᴴ*H*C) *ᵥ v=0 := by
  have hg := mean_pd_all d u hu hs _ (fun j => (ha j).conjTranspose_mul_mul_same hinj)
  obtain ⟨N,hN,hsd,v,hv,he⟩ := generalized_apex hg (hH.conjTranspose_mul_mul_same hinj)
  exact ⟨N,hN,contact_lt_strict_bound hg (strict_suffix_gap u hu hs A ha H M hM hgap C hinj hdis) hv he,hsd,v,hv,he⟩

end Release007.Harmonic
