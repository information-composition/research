import Release007.AnalyticSchur
import Release007.HarmonicNormalize
/-! # Relative scale classes: rectangular irreducible branch classification (§5.4) -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
open Release007.Analytic.Schur (intertwiner_unitary)
variable {I O J : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

omit [DecidableEq I] in
lemma irreducible_scaled (P : J → Operator I) (hp : Analytic.Schur.Irreducible P)
    (s : J → ℂ) (hs : ∀ j,s j≠0) : Analytic.Schur.Irreducible (fun j => s j • P j) := by
  intro W hw
  apply hp W
  intro j x hx
  have h := hw j x hx
  rw [Matrix.smul_mulVec] at h
  have hh := W.smul_mem (s j)⁻¹ h
  simpa only [smul_smul,inv_mul_cancel₀ (hs j),one_smul] using hh

/-- Scalar scale of a faithful raw irreducible denominator. -/
def meanTrace (A : Operator I) : ℝ := A.trace.re / Fintype.card I

omit [DecidableEq I] in
lemma meanTrace_pos [Nonempty I] {A : Operator I} (ha : A.PosDef) : 0 < meanTrace A :=
  div_pos (Complex.pos_iff.mp ha.trace_pos).1 (by exact_mod_cast Fintype.card_pos)

def traceNormalized (A : Operator I) : Operator I := ((meanTrace A)⁻¹ : ℂ) • A

/-- A nonzero branch between irreducible faithful tuples enforces all scale
ratios and unitary equivalence of the WHOLE normalized tuple by the same
unitary, not one independent diagonalization per generator. -/
theorem scaled_irreducible_intertwiner [Nonempty I] [Nonempty O]
    (P : J → Operator I) (Q : J → Operator O) (hp : ∀ j,(P j).PosDef) (hq : ∀ j,(Q j).PosDef)
    (hirrP : Analytic.Schur.Irreducible P) (hirrQ : Analytic.Schur.Irreducible Q) (s : J → ℝ) (hs : ∀ j,0<s j)
    (L : Matrix O I ℂ) (hL : L≠0) (hlink : ∀ j,L*P j = (s j : ℂ) • (Q j*L)) :
    Fintype.card I = Fintype.card O ∧ ∃ (c : ℝ) (U : Matrix O I ℂ), 0<c ∧ L=(c:ℂ) • U ∧
      Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      (∀ j,meanTrace (P j) = s j * meanTrace (Q j)) ∧
      (∀ j,traceNormalized (Q j) = U * traceNormalized (P j) * Uᴴ) := by
  let B := fun j => (s j : ℂ) • Q j
  have hB (j) : (B j).PosDef := (hq j).smul (Complex.zero_lt_real.mpr (hs j))
  have hirr := irreducible_scaled Q hirrQ (fun j => (s j:ℂ))
    (fun j => Complex.ofReal_ne_zero.mpr (hs j).ne')
  have hk (j) : B j*L=L*P j := by simp only [B, Matrix.smul_mul, hlink]
  obtain ⟨c,U,hc,he,h₁,h₂,hcon⟩ := intertwiner_unitary P B hirrP hirr
    (fun j => (hp j).isHermitian) (fun j => (hB j).isHermitian) L hL hk
  have hcard : Fintype.card I = Fintype.card O := by
    have h := Matrix.trace_mul_comm Uᴴ U
    rw [h₁,h₂,Matrix.trace_one,Matrix.trace_one] at h
    exact_mod_cast h
  have htr (j) : meanTrace (P j) = s j * meanTrace (Q j) := by
    have h := congrArg Matrix.trace (hcon j)
    change ((s j:ℂ) • Q j).trace = (U*P j*Uᴴ).trace at h
    rw [Matrix.trace_smul,Matrix.trace_mul_cycle,h₁,Matrix.one_mul] at h
    have h' := congrArg Complex.re h
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h'
    rw [meanTrace,meanTrace,hcard,←h']
    ring
  refine ⟨hcard,c,U,hc,he,h₁,h₂,htr,?_⟩
  intro j
  unfold traceNormalized
  rw [Matrix.mul_smul,Matrix.smul_mul,← hcon j]
  dsimp only [B]
  rw [smul_smul,htr j]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (hs j).ne',
    Complex.ofReal_ne_zero.mpr (meanTrace_pos (hq j)).ne']

end Release007.Harmonic
