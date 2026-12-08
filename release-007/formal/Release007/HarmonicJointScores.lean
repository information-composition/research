import Release007.HarmonicPropagation
/-! # Joint physical height equals the scalar score times the intrinsic flag height -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] {d : ℕ}

def physicalHeight (u : J → ℝ) (p : Option J → ℝ) (a M : ℝ) : ℝ := (a/scaleWeight u p)*M

omit [DecidableEq J] in
lemma scaleWeight_pos (u : J → ℝ) (p : Option J → ℝ) (hp : ∀ k,0<p k) : 0 < scaleWeight u p :=
  (scaleWeight_eq u p hp) ▸ div_pos (hp none) (Real.exp_pos _)

theorem raw_physical_gap (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (H : Operator D) (ha : ∀j,(A j).PosDef)
    (p : Option J → ℝ) (hp : ∀k,0<p k) (a M : ℝ) :
    (physicalHeight u p a M:ℂ) • normalizedMean d u (scaleFamily p A) - (a:ℂ) • H =
    (a:ℂ) • ((M:ℂ) • normalizedMean d u A-H) := by
  rw [mean_homogeneous_all d u hu hs p hp A ha,physicalHeight,smul_sub,smul_smul,smul_smul]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (scaleWeight_pos u p hp).ne']

theorem physical_contact_eq (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (H : Operator D) (ha : ∀j,(A j).PosDef)
    (p : Option J → ℝ) (hp : ∀k,0<p k) (a M : ℝ) (hap : 0<a) :
    contact (physicalHeight u p a M) (normalizedMean d u (scaleFamily p A)) ((a:ℂ) • H) =
    contact M (normalizedMean d u A) H := by
  ext v
  change ((_ • _ - _) *ᵥ v=0) ↔ (_ • _ - _) *ᵥ v=0
  rw [raw_physical_gap u hu hs A H ha p hp,Matrix.smul_mulVec,smul_eq_zero]
  simp only [Complex.ofReal_ne_zero.mpr hap.ne',false_or]

theorem physical_attained_height (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : Option J → Operator D) (H : Operator D) (ha : ∀j,(A j).PosDef)
    (p : Option J → ℝ) (hp : ∀k,0<p k) (a M : ℝ) (hap : 0<a)
    (hM : TopHeight (normalizedMean d u A) H M) :
    TopHeight (normalizedMean d u (scaleFamily p A)) ((a:ℂ) • H) (physicalHeight u p a M) := by
  refine ⟨mul_pos (div_pos hap (scaleWeight_pos u p hp)) hM.positive,?_,?_⟩
  · rw [raw_physical_gap u hu hs A H ha p hp]
    exact hM.upper.smul (Complex.zero_le_real.mpr hap.le)
  · obtain ⟨v,hv,he⟩ := hM.attained
    exact ⟨v,hv,by rw [raw_physical_gap u hu hs A H ha p hp,Matrix.smul_mulVec,he,smul_zero]⟩

end Release007.Harmonic
