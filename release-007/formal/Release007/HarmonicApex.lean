import Release007.HarmonicUnary
import Release007.WordSpaces
/-! # Top contact and branchwise equality for the canonical harmonic boundary -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace Release007.Harmonic
variable {D E : Type*} [Fintype D] [Fintype E]

lemma quadratic_zero_iff {M : Operator D} (hm : M.PosSemidef) (v : D → ℂ) :
    quadratic M v = 0 ↔ M *ᵥ v = 0 := by
  rw [← hm.dotProduct_mulVec_zero_iff v]
  exact ⟨fun h => Complex.ext h (hm.isHermitian.im_star_dotProduct_mulVec_self v),
    fun h => congrArg Complex.re h⟩

lemma quadratic_pos {M : Operator D} (hm : M.PosDef) {v : D → ℂ} (hv : v ≠ 0) :
    0 < quadratic M v := (Complex.pos_iff.mp (hm.dotProduct_mulVec_pos hv)).1

section Saturation
variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i,Fintype (F i)]

/-- Both inequalities of (20) are individually tight on each contact vector.
The statement accepts arbitrary source Hilbert dimensions and rectangular maps. -/
theorem apex_saturation (M : ℝ) (hM : 0 < M) (G H : Operator E)
    (g h : (i : I) → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (ht : (G - ∑ i,K i*g i*(K i)ᴴ).PosSemidef)
    (hi : ∀ i,((M:ℂ) • g i - h i).PosSemidef)
    (hc : ∑ i,K i*h i*(K i)ᴴ = H) (v : E → ℂ)
    (hv : ((M:ℂ) • G-H) *ᵥ v = 0) :
    (G - ∑ i,K i*g i*(K i)ᴴ) *ᵥ v = 0 ∧
      ∀ i,((M:ℂ) • g i-h i) *ᵥ ((K i)ᴴ *ᵥ v) = 0 := by
  have h0 : quadratic ((M:ℂ) • G-H) v = 0 := by simp only [quadratic,hv,dotProduct_zero,Complex.zero_re]
  have hsplit : quadratic ((M:ℂ) • G-H) v =
      M * quadratic (G - ∑ i,K i*g i*(K i)ᴴ) v +
      ∑ i, quadratic ((M:ℂ) • g i-h i) ((K i)ᴴ *ᵥ v) := by
    rw [← hc]
    simp_rw [quadratic_sub,quadratic_real_smul,quadratic_sum,quadratic_mul_push]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [hsplit] at h0
  have ht0 := quadratic_nonneg ht v
  have hzn (i : I) := quadratic_nonneg (hi i) ((K i)ᴴ *ᵥ v)
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hzn i)
  have ht1 : quadratic (G - ∑ i,K i*g i*(K i)ᴴ) v = 0 := by nlinarith
  refine ⟨(quadratic_zero_iff ht v).mp ht1, ?_⟩
  rw [ht1,mul_zero,zero_add] at h0
  intro i
  exact (quadratic_zero_iff (hi i) _).mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hzn i)).mp h0 i (Finset.mem_univ i))

/-- A source with strictly lower height cannot contribute to a maximizing
target vector. This is zero of the actual adjoint branch, not just an averaged bound. -/
theorem strict_height_zero {m M : ℝ} (hbound : m < M) (g h : Operator D)
    (hg : g.PosDef) (hh : ((m:ℂ) • g-h).PosSemidef) {w : D → ℂ}
    (hw : ((M:ℂ) • g-h) *ᵥ w = 0) : w = 0 := by
  by_contra hn
  have hq : 0 < quadratic g w := quadratic_pos hg hn
  have h1 := quadratic_nonneg hh w
  have h2 : quadratic ((M:ℂ) • g-h) w = 0 := by simp only [quadratic,hw,dotProduct_zero,Complex.zero_re]
  rw [quadratic_sub,quadratic_real_smul] at h1 h2
  nlinarith

end Saturation
end Release007.Harmonic
