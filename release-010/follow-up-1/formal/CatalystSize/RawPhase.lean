import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.NormNum

/-! # The forbidden phase of the raw qubit pencil

The phase `(3 + 4i)/5` of Release 010 and its conjugate are not roots of unity.
The proof uses its rational nonintegral sum with its conjugate, as in the paper.
-/

noncomputable section
namespace Release010

/-- The paper's phase `(3 + 4i)/5`, in real and imaginary coordinates. -/
def rawPhase : ℂ := ⟨3 / 5, 4 / 5⟩

theorem rawPhase_eq : rawPhase = (3 + 4 * Complex.I) / 5 := by
  apply Complex.ext <;>
    norm_num [rawPhase, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

/-- The squared modulus of the endpoint phase is one. -/
theorem rawPhase_normSq : Complex.normSq rawPhase = 1 := by
  norm_num [rawPhase, Complex.normSq_apply]

theorem rawPhase_conj_normSq : Complex.normSq (star rawPhase) = 1 :=
  (Complex.normSq_conj rawPhase).trans rawPhase_normSq

/-- The unscaled endpoint phase is not a root of unity. -/
theorem rawPhase_pow_ne_one {n : ℕ} (hn : 0 < n) : rawPhase ^ n ≠ 1 := by
  intro h
  have hstar : (star rawPhase) ^ n = 1 := by
    simpa only [star_pow, star_one] using congrArg star h
  have hz : IsIntegral ℤ rawPhase := .of_pow hn (by rw [h]; exact isIntegral_one)
  have hc : IsIntegral ℤ (star rawPhase) := .of_pow hn (by rw [hstar]; exact isIntegral_one)
  have hsum : rawPhase + star rawPhase = ((6 / 5 : ℚ) : ℂ) := by
    apply Complex.ext <;> norm_num [rawPhase, Complex.add_re, Complex.add_im]
  obtain ⟨k, hk⟩ := (hz.add hc).exists_int_iff_exists_rat.mp ⟨6 / 5, hsum⟩
  have hreal : (k : ℝ) = 6 / 5 := by
    rw [hsum] at hk
    have he := (congrArg Complex.re hk).symm
    norm_num [Complex.div_re] at he ⊢
    linarith
  have hk₁ : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by rw [hreal]; norm_num)
  have hk₂ : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by rw [hreal]; norm_num)
  omega

/-- The conjugate endpoint phase also has no positive power equal to one. -/
theorem rawPhase_conj_pow_ne_one {n : ℕ} (hn : 0 < n) : (star rawPhase) ^ n ≠ 1 := by
  intro h
  apply rawPhase_pow_ne_one hn
  simpa only [star_pow, star_star, star_one] using congrArg star h

#print axioms rawPhase_eq
#print axioms rawPhase_normSq
#print axioms rawPhase_conj_normSq
#print axioms rawPhase_pow_ne_one
#print axioms rawPhase_conj_pow_ne_one

end Release010
