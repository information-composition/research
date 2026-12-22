import CatalystSize.PR3CubeRoot.Piece
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Classical encoding of the equal-diagonal qubit disk on a regular `N`-gon

Coordinates `(T, u, v)` of a state with `w = u + i v`. The encoding is
`enc(T,u,v)_j = (T + g (cos θ_j u + sin θ_j v)) / N` with gain `g = 3/2`; decoders are
`dec_k = (1, (2/g) cos θ_k, (2/g) sin θ_k)`. Circulant kernels implement complex
multipliers in the polygon; `rankOp A` implements any real-linear `A` on encoded vectors. -/

open scoped Matrix
open Real

noncomputable section
namespace Release010.Approximate.PR3H

variable {N : ℕ}

def ang (N : ℕ) (j : Fin N) : ℝ := 2 * π * (j : ℕ) / N
def cs (j : Fin N) : ℝ := Real.cos (ang N j)
def sn (j : Fin N) : ℝ := Real.sin (ang N j)
def gain : ℝ := 3 / 2

def enc (N : ℕ) (v : Fin 3 → ℝ) (j : Fin N) : ℝ :=
  (v 0 + gain * (cs j * v 1 + sn j * v 2)) / N
def dec (k : Fin N) : Fin 3 → ℝ := ![1, (2 / gain) * cs k, (2 / gain) * sn k]

def circ (μ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k => μ (j - k)
def mulOp (c lr li : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![c, 0, 0; 0, lr, -li; 0, li, lr]
def rankOp (N : ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k => enc N (A *ᵥ dec k) j

theorem cs_sq_add (j : Fin N) : cs j ^ 2 + sn j ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq _

theorem ang_sub (a b : Fin N) : ∃ k : ℤ, ang N (a - b) = ang N a - ang N b + k * (2 * π) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.pos; omega)
  set q : ℕ := (N - (b : ℕ) + a) / N with hq
  refine ⟨1 - q, ?_⟩
  have hb : (b : ℕ) ≤ N := b.isLt.le
  have key := Nat.mod_add_div (N - (b : ℕ) + a) N
  rw [← hq] at key
  have hval : ((a - b : Fin N) : ℕ) = (N - (b : ℕ) + a) % N := Fin.val_sub a b
  have hreal : (((a - b : Fin N) : ℕ) : ℝ) = (N : ℝ) - (b : ℕ) + (a : ℕ) - N * (q : ℝ) := by
    rw [hval]
    have := congrArg (fun n : ℕ => (n : ℝ)) key
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb] at this
    linarith
  unfold ang
  rw [hreal]
  push_cast
  field_simp
  ring

theorem cs_sub (a b : Fin N) : cs (a - b) = cs a * cs b + sn a * sn b := by
  obtain ⟨k, hk⟩ := ang_sub a b
  unfold cs sn; rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_sub]

theorem sn_sub (a b : Fin N) : sn (a - b) = sn a * cs b - cs a * sn b := by
  obtain ⟨k, hk⟩ := ang_sub a b
  unfold cs sn; rw [hk, Real.sin_add_int_mul_two_pi, Real.sin_sub]

/-! ## Moments -/

private theorem exp_ang (j : Fin N) (m : ℕ) :
    Complex.exp (((m : ℝ) * ang N j : ℝ) * Complex.I) =
      (Complex.exp (2 * π * Complex.I / N) ^ m) ^ (j : ℕ) := by
  rw [← pow_mul, ← Complex.exp_nat_mul]
  congr 1
  unfold ang; push_cast; ring

private theorem geom_zero (hN : 3 ≤ N) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    ∑ j : Fin N, (Complex.exp (2 * π * Complex.I / N) ^ m) ^ (j : ℕ) = 0 := by
  have h0 : N ≠ 0 := by omega
  have hp := Complex.isPrimitiveRoot_exp N h0
  set r := Complex.exp (2 * π * Complex.I / N)
  rw [Fin.sum_univ_eq_sum_range (fun i => (r ^ m) ^ i) N]
  have hne : r ^ m ≠ 1 := by
    intro h
    have := hp.dvd_of_pow_eq_one m h
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self, zero_div]

theorem sum_cs (hN : 3 ≤ N) : ∑ j : Fin N, cs j = 0 := by
  have h := congrArg Complex.re (geom_zero hN 1 le_rfl (by norm_num))
  simp only [← exp_ang, Complex.re_sum, Complex.zero_re] at h
  simpa [Complex.exp_ofReal_mul_I_re, cs] using h

theorem sum_sn (hN : 3 ≤ N) : ∑ j : Fin N, sn j = 0 := by
  have h := congrArg Complex.im (geom_zero hN 1 le_rfl (by norm_num))
  simp only [← exp_ang, Complex.im_sum, Complex.zero_im] at h
  simpa [Complex.exp_ofReal_mul_I_im, sn] using h

private theorem sum_cos2 (hN : 3 ≤ N) : ∑ j : Fin N, Real.cos (2 * ang N j) = 0 := by
  have h := congrArg Complex.re (geom_zero hN 2 (by norm_num) le_rfl)
  simp only [← exp_ang, Complex.re_sum, Complex.zero_re] at h
  have e : ∀ j : Fin N, (Complex.exp (2 * ↑(ang N j) * Complex.I)).re = Real.cos (2 * ang N j) := by
    intro j
    rw [show (2:ℂ) * ↑(ang N j) = ↑(2 * ang N j) by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  simpa [e] using h

private theorem sum_sin2 (hN : 3 ≤ N) : ∑ j : Fin N, Real.sin (2 * ang N j) = 0 := by
  have h := congrArg Complex.im (geom_zero hN 2 (by norm_num) le_rfl)
  simp only [← exp_ang, Complex.im_sum, Complex.zero_im] at h
  have e : ∀ j : Fin N, (Complex.exp (2 * ↑(ang N j) * Complex.I)).im = Real.sin (2 * ang N j) := by
    intro j
    rw [show (2:ℂ) * ↑(ang N j) = ↑(2 * ang N j) by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_im _
  simpa [e] using h

theorem sum_cs_sq (hN : 3 ≤ N) : ∑ j : Fin N, cs j ^ 2 = N / 2 := by
  simp only [cs, Real.cos_sq]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_cos2 hN]
  simp

theorem sum_sn_sq (hN : 3 ≤ N) : ∑ j : Fin N, sn j ^ 2 = N / 2 := by
  have h1 := sum_cs_sq hN
  have h2 : ∑ j : Fin N, (cs j ^ 2 + sn j ^ 2) = N := by simp [cs_sq_add]
  rw [Finset.sum_add_distrib] at h2
  linarith

theorem sum_cs_sn (hN : 3 ≤ N) : ∑ j : Fin N, cs j * sn j = 0 := by
  have h := sum_sin2 hN
  simp only [Real.sin_two_mul] at h
  have : ∑ j : Fin N, cs j * sn j = (∑ j : Fin N, 2 * Real.sin (ang N j) * Real.cos (ang N j)) / 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; unfold cs sn; ring
  rw [this, h]; simp

/-! ## Encoding identities -/

theorem enc_sum (hN : 3 ≤ N) (v : Fin 3 → ℝ) : ∑ j, enc N v j = v 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold enc
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_cs hN, sum_sn hN]
  simp [Finset.card_univ]; field_simp

theorem enc_lin (v : Fin 3 → ℝ) (j : Fin N) :
    enc N v j = v 0 / N + gain * cs j / N * v 1 + gain * sn j / N * v 2 := by
  unfold enc; ring

theorem enc_moment (hN : 3 ≤ N) (v : Fin 3 → ℝ) (l : Fin 3) :
    ∑ k, dec k l * enc N v k = v l := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e1 := sum_cs hN
  have e2 := sum_sn hN
  have e3 := sum_cs_sq hN
  have e4 := sum_sn_sq hN
  have e5 := sum_cs_sn hN
  fin_cases l
  · simpa [dec] using enc_sum hN v
  · have d1 : ∀ k : Fin N, dec k 1 = 2 / gain * cs k := fun k => by simp [dec]
    calc ∑ k, dec k 1 * enc N v k
        = ∑ k, (4 / 3 / N * v 0 * cs k + 2 / N * v 1 * cs k ^ 2 + 2 / N * v 2 * (cs k * sn k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [d1, enc_lin]; simp only [gain]; field_simp; ring
      _ = 4 / 3 / N * v 0 * ∑ k, cs k + 2 / N * v 1 * ∑ k, cs k ^ 2
            + 2 / N * v 2 * ∑ k, cs k * sn k := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = v 1 := by rw [e1, e3, e5]; field_simp; simp
  · have d2 : ∀ k : Fin N, dec k 2 = 2 / gain * sn k := fun k => by simp [dec]
    calc ∑ k, dec k 2 * enc N v k
        = ∑ k, (4 / 3 / N * v 0 * sn k + 2 / N * v 1 * (cs k * sn k) + 2 / N * v 2 * sn k ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [d2, enc_lin]; simp only [gain]; field_simp; ring
      _ = 4 / 3 / N * v 0 * ∑ k, sn k + 2 / N * v 1 * ∑ k, cs k * sn k
            + 2 / N * v 2 * ∑ k, sn k ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = v 2 := by rw [e2, e4, e5]; field_simp; simp

theorem enc_add (v w : Fin 3 → ℝ) : enc N (v + w) = enc N v + enc N w := by
  ext j; simp [enc]; ring

theorem enc_smul (c : ℝ) (v : Fin 3 → ℝ) : enc N (c • v) = c • enc N v := by
  ext j; simp [enc]; ring

theorem enc_sum_fin3 (c : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    ∑ x, c x • enc N (v x) = enc N (∑ x, c x • v x) := by
  simp [Fin.sum_univ_three, enc_add, enc_smul]

theorem enc_finsum (c : Fin N → ℝ) (w : Fin N → Fin 3 → ℝ) (j : Fin N) :
    enc N (∑ k, c k • w k) j = ∑ k, c k * enc N (w k) j := by
  simp only [enc_lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; ring

theorem rankOp_enc (hN : 3 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    rankOp N A *ᵥ enc N v = enc N (A *ᵥ v) := by
  ext j
  have hm : ∑ k, enc N v k • dec k = v := by
    ext l; rw [← enc_moment hN v l, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_; simp [mul_comm]
  have : A *ᵥ v = ∑ k, enc N v k • (A *ᵥ dec k) := by
    calc A *ᵥ v = A *ᵥ (∑ k, enc N v k • dec k) := by rw [hm]
      _ = ∑ k, enc N v k • (A *ᵥ dec k) := by
        rw [Matrix.mulVec_sum]; simp [Matrix.mulVec_smul]
  rw [this, enc_finsum]
  simp only [rankOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_; ring

theorem rankOp_col (hN : 3 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin N) :
    ∑ j, rankOp N A j k = (A *ᵥ dec k) 0 := by
  simp only [rankOp, Matrix.of_apply]; exact enc_sum hN _

theorem circ_col [NeZero N] (μ : Fin N → ℝ) (k : Fin N) : ∑ j, circ μ j k = ∑ m, μ m := by
  simp only [circ, Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.subRight k) _ _ (fun j => rfl)

theorem circ_enc [NeZero N] (μ : Fin N → ℝ) (v : Fin 3 → ℝ) :
    circ μ *ᵥ enc N v =
      enc N (mulOp (∑ m, μ m) (∑ m, μ m * cs m) (∑ m, μ m * sn m) *ᵥ v) := by
  ext j
  simp only [circ, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Fintype.sum_equiv (Equiv.subLeft j) (fun m => μ m * enc N v (j - m))
    (fun k => μ (j - k) * enc N v k) (fun k => by simp)]
  have : ∀ m, μ m * enc N v (j - m) = μ m * v 0 / N +
      gain * cs j / N * (μ m * cs m * v 1 - μ m * sn m * v 2) +
      gain * sn j / N * (μ m * sn m * v 1 + μ m * cs m * v 2) := by
    intro m; rw [enc_lin, cs_sub, sn_sub]; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, ← Finset.sum_mul]
  rw [enc_lin]
  simp [mulOp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, -mul_eq_mul_left_iff]
  ring

end Release010.Approximate.PR3H
