import CatalystSize.PR3CubeRoot.Cubic

/-! # The cubic comparison piece (AG1–AG2, first choice) -/

open scoped Matrix
open Real

noncomputable section
namespace Release010.Approximate.PR3H

/-- The normalized state `X(z) = (1, u, v)`. -/
def Xv (z : ℝ) : Fin 3 → ℝ := (1 / D z) • Yv z

theorem Xv_zero (z : ℝ) : Xv z 0 = 1 := by
  have := D_pos z
  simp [Xv, Yv]; field_simp

theorem Xv_disk {z : ℝ} (h0 : 0 ≤ z) : Xv z 1 ^ 2 + Xv z 2 ^ 2 ≤ 1 / 4 := by
  have hD := D_pos z
  have e : Xv z 1 ^ 2 + Xv z 2 ^ 2 = 5 * (1 - z) ^ 2 / (4 * D z) := by
    simp [Xv, Yv]; field_simp; unfold D; ring
  rw [e, div_le_iff₀ (by positivity)]
  unfold D; nlinarith

theorem enc_state_nonneg {N : ℕ} (hN : 0 < N) (v : Fin 3 → ℝ) (h0 : v 0 = 1)
    (h : v 1 ^ 2 + v 2 ^ 2 ≤ 1 / 4) (j : Fin N) : 0 ≤ enc N v j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcs := cs_sq_add j
  have hcs2 : (cs j * v 1 + sn j * v 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (cs j * v 2 - sn j * v 1)]
  have : -(1 / 2) ≤ cs j * v 1 + sn j * v 2 := by nlinarith [sq_nonneg (cs j * v 1 + sn j * v 2 + 1/2)]
  unfold enc gain
  rw [h0]
  apply div_nonneg _ hNpos.le
  linarith

theorem polygon_ok {N : ℕ} (hN : 3 ≤ N) {c lr li : ℝ}
    (h : c ^ 2 * (16 / (N : ℝ) ^ 2) ≤ c ^ 2 - lr ^ 2 - li ^ 2) :
    lr ^ 2 + li ^ 2 ≤ c ^ 2 * Real.cos (π / N) ^ 2 := by
  have := cos_sq_ge hN
  have := mul_le_mul_of_nonneg_left this (sq_nonneg c)
  nlinarith

theorem normalized_identity (q t : ℝ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (y : Fin 2) :
    ∑ x, row z x • (Aop q t y x *ᵥ Xv z) = (Qy q t z y / Sh z) • Xv z := by
  have hD := D_pos z
  have hS := Sh_pos h0 h1
  have key := key_identity q t z y
  have : ∀ x, row z x • (Aop q t y x *ᵥ Xv z) =
      (1 / (Sh z * D z)) • (Ph z x • (Aop q t y x *ᵥ Yv z)) := by
    intro x
    rw [row_eq h0 h1, Xv, Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1; field_simp
  rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.smul_sum, key, Xv, smul_smul,
    smul_smul]
  congr 1; field_simp

theorem enc_zero {N : ℕ} : enc N (0 : Fin 3 → ℝ) = 0 := by ext j; simp [enc]

theorem polygon_00 {N : ℕ} (hN3 : 3 ≤ N) {q t b Λ : ℝ} (hbΛ : 20 * b ≤ Λ) (hb0 : 0 < b)
    (hb1 : b ≤ 1)
    (hqL : b * Λ ≤ q * L0 t) (he1 : |e1 q t| ≤ b / 16) (he2r : |e2r q t| ≤ b)
    (he2i : |e2i q t| ≤ b) (hNb : 10 ≤ (N : ℝ) ^ 2 * b * Λ) :
    (3 / 20 + e2r q t) ^ 2 + (1 / 5 + e2i q t) ^ 2 ≤
      (1 / 4 + e1 q t) ^ 2 * Real.cos (π / N) ^ 2 := by
  apply polygon_ok hN3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hid : (1 / 4 + e1 q t) ^ 2 - (3 / 20 + e2r q t) ^ 2 - (1 / 5 + e2i q t) ^ 2 =
      1 / 2 * (e1 q t - (3 / 5 * e2r q t + 4 / 5 * e2i q t)) + e1 q t ^ 2 - e2r q t ^ 2
        - e2i q t ^ 2 := by ring
  rw [hid, L0_identity]
  have a1 := abs_le.mp he1; have a2 := abs_le.mp he2r; have a3 := abs_le.mp he2i
  have hΛ0 : 0 < Λ := by linarith
  have hc2 : (1 / 4 + e1 q t) ^ 2 ≤ 1 / 9 := by nlinarith
  have hsq : e2r q t ^ 2 + e2i q t ^ 2 ≤ 2 * b ^ 2 := by nlinarith
  have hbb : 2 * b ^ 2 ≤ 1 / 10 * (b * Λ) := by nlinarith
  have h16 : 16 / (N : ℝ) ^ 2 ≤ 16 / 10 * (b * Λ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have := mul_le_mul hc2 h16 (by positivity) (by norm_num)
  nlinarith [sq_nonneg (e1 q t)]

theorem polygon_10 {N : ℕ} (hN : 2 ^ 23 ≤ N) {q t b : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 2 ^ 60)
    (he1 : |e1 q t| ≤ b / 16) (he2r : |e2r q t| ≤ b) (he2i : |e2i q t| ≤ b) :
    (3 / 4 - sS - e2r q t) ^ 2 + (-e2i q t) ^ 2 ≤
      (3 / 4 - e1 q t) ^ 2 * Real.cos (π / N) ^ 2 := by
  apply polygon_ok (le_trans (by norm_num) hN)
  have hNr : (2 : ℝ) ^ 23 ≤ N := by exact_mod_cast hN
  have hK : (2 : ℝ) ^ 46 ≤ (N : ℝ) ^ 2 := by nlinarith
  have h16 : 16 / (N : ℝ) ^ 2 ≤ sS / 4 := by
    rw [div_le_iff₀ (by positivity)]; unfold sS; nlinarith
  have a1 := abs_le.mp he1; have a2 := abs_le.mp he2r; have a3 := abs_le.mp he2i
  have hs : sS = 1 / 2 ^ 40 := rfl
  have hbs : b ≤ sS / 1024 := by rw [hs]; linarith
  have hsS : 0 < sS := by rw [hs]; norm_num
  have hs1 : sS ≤ 1 / 100 := by rw [hs]; norm_num
  have d1 : sS / 2 ≤ sS + e2r q t - e1 q t := by linarith
  have d2 : 1 ≤ 3 / 2 - sS - e1 q t - e2r q t := by linarith
  have d3 : e2i q t ^ 2 ≤ sS / 8 := by nlinarith
  have hc2 : (3 / 4 - e1 q t) ^ 2 ≤ 1 := by nlinarith
  have hid : (3 / 4 - e1 q t) ^ 2 - (3 / 4 - sS - e2r q t) ^ 2 - (-e2i q t) ^ 2 =
      (sS + e2r q t - e1 q t) * (3 / 2 - sS - e1 q t - e2r q t) - e2i q t ^ 2 := by ring
  rw [hid]
  have := mul_le_mul d1 d2 (by norm_num) (by linarith)
  have := mul_le_mul hc2 h16 (by positivity) (by norm_num)
  nlinarith

theorem polygon_12 {N : ℕ} (hN : 2 ^ 23 ≤ N) :
    (3 / 5 - 4 * sS) ^ 2 + (4 / 5 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 * Real.cos (π / N) ^ 2 := by
  apply polygon_ok (le_trans (by norm_num) hN)
  have hNr : (2 : ℝ) ^ 23 ≤ N := by exact_mod_cast hN
  have hK : (2 : ℝ) ^ 46 ≤ (N : ℝ) ^ 2 := by nlinarith
  have h16 : 16 / (N : ℝ) ^ 2 ≤ sS / 4 := by
    rw [div_le_iff₀ (by positivity)]; unfold sS; nlinarith
  have hs : sS = 1 / 2 ^ 40 := rfl
  have hsS : 0 < sS := by rw [hs]; norm_num
  have hs1 : sS ≤ 1 / 100 := by rw [hs]; norm_num
  nlinarith

end Release010.Approximate.PR3H
