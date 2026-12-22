import CatalystSize.PR3CubeRoot.CubicPiece

/-! # One cubic piece: `N` labels on the interval `[t-h, t+h]` with error `b h³` -/

open scoped Matrix
open Real

noncomputable section
namespace Release010.Approximate.PR3H

theorem cubic_g_props {q b t h z : ℝ} (hqa : |q| = b) (hb1 : b ≤ 1 / 4)
    (hz : z ∈ Set.Icc (t - h) (t + h) ∩ Set.Icc 0 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Qy q t z 0 / Sh z ∧ Qy q t z 0 / Sh z ≤ 1 ∧
      |Qy q t z 0 / Sh z - out z 0| ≤ b * h ^ 3 := by
  obtain ⟨⟨h1, h2⟩, h0, h3⟩ := hz
  have hS := Sh_ge h0 h3
  have hSp : (0:ℝ) < Sh z := by linarith
  have e : Qy q t z 0 / Sh z = out z 0 + q * (z - t) ^ 3 / Sh z := by
    rw [out_eq h0 h3]; simp only [Qy, Matrix.cons_val_zero]; ring
  have hp : |q * (z - t) ^ 3 / Sh z| ≤ b * |z - t| ^ 3 / 2 := by
    rw [abs_div, abs_mul, abs_pow, hqa, abs_of_pos hSp]
    exact div_le_div_of_nonneg_left (by rw [← hqa]; positivity) (by norm_num) hS
  have hz1 : |z - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hzh : |z - t| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb0 : 0 ≤ b := by rw [← hqa]; exact abs_nonneg _
  have hb3 : b * |z - t| ^ 3 ≤ b := by
    have : |z - t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz1
    nlinarith
  obtain ⟨ho1, ho2⟩ := out_bounds h0 h3
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith
  · rw [e, add_sub_cancel_left]
    have : |z - t| ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzh 3
    have : 0 ≤ |z - t| ^ 3 := by positivity
    nlinarith

theorem good_cubic {ε t h b Λ : ℝ} {N : ℕ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hΛ : Λ ≤ |L0 t|)
    (hb0 : 0 < b) (hbΛ : 20 * b ≤ Λ) (hb : b ≤ 1 / 2 ^ 60) (hN : 2 ^ 23 ≤ N)
    (hNb : 10 ≤ (N : ℝ) ^ 2 * b * Λ) (hh : b * h ^ 3 ≤ ε) :
    Good ε (Set.Icc (t - h) (t + h) ∩ Set.Icc 0 1) N := by
  have hN3 : 3 ≤ N := le_trans (by norm_num) hN
  have hN0 : 0 < N := by omega
  haveI : NeZero N := ⟨by omega⟩
  set q : ℝ := if 0 ≤ L0 t then b else -b with hq
  have hqa : |q| = b := by rw [hq]; split_ifs <;> simp [abs_of_pos hb0]
  have hqL : b * Λ ≤ q * L0 t := by
    rw [hq]; split_ifs with hs
    · rw [abs_of_nonneg hs] at hΛ; nlinarith
    · push_neg at hs; rw [abs_of_neg hs] at hΛ; nlinarith
  have he1 := e1_abs ht0 ht1 q
  have he2r := e2r_abs ht0 ht1 q
  have he2i := e2i_abs ht0 ht1 q
  rw [hqa] at he1 he2r he2i
  have hb1 : b ≤ 1 := hb.trans (by norm_num)
  obtain ⟨μ0, hμ0, hμ0s, hμ0c, hμ0n⟩ := exists_mixture hN3
    (by have := abs_le.mp he1; linarith : (0:ℝ) ≤ 1 / 4 + e1 q t)
    (polygon_00 hN3 hbΛ hb0 hb1 hqL he1 he2r he2i hNb)
  obtain ⟨μ1, hμ1, hμ1s, hμ1c, hμ1n⟩ := exists_mixture hN3
    (by have := abs_le.mp he1; linarith : (0:ℝ) ≤ 3 / 4 - e1 q t)
    (polygon_10 hN hb0 hb he1 he2r he2i)
  obtain ⟨μ2, hμ2, hμ2s, hμ2c, hμ2n⟩ := exists_mixture hN3 (by norm_num : (0:ℝ) ≤ 1)
    (polygon_12 hN)
  let B : Fin 2 → Fin 3 → Matrix (Fin N) (Fin N) ℝ :=
    ![![circ μ0, rankOp N (Aop q t 0 1), 0], ![circ μ1, rankOp N (Aop q t 1 1), circ μ2]]
  have hB : ∀ y x v, B y x *ᵥ enc N v = enc N (Aop q t y x *ᵥ v) := by
    intro y x v
    fin_cases y <;> fin_cases x
    · change circ μ0 *ᵥ enc N v = enc N (mulOp (1 / 4 + e1 q t) (3 / 20 + e2r q t)
        (1 / 5 + e2i q t) *ᵥ v)
      rw [circ_enc, hμ0s, hμ0c, hμ0n]
    · exact rankOp_enc hN3 _ v
    · change (0 : Matrix (Fin N) (Fin N) ℝ) *ᵥ enc N v = enc N ((0 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)
      simp [enc_zero]
    · change circ μ1 *ᵥ enc N v = enc N (mulOp (3 / 4 - e1 q t) (3 / 4 - sS - e2r q t)
        (-e2i q t) *ᵥ v)
      rw [circ_enc, hμ1s, hμ1c, hμ1n]
    · exact rankOp_enc hN3 _ v
    · change circ μ2 *ᵥ enc N v = enc N (mulOp 1 (3 / 5 - 4 * sS) (4 / 5) *ᵥ v)
      rw [circ_enc, hμ2s, hμ2c, hμ2n]
  have hsS : sS = 1 / 2 ^ 40 := rfl
  have hδ : 384 * (5 * b + 4 * sS) ≤ 1 := by rw [hsS]; nlinarith
  have hM1 := M1_abs ht0 ht1
  have hBn : ∀ y x j k, 0 ≤ B y x j k := by
    intro y x j k
    fin_cases y <;> fin_cases x
    · exact hμ0 _
    · change 0 ≤ rankOp N (Aop q t 0 1) j k
      refine rankOp_nonneg hN0 _ RE hδ ?_ (RE_enc hN0) j k
      intro i l
      simp only [Aop, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul, hqa]
      have := hM1 i l; have : 0 ≤ sS := by rw [hsS]; norm_num
      nlinarith
    · change 0 ≤ (0 : Matrix (Fin N) (Fin N) ℝ) j k
      simp
    · exact hμ1 _
    · change 0 ≤ rankOp N (Aop q t 1 1) j k
      refine rankOp_nonneg hN0 _ RIE hδ ?_ (RIE_enc hN0) j k
      intro i l
      have e : Aop q t 1 1 i l - RIE i l = -(q * M1 t i l) + sS * M2 i l := by
        simp only [Aop, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [e]
      have hM2 : |M2 i l| ≤ 4 := by fin_cases i <;> fin_cases l <;> simp [M2] <;> norm_num
      have := hM1 i l
      have h1 : |q * M1 t i l| ≤ 5 * b := by rw [abs_mul, hqa]; nlinarith [abs_nonneg (M1 t i l)]
      have h2 : |sS * M2 i l| ≤ 4 * sS := by
        rw [abs_mul, abs_of_pos (by rw [hsS]; norm_num : (0:ℝ) < sS)]
        nlinarith [(by rw [hsS]; norm_num : (0:ℝ) < sS)]
      calc |-(q * M1 t i l) + sS * M2 i l| ≤ |-(q * M1 t i l)| + |sS * M2 i l| := abs_add_le _ _
        _ ≤ 5 * b + 4 * sS := by rw [abs_neg]; linarith
    · exact hμ2 _
  have hcol : ∀ x k, ∑ y, ∑ j, B y x j k = 1 := by
    intro x k
    rw [Fin.sum_univ_two]
    fin_cases x
    · change ∑ j, circ μ0 j k + ∑ j, circ μ1 j k = 1
      rw [circ_col, circ_col, hμ0s, hμ1s]; ring
    · change ∑ j, rankOp N (Aop q t 0 1) j k + ∑ j, rankOp N (Aop q t 1 1) j k = 1
      rw [rankOp_col hN3, rankOp_col hN3]
      simp [Aop, Matrix.mulVec, dotProduct, Fin.sum_univ_three, RE, RIE, M2, dec,
        Matrix.add_apply, Matrix.sub_apply]
      ring
    · change ∑ j, (0 : Matrix (Fin N) (Fin N) ℝ) j k + ∑ j, circ μ2 j k = 1
      rw [circ_col, hμ2s]; simp
  refine ⟨Fin N, inferInstance, by simp; omega, by simp, ⟨?_⟩⟩
  refine ⟨B, fun z => enc N (Xv z), fun z => Qy q t z 0 / Sh z, hBn, hcol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz j
    exact enc_state_nonneg hN0 _ (Xv_zero z) (Xv_disk hz.2.1) j
  · intro z hz
    rw [enc_sum hN3, Xv_zero]
  · intro z hz; exact (cubic_g_props hqa (hb.trans (by norm_num)) hz ht0 ht1).1
  · intro z hz; exact (cubic_g_props hqa (hb.trans (by norm_num)) hz ht0 ht1).2.1
  · intro z hz; exact ((cubic_g_props hqa (hb.trans (by norm_num)) hz ht0 ht1).2.2).trans hh
  · intro z hz y
    have h0 := hz.2.1
    have h1 := hz.2.2
    calc ∑ x, row z x • (B y x *ᵥ enc N (Xv z))
        = ∑ x, row z x • enc N (Aop q t y x *ᵥ Xv z) := by simp only [hB]
      _ = enc N (∑ x, row z x • (Aop q t y x *ᵥ Xv z)) := enc_sum_fin3 _ _
      _ = enc N ((Qy q t z y / Sh z) • Xv z) := by rw [normalized_identity q t h0 h1]
      _ = (Qy q t z y / Sh z) • enc N (Xv z) := enc_smul _ _
      _ = _ := by
        have hS := Sh_pos h0 h1
        fin_cases y
        · rfl
        · congr 1
          simp only [Qy, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
            Fin.mk_one, Fin.isValue]
          field_simp; ring

end Release010.Approximate.PR3H
