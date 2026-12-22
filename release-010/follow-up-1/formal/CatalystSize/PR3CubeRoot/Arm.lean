import CatalystSize.PR3CubeRoot.CubicGood
import CatalystSize.PR3CubeRoot.Subdiv
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semifield

/-! # AG3: covering one arm `x ↦ c + σ x`, `x ∈ [0, Xm]`, by octave shells -/

noncomputable section
namespace Release010.Approximate.PR3H

def nShell (M j : ℕ) : ℕ := M / (2 ^ 28 * 16 ^ j) + 1
def NShell (j : ℕ) : ℕ := 2 ^ 45 * 8 ^ j

/-- Hypotheses on one arm. -/
structure ArmHyp (c σ Xm : ℝ) : Prop where
  hσ : |σ| = 1
  h18 : 1 / 8 ≤ Xm
  hX1 : Xm ≤ 1
  hin : ∀ x, 0 ≤ x → x ≤ Xm → 0 ≤ c + σ * x ∧ c + σ * x ≤ 1
  hL : ∀ x, 0 ≤ x → x ≤ Xm → x / 5 ≤ |L0 (c + σ * x)|

theorem good_shell {c σ Xm : ℝ} (A : ArmHyp c σ Xm) {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    Good (1 / (M : ℝ) ^ 3) ((fun x => c + σ * x) ''
      Set.Icc ((1 / 8 : ℝ) ^ (j + 1)) (min ((1 / 8 : ℝ) ^ j) Xm) ∩ Set.Icc 0 1)
      (1 + nShell M j * NShell j) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set a : ℝ := (1 / 8) ^ (j + 1) with ha
  set bb : ℝ := min ((1 / 8 : ℝ) ^ j) Xm with hbb
  have hv : 0 < (1 / 8 : ℝ) ^ j := by positivity
  have hv1 : (1 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha' : a = (1 / 8) ^ j * (1 / 8) := pow_succ _ _
  have hab : a ≤ bb := by
    rw [hbb, le_min_iff]; constructor
    · rw [ha']; nlinarith
    · rw [ha']; nlinarith [A.h18]
  have hn : 0 < nShell M j := by unfold nShell; exact Nat.succ_pos _
  apply good_subdiv A.hσ hn hab
  intro k hk
  obtain ⟨hk1, hk2⟩ := cellMid_mem hab hk
  have hx0 : 0 ≤ cellMid a bb (nShell M j) k := le_trans (by positivity) hk1
  have hxX : cellMid a bb (nShell M j) k ≤ Xm := hk2.trans (min_le_right _ _)
  obtain ⟨ht0, ht1⟩ := A.hin _ hx0 hxX
  have hL := A.hL _ hx0 hxX
  have hu : (8 : ℝ) ^ j * (1 / 8) ^ j = 1 := by rw [← mul_pow]; norm_num
  apply good_cubic (Λ := a / 5) (b := 1 / 2 ^ 81 * (1 / 8) ^ j) ht0 ht1
  · linarith
  · positivity
  · rw [ha']; nlinarith
  · have : (1 : ℝ) / 2 ^ 81 * (1 / 8) ^ j ≤ 1 / 2 ^ 81 := by nlinarith
    exact this.trans (by norm_num)
  · unfold NShell
    have : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
    calc 2 ^ 23 ≤ 2 ^ 45 * 1 := by norm_num
      _ ≤ 2 ^ 45 * 8 ^ j := Nat.mul_le_mul_left _ this
  · simp only [NShell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ha']
    have : ((2:ℝ) ^ 45 * 8 ^ j) ^ 2 * (1 / 2 ^ 81 * (1 / 8) ^ j) * ((1 / 8) ^ j * (1 / 8) / 5)
        = 2 ^ 9 / 40 * ((8:ℝ) ^ j * (1 / 8) ^ j) ^ 2 := by ring
    rw [this, hu]; norm_num
  · -- the half length is at most `2^27 2^j / M`
    set n := nShell M j
    set d : ℕ := 2 ^ 28 * 16 ^ j
    have hd : (0 : ℝ) < d := by positivity
    have hnr : (M : ℝ) / d < n := by
      have := Nat.lt_floor_add_one ((M : ℝ) / d)
      rw [Nat.floor_div_eq_div] at this
      simp only [n, nShell, Nat.cast_add, Nat.cast_one]; exact this
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlen : bb - a ≤ (1 / 8) ^ j := by
      have := min_le_left ((1 / 8 : ℝ) ^ j) Xm
      have : 0 ≤ a := by positivity
      linarith
    set H : ℝ := 2 ^ 27 * 2 ^ j / M
    have hh0 : 0 ≤ (bb - a) / (2 * n) := div_nonneg (by linarith) (by positivity)
    have hhH : (bb - a) / (2 * n) ≤ H := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (M : ℝ) < n * d := by rwa [div_lt_iff₀ hd] at hnr
      have h2 : H * (2 * n) * M = 2 ^ 28 * 2 ^ j * n := by
        simp only [H]; field_simp
      have h3 : (d : ℝ) = 2 ^ 28 * 16 ^ j := by simp only [d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h4 : (2 : ℝ) ^ j * (1 / 8) ^ j * 8 ^ j = 2 ^ j := by rw [mul_assoc, mul_comm ((1/8:ℝ)^j), hu, mul_one]
      have h5 : (16 : ℝ) ^ j = 2 ^ j * 8 ^ j := by rw [← mul_pow]; norm_num
      -- (bb - a) * M ≤ (1/8)^j * M < (1/8)^j * n * d = 2^28 2^j n
      have h6 : (bb - a) * M ≤ (1 / 8) ^ j * M := by nlinarith
      have h7 : (1 / 8 : ℝ) ^ j * M ≤ (1 / 8) ^ j * (n * d) := by nlinarith
      have h8 : (1 / 8 : ℝ) ^ j * (n * d) = 2 ^ 28 * 2 ^ j * n := by
        rw [h3, h5]
        have : (1 / 8 : ℝ) ^ j * (n * (2 ^ 28 * (2 ^ j * 8 ^ j))) = 2 ^ 28 * n * (2 ^ j * ((1/8)^j * 8 ^ j)) := by ring
        rw [this, mul_comm ((1/8:ℝ)^j), hu]; ring
      have hMpos : (0:ℝ) < M := by linarith
      rw [← mul_le_mul_iff_of_pos_right hMpos]
      nlinarith
    have hcube : ((bb - a) / (2 * n)) ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ hh0 hhH 3
    have hH3 : 1 / 2 ^ 81 * (1 / 8 : ℝ) ^ j * H ^ 3 = 1 / (M : ℝ) ^ 3 := by
      have h8 : ((2:ℝ) ^ j) ^ 3 = 8 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have e : H ^ 3 = 2 ^ 81 * 8 ^ j / (M : ℝ) ^ 3 := by
        simp only [H]; rw [div_pow, mul_pow, h8]; norm_num
      rw [e]
      have hMpos : (0:ℝ) < M := by linarith
      field_simp
      linear_combination hu
    calc 1 / 2 ^ 81 * (1 / 8 : ℝ) ^ j * ((bb - a) / (2 * n)) ^ 3
        ≤ 1 / 2 ^ 81 * (1 / 8 : ℝ) ^ j * H ^ 3 := by gcongr
      _ = 1 / (M : ℝ) ^ 3 := hH3

end Release010.Approximate.PR3H
