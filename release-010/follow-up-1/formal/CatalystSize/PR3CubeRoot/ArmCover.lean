import CatalystSize.PR3CubeRoot.Arm

/-! # AG3: one arm, inner tangent pieces plus octave shells, and the label count -/

noncomputable section
namespace Release010.Approximate.PR3H

theorem good_inner {c σ Xm : ℝ} (A : ArmHyp c σ Xm) {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρX : ρ ≤ Xm) (hρM : ρ * M ≤ 1) :
    Good (1 / (M : ℝ) ^ 3) ((fun x => c + σ * x) '' Set.Icc 0 ρ ∩ Set.Icc 0 1) (1 + M * 1) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  apply good_subdiv A.hσ (by omega : 0 < M) hρ0
  intro k hk
  obtain ⟨hk1, hk2⟩ := cellMid_mem hρ0 hk
  obtain ⟨ht0, ht1⟩ := A.hin _ hk1 (hk2.trans hρX)
  apply good_tangent ht0 ht1
  have hMpos : (0 : ℝ) < M := by linarith
  have hρ : ρ ≤ 1 / M := by rw [le_div_iff₀ hMpos]; linarith
  have : (ρ - 0) / (2 * M) ≤ 1 / (2 * (M : ℝ) ^ 2) := by
    rw [sub_zero, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ hMpos] at hρ
    nlinarith
  have h0 : 0 ≤ (ρ - 0) / (2 * M) := div_nonneg (by linarith) (by positivity)
  have h2 := pow_le_pow_left₀ h0 this 2
  calc 2 * ((ρ - 0) / (2 * M)) ^ 2 ≤ 2 * (1 / (2 * (M : ℝ) ^ 2)) ^ 2 := by linarith
    _ = 1 / (2 * (M : ℝ) ^ 4) := by field_simp
    _ ≤ 1 / (M : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := pow_le_pow_right₀ hMr (by norm_num)
      nlinarith

theorem geom_half (K : ℕ) : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2) ^ K := by
      clear ih
      induction K with
      | zero => simp
      | succ K ih2 => rw [Finset.sum_range_succ, ih2, pow_succ]; ring
    rw [Finset.sum_range_succ, this]
    have : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith

theorem geom_eight (K : ℕ) : ∑ j ∈ Finset.range K, (8 : ℝ) ^ j ≤ 8 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ (8 : ℝ) ^ K := by positivity
    linarith

theorem count_bound {M : ℕ} (hM : 1 ≤ M) :
    1 + M * 1 + (1 + ∑ j ∈ Finset.range (Nat.log 8 M + 1), (1 + nShell M j * NShell j))
      ≤ 2 ^ 49 * M := by
  set J := Nat.log 8 M
  have hJ1 : 8 ^ J ≤ M := Nat.pow_log_le_self 8 (by omega)
  have hJ2 : J < 8 ^ J := Nat.lt_pow_self (by norm_num)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hJ1r : (8 : ℝ) ^ J ≤ M := by exact_mod_cast hJ1
  have hJr : (J : ℝ) + 1 ≤ M := by
    have : J + 1 ≤ M := by omega
    exact_mod_cast this
  have hterm : ∀ j, ((1 + nShell M j * NShell j : ℕ) : ℝ) ≤
      1 + 2 ^ 17 * M * (1 / 2) ^ j + 2 ^ 45 * 8 ^ j := by
    intro j
    have h1 : ((M / (2 ^ 28 * 16 ^ j) : ℕ) : ℝ) ≤ (M : ℝ) / (2 ^ 28 * 16 ^ j) := by
      have := Nat.cast_div_le (α := ℝ) (m := M) (n := 2 ^ 28 * 16 ^ j)
      have e : ((2 ^ 28 * 16 ^ j : ℕ) : ℝ) = 2 ^ 28 * 16 ^ j := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [e] at this; exact this
    simp only [nShell, NShell, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat]
    have h16 : (16 : ℝ) ^ j = 2 ^ j * 8 ^ j := by rw [← mul_pow]; norm_num
    have hh : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    have h8 : (0 : ℝ) < 8 ^ j := by positivity
    have e : (M : ℝ) / (2 ^ 28 * 16 ^ j) * (2 ^ 45 * 8 ^ j) = 2 ^ 17 * M * (1 / 2) ^ j := by
      rw [h16, one_div_pow]; field_simp
    have : ((M / (2 ^ 28 * 16 ^ j) : ℕ) + 1 : ℝ) * (2 ^ 45 * 8 ^ j)
        ≤ ((M : ℝ) / (2 ^ 28 * 16 ^ j) + 1) * (2 ^ 45 * 8 ^ j) := by gcongr
    nlinarith
  have hsum : ((∑ j ∈ Finset.range (J + 1), (1 + nShell M j * NShell j) : ℕ) : ℝ) ≤
      (J + 1) + 2 ^ 18 * M + 2 ^ 48 * M := by
    push_cast
    calc ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) + (nShell M j : ℝ) * (NShell j : ℝ))
        ≤ ∑ j ∈ Finset.range (J + 1), (1 + 2 ^ 17 * M * (1 / 2 : ℝ) ^ j + 2 ^ 45 * 8 ^ j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hterm j; push_cast at this; exact this
      _ = (J + 1) + 2 ^ 17 * M * ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j
            + 2 ^ 45 * ∑ j ∈ Finset.range (J + 1), (8 : ℝ) ^ j := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp
      _ ≤ (J + 1) + 2 ^ 17 * M * 2 + 2 ^ 45 * 8 ^ (J + 1) := by
          have := geom_half (J + 1); have := geom_eight (J + 1)
          have : (0 : ℝ) ≤ M := by linarith
          gcongr
      _ ≤ (J + 1) + 2 ^ 18 * M + 2 ^ 48 * M := by
          have : (8:ℝ) ^ (J + 1) = 8 * 8 ^ J := by rw [pow_succ, mul_comm]
          rw [this]; linarith
  have : ((1 + M * 1 + (1 + ∑ j ∈ Finset.range (J + 1), (1 + nShell M j * NShell j)) : ℕ) : ℝ)
      ≤ ((2 ^ 49 * M : ℕ) : ℝ) := by
    push_cast at hsum ⊢
    nlinarith
  exact_mod_cast this

theorem good_arm {c σ Xm : ℝ} (A : ArmHyp c σ Xm) {M : ℕ} (hM : 1 ≤ M) :
    Good (1 / (M : ℝ) ^ 3) ((fun x => c + σ * x) '' Set.Icc 0 Xm ∩ Set.Icc 0 1) (2 ^ 49 * M) := by
  set J := Nat.log 8 M
  set ρ : ℝ := (1 / 8) ^ (J + 1)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ8 : ρ ≤ 1 / 8 := by
    simp only [ρ]; rw [pow_succ]
    have : (1 / 8 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) J]
  have hρM : ρ * M ≤ 1 := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 8) M
    have hr : (M : ℝ) < 8 ^ (J + 1) := by exact_mod_cast h
    have hu : (1 / 8 : ℝ) ^ (J + 1) * 8 ^ (J + 1) = 1 := by rw [← mul_pow]; norm_num
    simp only [ρ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (J + 1)]
  have hin := good_inner A hM hρ0 (hρ8.trans A.h18) hρM
  have hsh := good_iUnion (1 / (M : ℝ) ^ 3) (fun j => (fun x => c + σ * x) ''
      Set.Icc ((1 / 8 : ℝ) ^ (j + 1)) (min ((1 / 8 : ℝ) ^ j) Xm) ∩ Set.Icc 0 1)
    (fun j => 1 + nShell M j * NShell j) (J + 1) (fun j _ => good_shell A hM j)
  refine ((hin.union hsh).mono_set ?_).mono_n (count_bound hM)
  rintro z ⟨⟨x, ⟨hx0, hxX⟩, rfl⟩, hz⟩
  by_cases hxρ : x ≤ ρ
  · exact Or.inl ⟨⟨x, ⟨hx0, hxρ⟩, rfl⟩, hz⟩
  · right
    push_neg at hxρ
    have hex : ∃ j, (1 / 8 : ℝ) ^ (j + 1) ≤ x := ⟨J, hxρ.le⟩
    classical
    set j0 := Nat.find hex
    have hj0 : (1 / 8 : ℝ) ^ (j0 + 1) ≤ x := Nat.find_spec hex
    have hj0J : j0 ≤ J := Nat.find_min' hex hxρ.le
    have hup : x ≤ (1 / 8 : ℝ) ^ j0 := by
      rcases Nat.eq_zero_or_pos j0 with h | h
      · rw [h, pow_zero]; linarith [A.hX1]
      · have := Nat.find_min hex (show j0 - 1 < j0 by omega)
        push_neg at this
        rw [show j0 - 1 + 1 = j0 by omega] at this
        exact this.le
    simp only [Finset.mem_range, Set.mem_iUnion]
    exact ⟨j0, by omega, ⟨x, ⟨hj0, le_min hup hxX⟩, rfl⟩, hz⟩

end Release010.Approximate.PR3H
