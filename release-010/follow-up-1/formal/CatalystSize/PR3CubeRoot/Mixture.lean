import CatalystSize.PR3CubeRoot.Polygon

/-! # Every multiplier in the inscribed disk of the `N`-gon is a mixture of vertices -/

open Real

noncomputable section
namespace Release010.Approximate.PR3H

variable {N : ℕ}

theorem ang_add (a b : Fin N) : ∃ k : ℤ, ang N (a + b) = ang N a + ang N b + k * (2 * π) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.pos; omega)
  set q : ℕ := ((a : ℕ) + b) / N with hq
  refine ⟨-q, ?_⟩
  have key := Nat.mod_add_div ((a : ℕ) + b) N
  rw [← hq] at key
  have hreal : (((a + b : Fin N) : ℕ) : ℝ) = (a : ℕ) + (b : ℕ) - N * (q : ℝ) := by
    rw [Fin.val_add]
    have := congrArg (fun n : ℕ => (n : ℝ)) key
    simp only [Nat.cast_add, Nat.cast_mul] at this
    linarith
  unfold ang
  rw [hreal]
  push_cast
  field_simp
  ring

theorem cs_add (a b : Fin N) : cs (a + b) = cs a * cs b - sn a * sn b := by
  obtain ⟨k, hk⟩ := ang_add a b
  unfold cs sn; rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_add]

theorem sn_add (a b : Fin N) : sn (a + b) = sn a * cs b + cs a * sn b := by
  obtain ⟨k, hk⟩ := ang_add a b
  unfold cs sn; rw [hk, Real.sin_add_int_mul_two_pi, Real.sin_add]

theorem ang_one [NeZero N] (hN : 2 ≤ N) : ang N 1 = 2 * π / N := by
  simp [ang, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)]

private theorem trig_ab {ω φ r : ℝ} (hω0 : 0 < ω) (hωπ : ω < π) (hφ0 : 0 ≤ φ) (hφ1 : φ < ω)
    (hr0 : 0 ≤ r) (hr : r ≤ Real.cos (ω / 2)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ α + β * Real.cos ω = r * Real.cos φ ∧
      β * Real.sin ω = r * Real.sin φ := by
  have hsω : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 hωπ
  have hcpos : 0 < Real.cos (ω / 2) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith
  have hsh : 0 < Real.sin (ω / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨r * Real.sin (ω - φ) / Real.sin ω, r * Real.sin φ / Real.sin ω, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith))) hsω.le
  · exact div_nonneg (mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi hφ0
      (by linarith))) hsω.le
  · have hsum2 : Real.sin (ω - φ) + Real.sin φ = 2 * Real.sin (ω / 2) * Real.cos (ω / 2 - φ) := by
      have e1 : Real.sin (ω - φ) = Real.sin (ω / 2 + (ω / 2 - φ)) := by congr 1; ring
      have e2 : Real.sin φ = Real.sin (ω / 2 - (ω / 2 - φ)) := by congr 1; ring
      rw [e1, e2, Real.sin_add (ω / 2) (ω / 2 - φ), Real.sin_sub (ω / 2) (ω / 2 - φ)]; ring
    have hsω2 : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    rw [← add_div, ← mul_add, hsum2, hsω2, div_le_one (by positivity)]
    have hcos : Real.cos (ω / 2 - φ) ≤ 1 := Real.cos_le_one _
    have hc0 : 0 ≤ Real.cos (ω / 2 - φ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have := mul_le_mul hr hcos hc0 hcpos.le
    nlinarith [mul_pos hsh hcpos]
  · field_simp
    rw [Real.sin_sub]; ring
  · field_simp

private theorem angle_of (x : ℂ) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ ‖x‖ * Real.cos θ = x.re ∧
    ‖x‖ * Real.sin θ = x.im := by
  by_cases h1 : 0 ≤ Complex.arg x
  · exact ⟨Complex.arg x, h1, by linarith [Complex.arg_le_pi x, Real.pi_pos],
      Complex.norm_mul_cos_arg x, Complex.norm_mul_sin_arg x⟩
  · push_neg at h1
    refine ⟨Complex.arg x + 2 * π, by linarith [Complex.neg_pi_lt_arg x], by linarith, ?_, ?_⟩
    · rw [Real.cos_add_two_pi]; exact Complex.norm_mul_cos_arg x
    · rw [Real.sin_add_two_pi]; exact Complex.norm_mul_sin_arg x

private theorem sector (hN : 3 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * π) :
    ∃ m : Fin N, ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * π / N ∧ θ = ang N m + φ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hω0 : 0 < 2 * π / N := by positivity
  set ω := 2 * π / N with hω
  have hm0le : (⌊θ / ω⌋₊ : ℝ) * ω ≤ θ := by
    have := Nat.floor_le (div_nonneg hθ0 hω0.le)
    calc (⌊θ / ω⌋₊ : ℝ) * ω ≤ θ / ω * ω := by gcongr
      _ = θ := by field_simp
  have hm0lt : θ < ((⌊θ / ω⌋₊ : ℝ) + 1) * ω := by
    have := Nat.lt_floor_add_one (θ / ω)
    calc θ = θ / ω * ω := by field_simp
      _ < ((⌊θ / ω⌋₊ : ℝ) + 1) * ω := by gcongr
  have hm0N : ⌊θ / ω⌋₊ < N := by
    have : (⌊θ / ω⌋₊ : ℝ) * ω < N * ω := by
      calc (⌊θ / ω⌋₊ : ℝ) * ω ≤ θ := hm0le
        _ < 2 * π := hθ1
        _ = N * ω := by rw [hω]; field_simp
    exact_mod_cast lt_of_mul_lt_mul_right this hω0.le
  refine ⟨⟨_, hm0N⟩, θ - ⌊θ / ω⌋₊ * ω, by linarith, by nlinarith, ?_⟩
  simp only [ang, hω]; ring

private theorem mixture_sums [NeZero N] (hN : 3 ≤ N) (m : Fin N) (α β : ℝ) :
    let μ : Fin N → ℝ := fun j => (if j = m then α else 0) + (if j = m + 1 then β else 0) +
      (1 - α - β) / N
    ∑ j, μ j = 1 ∧ ∑ j, μ j * cs j = α * cs m + β * cs (m + 1) ∧
      ∑ j, μ j * sn j = α * sn m + β * sn (m + 1) := by
  intro μ
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  · simp only [μ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.mul_sum, sum_cs hN, mul_zero, add_zero]
  · simp only [μ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.mul_sum, sum_sn hN, mul_zero, add_zero]

/-- Normalized mixture. -/
theorem exists_mixture_one [NeZero N] (hN : 3 ≤ N) {lr li : ℝ}
    (h : ‖(⟨lr, li⟩ : ℂ)‖ ≤ Real.cos (π / N)) :
    ∃ μ : Fin N → ℝ, (∀ m, 0 ≤ μ m) ∧ ∑ m, μ m = 1 ∧ ∑ m, μ m * cs m = lr ∧
      ∑ m, μ m * sn m = li := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨θ, hθ0, hθ1, hre, him⟩ := angle_of (⟨lr, li⟩ : ℂ)
  change _ = lr at hre
  change _ = li at him
  obtain ⟨m, φ, hφ0, hφ1, hθ⟩ := sector hN hθ0 hθ1
  have hω0 : 0 < 2 * π / N := by positivity
  have hωπ : 2 * π / N < π := by
    rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]
  have hr : ‖(⟨lr, li⟩ : ℂ)‖ ≤ Real.cos (2 * π / N / 2) := by
    convert h using 2; ring
  obtain ⟨α, β, hα, hβ, hαβ, hA, hB⟩ := trig_ab hω0 hωπ hφ0 hφ1 (norm_nonneg _) hr
  obtain ⟨h1, h2, h3⟩ := mixture_sums hN m α β
  refine ⟨_, ?_, h1, ?_, ?_⟩
  · intro j
    have : 0 ≤ (1 - α - β) / N := div_nonneg (by linarith) hNpos.le
    split_ifs <;> linarith
  · have hcs1 : cs (1 : Fin N) = Real.cos (2 * π / N) := by unfold cs; rw [ang_one (by omega)]
    have hsn1 : sn (1 : Fin N) = Real.sin (2 * π / N) := by unfold sn; rw [ang_one (by omega)]
    rw [h2, cs_add, hcs1, hsn1]
    have hcθ : Real.cos θ = cs m * Real.cos φ - sn m * Real.sin φ := by
      rw [hθ, Real.cos_add]; rfl
    linear_combination cs m * hA - sn m * hB + hre - ‖(⟨lr, li⟩ : ℂ)‖ * hcθ
  · have hcs1 : cs (1 : Fin N) = Real.cos (2 * π / N) := by unfold cs; rw [ang_one (by omega)]
    have hsn1 : sn (1 : Fin N) = Real.sin (2 * π / N) := by unfold sn; rw [ang_one (by omega)]
    rw [h3, sn_add, hcs1, hsn1]
    have hsθ : Real.sin θ = sn m * Real.cos φ + cs m * Real.sin φ := by
      rw [hθ, Real.sin_add]; unfold cs sn; ring
    linear_combination sn m * hA + cs m * hB + him - ‖(⟨lr, li⟩ : ℂ)‖ * hsθ

/-- Scaled mixture: `[c, λ]` with `|λ| ≤ c cos(π/N)`. -/
theorem exists_mixture [NeZero N] (hN : 3 ≤ N) {c lr li : ℝ} (hc : 0 ≤ c)
    (h : lr ^ 2 + li ^ 2 ≤ c ^ 2 * Real.cos (π / N) ^ 2) :
    ∃ μ : Fin N → ℝ, (∀ m, 0 ≤ μ m) ∧ ∑ m, μ m = c ∧ ∑ m, μ m * cs m = lr ∧
      ∑ m, μ m * sn m = li := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · subst hc0
    have h1 : lr = 0 := by nlinarith [sq_nonneg lr, sq_nonneg li]
    have h2 : li = 0 := by nlinarith [sq_nonneg lr, sq_nonneg li]
    exact ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp [h1], by simp [h2]⟩
  · have hcosN : 0 ≤ Real.cos (π / N) := by
      apply Real.cos_nonneg_of_mem_Icc
      have : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      constructor
      · have : 0 ≤ π / N := by positivity
        linarith [Real.pi_pos]
      · have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
        rw [div_le_iff₀ this]; nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hN3), Real.pi_pos]
    have hn : ‖(⟨lr / c, li / c⟩ : ℂ)‖ ≤ Real.cos (π / N) := by
      have h2 : ‖(⟨lr / c, li / c⟩ : ℂ)‖ ^ 2 = (lr ^ 2 + li ^ 2) / c ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]; field_simp
      have h3 : ‖(⟨lr / c, li / c⟩ : ℂ)‖ ^ 2 ≤ Real.cos (π / N) ^ 2 := by
        rw [h2, div_le_iff₀ (by positivity)]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hcosN (by norm_num)).mp h3
    obtain ⟨μ, h0, h1, h2, h3⟩ := exists_mixture_one hN hn
    refine ⟨fun m => c * μ m, fun m => mul_nonneg hc (h0 m), ?_, ?_, ?_⟩
    · rw [← Finset.mul_sum, h1, mul_one]
    · simp only [mul_assoc, ← Finset.mul_sum, h2]; field_simp
    · simp only [mul_assoc, ← Finset.mul_sum, h3]; field_simp

end Release010.Approximate.PR3H
