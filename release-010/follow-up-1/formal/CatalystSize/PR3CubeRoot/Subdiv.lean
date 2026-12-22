import CatalystSize.PR3CubeRoot.Piece

/-! # Equal subdivisions of an interval of the arm parameter -/

noncomputable section
namespace Release010.Approximate.PR3H

theorem Good.mono_eps {ε ε' : ℝ} {J : Set ℝ} {n : ℕ} (h : Good ε J n) (hε : ε ≤ ε') :
    Good ε' J n := by
  obtain ⟨Z, _, h0, h1, ⟨W⟩⟩ := h
  exact ⟨Z, _, h0, h1, ⟨⟨W.B, W.st, W.g, W.B_nonneg, W.col, W.st_nonneg, W.st_sum,
    W.g_nonneg, W.g_le, fun z hz => (W.err z hz).trans hε, W.ret⟩⟩⟩

/-- Midpoint of the `k`-th of `n` equal cells of `[a,b]`. -/
def cellMid (a b : ℝ) (n k : ℕ) : ℝ := a + (2 * k + 1) * ((b - a) / (2 * n))

theorem cellMid_mem {a b : ℝ} {n k : ℕ} (hab : a ≤ b) (hk : k < n) :
    a ≤ cellMid a b n k ∧ cellMid a b n k ≤ b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hh : 0 ≤ (b - a) / (2 * n) := div_nonneg (by linarith) (by positivity)
  unfold cellMid
  constructor
  · have : 0 ≤ (2 * (k : ℝ) + 1) * ((b - a) / (2 * n)) := mul_nonneg (by positivity) hh
    linarith
  · have : (2 * (k : ℝ) + 1) * ((b - a) / (2 * n)) ≤ b - a := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem exists_cell {a b x : ℝ} {n : ℕ} (hn : 0 < n) (hx : a ≤ x) (hxb : x ≤ b) :
    ∃ k < n, |x - cellMid a b n k| ≤ (b - a) / (2 * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (show a ≤ b by linarith).eq_or_lt with hab | hab
  · subst hab
    refine ⟨0, hn, ?_⟩
    have : x = a := le_antisymm hxb hx
    simp [cellMid, this]
  · set h := (b - a) / (2 * n) with hh
    have hpos : 0 < h := div_pos (by linarith) (by positivity)
    set k := min ⌊(x - a) / (2 * h)⌋₊ (n - 1) with hk
    refine ⟨k, by omega, ?_⟩
    have hfl := Nat.floor_le (div_nonneg (by linarith : 0 ≤ x - a) (by positivity : 0 ≤ 2 * h))
    have hfl2 := Nat.lt_floor_add_one ((x - a) / (2 * h))
    have h2n : 2 * h * n = b - a := by rw [hh]; field_simp
    unfold cellMid
    rw [← hh, abs_le]
    by_cases hc : ⌊(x - a) / (2 * h)⌋₊ ≤ n - 1
    · have : k = ⌊(x - a) / (2 * h)⌋₊ := by rw [hk]; exact min_eq_left hc
      rw [this]
      have e1 : (⌊(x - a) / (2 * h)⌋₊ : ℝ) * (2 * h) ≤ x - a := by
        rw [← le_div_iff₀ (by positivity)]; exact hfl
      have e2 : x - a < ((⌊(x - a) / (2 * h)⌋₊ : ℝ) + 1) * (2 * h) := by
        rw [← div_lt_iff₀ (by positivity)]; exact hfl2
      constructor <;> nlinarith
    · push_neg at hc
      have : k = n - 1 := by rw [hk]; exact min_eq_right hc.le
      rw [this]
      have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn1]
      have e1 : (n : ℝ) ≤ (x - a) / (2 * h) := by
        have hc' : n ≤ ⌊(x - a) / (2 * h)⌋₊ := by omega
        have : (n : ℝ) ≤ ⌊(x - a) / (2 * h)⌋₊ := by exact_mod_cast hc'
        linarith
      rw [le_div_iff₀ (by positivity)] at e1
      constructor <;> nlinarith

/-- Pieces at the cell midpoints of `[a,b]`, mapped by `x ↦ c + σ x` with `|σ| = 1`. -/
theorem good_subdiv {ε a b c σ : ℝ} {n m : ℕ} (hσ : |σ| = 1) (hn : 0 < n) (hab : a ≤ b)
    (hp : ∀ k < n, Good ε (Set.Icc (c + σ * cellMid a b n k - (b - a) / (2 * n))
      (c + σ * cellMid a b n k + (b - a) / (2 * n)) ∩ Set.Icc 0 1) m) :
    Good ε ((fun x => c + σ * x) '' Set.Icc a b ∩ Set.Icc 0 1) (1 + n * m) := by
  have hU := good_iUnion ε (fun k => Set.Icc (c + σ * cellMid a b n k - (b - a) / (2 * n))
      (c + σ * cellMid a b n k + (b - a) / (2 * n)) ∩ Set.Icc 0 1) (fun _ => m) n hp
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hU
  refine hU.mono_set ?_
  rintro z ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, hz⟩
  obtain ⟨k, hk, hxk⟩ := exists_cell hn hx1 hx2
  simp only [Finset.mem_range, Set.mem_iUnion]
  refine ⟨k, hk, ⟨?_, ?_⟩, hz⟩
  · have : |σ * x - σ * cellMid a b n k| ≤ (b - a) / (2 * n) := by
      rw [← mul_sub, abs_mul, hσ, one_mul]; exact hxk
    linarith [(abs_le.mp this).1]
  · have : |σ * x - σ * cellMid a b n k| ≤ (b - a) / (2 * n) := by
      rw [← mul_sub, abs_mul, hσ, one_mul]; exact hxk
    linarith [(abs_le.mp this).2]

end Release010.Approximate.PR3H
