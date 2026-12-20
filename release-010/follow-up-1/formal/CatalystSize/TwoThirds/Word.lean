import CatalystSize.TwoThirds.CoreDefs
import CatalystSize.TwoThirds.Tilt

/-! # The word test (§3.5 at word length one)

Apply the tilt estimate `tilt_imag_bound` to the minus outcome alone (eigenvalue `ω₁κ₁`)
and to the word minus-then-plus (eigenvalue `ω₁ω₀κ₁κ₀`). The first gives `n ≥ 1/(2001u)`;
the second then contradicts `n ≤ m`, since `Im(ω₁ω₀) ≈ 2(v-u) = 2u²/D` while
`1 - Re(ω₁ω₀) ≈ 2u⁴/D²`. -/

open Complex

noncomputable section
namespace Release010.TwoThirds
namespace WordAux

variable {Z : Type*} [Fintype Z]
set_option linter.unusedSectionVars false

lemma sum2 {K : Type*} [CommSemiring K] (c0 c1 : K) (wt : Fin 2 → K) (h0 : wt 0 = c0)
    (h1 : wt 1 = c1) (N : Fin 2 → Z → Z → K) (z : Z → K) (j : Z) :
    ∑ i, ∑ k, wt i * N i j k * z k = ∑ k, (c0 * N 0 j k + c1 * N 1 j k) * z k := by
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib, h0, h1]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma sum2' {K : Type*} [CommSemiring K] (N : Fin 2 → Z → Z → K) (z : Z → K) (j : Z) :
    ∑ i, ∑ k, N i j k * z k = ∑ k, (1 * N 0 j k + 1 * N 1 j k) * z k := by
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma sum22 {K : Type*} [CommSemiring K] (c0 c1 d0 d1 : K) (wt : Fin 2 × Fin 2 → K)
    (h00 : wt (0, 0) = c0 * d0) (h01 : wt (0, 1) = c0 * d1) (h10 : wt (1, 0) = c1 * d0)
    (h11 : wt (1, 1) = c1 * d1) (X Y : Fin 2 → Z → Z → K) (N : Fin 2 × Fin 2 → Z → Z → K)
    (hN : ∀ i j k, N i j k = ∑ l, X i.1 j l * Y i.2 l k) (z : Z → K) (j : Z) :
    ∑ i, ∑ k, wt i * N i j k * z k =
      ∑ l, (c0 * X 0 j l + c1 * X 1 j l) * ∑ k, (d0 * Y 0 l k + d1 * Y 1 l k) * z k := by
  simp only [hN, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h01, h10, h11]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma sum22' {K : Type*} [CommSemiring K] (X Y : Fin 2 → Z → Z → K)
    (N : Fin 2 × Fin 2 → Z → Z → K)
    (hN : ∀ i j k, N i j k = ∑ l, X i.1 j l * Y i.2 l k) (z : Z → K) (j : Z) :
    ∑ i, ∑ k, N i j k * z k =
      ∑ l, (1 * X 0 j l + 1 * X 1 j l) * ∑ k, (1 * Y 0 l k + 1 * Y 1 l k) * z k := by
  rw [← sum22 1 1 1 1 (fun _ => 1) (by ring) (by ring) (by ring) (by ring) X Y N hN z j]
  simp

/-- The rescaled outcome blocks. -/
def G (R0 R1 : ℝ) (B : Fin 2 → Fin 3 → Z → Z → ℝ) (y : Fin 2) (c : ℝ) (x : Fin 2)
    (j k : Z) : ℝ :=
  if x = 0 then R0 * B y 0 j k / c else R1 * B y 1 j k / c

variable {R0 R1 : ℝ} {B : Fin 2 → Fin 3 → Z → Z → ℝ}

lemma G_nonneg (hB : ∀ y x j k, 0 ≤ B y x j k) (hR0 : 0 < R0) (hR1 : 0 < R1) (y : Fin 2)
    {c : ℝ} (hc : 0 < c) (x : Fin 2) (j k : Z) : 0 ≤ G R0 R1 B y c x j k := by
  unfold G
  split_ifs
  · exact div_nonneg (mul_nonneg hR0.le (hB _ _ _ _)) hc.le
  · exact div_nonneg (mul_nonneg hR1.le (hB _ _ _ _)) hc.le

lemma rowG (y : Fin 2) (c E : ℝ) (r : Z → ℝ) (j : Z) :
    ∑ k, (E * G R0 R1 B y c 0 j k + 1 * G R0 R1 B y c 1 j k) * r k =
      (∑ k, (R1 * B y 1 j k + E * R0 * B y 0 j k) * r k) / c := by
  simp only [G]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma rowG' (y : Fin 2) (c E Ei : ℝ) (hE : E * Ei = 1) (r : Z → ℝ) (j : Z) :
    ∑ k, (1 * G R0 R1 B y c 0 j k + Ei * G R0 R1 B y c 1 j k) * r k =
      Ei * (∑ k, (R1 * B y 1 j k + E * R0 * B y 0 j k) * r k) / c := by
  simp only [G]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun k _ => by linear_combination (-(R0 * B y 0 j k * r k / c)) * hE)

lemma rowC (y : Fin 2) {p : ℂ} (hp : p ≠ 0) {c : ℝ} (hc : c ≠ 0) (E : ℂ) (w : Z → ℂ) (j : Z) :
    ∑ k, (E * (G R0 R1 B y c 0 j k : ℂ) + 1 * (G R0 R1 B y c 1 j k : ℂ)) * w k =
      (∑ k, (p * (R1 : ℂ) * (B y 1 j k : ℂ) + p * E * (R0 : ℂ) * (B y 0 j k : ℂ)) * w k) /
        (p * c) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [G]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  field_simp
  ring

lemma rowC' (y : Fin 2) {p : ℂ} (hp : p ≠ 0) {c : ℝ} (hc : c ≠ 0) (E Ei : ℂ) (hE : E * Ei = 1)
    (w : Z → ℂ) (j : Z) :
    ∑ k, (1 * (G R0 R1 B y c 0 j k : ℂ) + Ei * (G R0 R1 B y c 1 j k : ℂ)) * w k =
      Ei * (∑ k, (p * (R1 : ℂ) * (B y 1 j k : ℂ) + p * E * (R0 : ℂ) * (B y 0 j k : ℂ)) * w k) /
        (p * c) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [G]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  field_simp
  linear_combination (-((R0 : ℂ) * (B y 0 j k : ℂ) * w k)) * hE

lemma tilt1 (y : Fin 2) {c : ℝ} (hc : 0 < c) (E Lt S : ℝ) (r : Z → ℝ) (hr : ∀ j, 0 < r j)
    (hrow : ∀ j, ∑ k, (R1 * B y 1 j k + E * R0 * B y 0 j k) * r k ≤ Lt * r j)
    (hS : Lt ≤ S * c) (j : Z) :
    ∑ k, (E * G R0 R1 B y c 0 j k + 1 * G R0 R1 B y c 1 j k) * r k ≤ S * r j := by
  rw [rowG, div_le_iff₀ hc]
  nlinarith [hrow j, hr j]

lemma tilt2 (hB : ∀ y x j k, 0 ≤ B y x j k) (hR0 : 0 < R0) (hR1 : 0 < R1)
    {c0 c1 : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) (E Ei : ℝ) (hE : E * Ei = 1) (hE0 : 0 ≤ E)
    (hEi : 0 ≤ Ei) (L0t L1t S : ℝ) (hL0t : 0 ≤ L0t) (r : Z → ℝ) (hr : ∀ j, 0 < r j)
    (hrow0 : ∀ j, ∑ k, (R1 * B 0 1 j k + E * R0 * B 0 0 j k) * r k ≤ L0t * r j)
    (hrow1 : ∀ j, ∑ k, (R1 * B 1 1 j k + E * R0 * B 1 0 j k) * r k ≤ L1t * r j)
    (hS : Ei * L0t * L1t ≤ S * c0 * c1) (j : Z) :
    ∑ l, (E * G R0 R1 B 1 c1 0 j l + 1 * G R0 R1 B 1 c1 1 j l) *
      ∑ k, (1 * G R0 R1 B 0 c0 0 l k + Ei * G R0 R1 B 0 c0 1 l k) * r k ≤ S * r j := by
  have inner : ∀ l, ∑ k, (1 * G R0 R1 B 0 c0 0 l k + Ei * G R0 R1 B 0 c0 1 l k) * r k ≤
      Ei * L0t / c0 * r l := by
    intro l
    rw [rowG' 0 c0 E Ei hE, div_le_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left (hrow0 l) hEi
    have e : Ei * L0t / c0 * r l * c0 = Ei * (L0t * r l) := by field_simp
    rw [e]; exact this
  have hP : ∀ l, 0 ≤ E * G R0 R1 B 1 c1 0 j l + 1 * G R0 R1 B 1 c1 1 j l := fun l =>
    add_nonneg (mul_nonneg hE0 (G_nonneg hB hR0 hR1 _ hc1 _ _ _))
      (mul_nonneg zero_le_one (G_nonneg hB hR0 hR1 _ hc1 _ _ _))
  have hK : 0 ≤ Ei * L0t / c0 := div_nonneg (mul_nonneg hEi hL0t) hc0.le
  calc _ ≤ ∑ l, (E * G R0 R1 B 1 c1 0 j l + 1 * G R0 R1 B 1 c1 1 j l) *
        (Ei * L0t / c0 * r l) :=
        Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (inner l) (hP l))
    _ = Ei * L0t / c0 * ∑ l, (E * G R0 R1 B 1 c1 0 j l + 1 * G R0 R1 B 1 c1 1 j l) * r l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
    _ = Ei * L0t / c0 * ((∑ l, (R1 * B 1 1 j l + E * R0 * B 1 0 j l) * r l) / c1) := by
        rw [rowG]
    _ ≤ Ei * L0t / c0 * (L1t * r j / c1) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hrow1 j) hc1.le) hK
    _ = (Ei * L0t * L1t) * r j / (c0 * c1) := by field_simp
    _ ≤ S * r j := by
        rw [div_le_iff₀ (mul_pos hc0 hc1)]
        nlinarith [hr j]


lemma om1_re (m : ℕ) : (om m 1).re = (1 - uu m ^ 2) / (1 + uu m ^ 2) := by
  rw [om_re]; simp [hh]

lemma om1_im (m : ℕ) : (om m 1).im = -(2 * uu m) / (1 + uu m ^ 2) := by
  rw [om_im]; simp [hh]

lemma om0_re (m : ℕ) : (om m 0).re = (1 - vv m ^ 2) / (1 + vv m ^ 2) := by
  rw [om_re]; simp [hh]

lemma om0_im (m : ℕ) : (om m 0).im = 2 * vv m / (1 + vv m ^ 2) := by
  rw [om_im]; simp [hh]

lemma qb {k1 k0 : ℂ} {ε ι : ℝ} (hε1 : ε ≤ 1) (hι0 : 0 ≤ ι) (h1r : 1 - ε ≤ k1.re)
    (h0r : 1 - ε ≤ k0.re) (h1i : |k1.im| ≤ ι) (h0i : |k0.im| ≤ ι) (hn1 : ‖k1‖ ≤ 1)
    (hn0 : ‖k0‖ ≤ 1) :
    1 - 2 * ε - ι ^ 2 ≤ (k1 * k0).re ∧ (k1 * k0).re ≤ 1 ∧ |(k1 * k0).im| ≤ 2 * ι := by
  have hr1 : |k1.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hn1
  have hr0 : |k0.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hn0
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.mul_re]
    have a1 : (1 - ε) * (1 - ε) ≤ k1.re * k0.re :=
      mul_le_mul h1r h0r (by linarith) (by linarith)
    have a2 : k1.im * k0.im ≤ ι * ι := by
      calc k1.im * k0.im ≤ |k1.im * k0.im| := le_abs_self _
        _ = |k1.im| * |k0.im| := abs_mul _ _
        _ ≤ ι * ι := mul_le_mul h1i h0i (abs_nonneg _) hι0
    nlinarith [sq_nonneg ε]
  · calc (k1 * k0).re ≤ ‖k1 * k0‖ := Complex.re_le_norm _
      _ = ‖k1‖ * ‖k0‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hn1 hn0 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [Complex.mul_im]
    have b1 : |k1.re * k0.im| ≤ 1 * ι := by
      rw [abs_mul]; exact mul_le_mul hr1 h0i (abs_nonneg _) zero_le_one
    have b2 : |k1.im * k0.re| ≤ ι * 1 := by
      rw [abs_mul]; exact mul_le_mul h1i hr0 (abs_nonneg _) hι0
    calc |k1.re * k0.im + k1.im * k0.re| ≤ |k1.re * k0.im| + |k1.im * k0.re| := abs_add_le _ _
      _ ≤ 2 * ι := by linarith

set_option maxHeartbeats 1000000 in
lemma arith1 {u v n T c tz φ σ1 kr ki : ℝ} (hu : 0 < u) (hus : u ≤ 1 / 2 ^ 64)
    (hv2 : v ≤ 2 * u) (hv : u ≤ v) (hc : 0 < c) (hcle : c ≤ 1 / 2 ^ 200) (hn1 : 1 ≤ n)
    (hnT : n * T = c) (hT0 : 0 ≤ T) (htz : 1 / 4 ≤ tz) (hφ : |φ| ≤ 32 * v) (hσ0 : 0 ≤ σ1)
    (hσ : σ1 ≤ 2 ^ 22 * u * T) (hkr : 1 - 2 ^ 24 * v ^ 2 * T ≤ kr) (hkr1 : kr ≤ 1)
    (hki : |ki| ≤ 2 ^ 24 * u * T)
    (H : 1 / 2 ≤ ((1 - u ^ 2) * kr + 2 * u * ki) / (1 + u ^ 2) →
      |((1 - u ^ 2) * ki - 2 * u * kr) / (1 + u ^ 2)| ≤
        1000 * n * (1 - ((1 - u ^ 2) * kr + 2 * u * ki) / (1 + u ^ 2) + |φ| * σ1 / tz)) :
    T ≤ 2001 * c * u := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 ^ 24 * v ^ 2 * T := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι, ι = 2 ^ 24 * u * T := ⟨_, rfl⟩
  rw [← hε] at hkr
  rw [← hι] at hki
  have hD : 0 < 1 + u ^ 2 := by positivity
  have hu2 : u ^ 2 ≤ 1 / 2 ^ 128 := by
    calc u ^ 2 ≤ (1 / 2 ^ 64) ^ 2 := pow_le_pow_left₀ hu.le hus 2
      _ = 1 / 2 ^ 128 := by norm_num
  have hTc : T ≤ c := by nlinarith
  have hvv : v ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have hεs : ε ≤ 1 / 2 ^ 100 := by
    calc ε ≤ 2 ^ 24 * (4 * (1 / 2 ^ 128)) * (1 / 2 ^ 200) := by
          rw [hε]; gcongr; linarith; linarith
      _ ≤ 1 / 2 ^ 100 := by norm_num
  have hTs : T ≤ 1 / 2 ^ 200 := hTc.trans hcle
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hι0 : 0 ≤ ι := by rw [hι]; positivity
  have hki' := abs_le.mp hki
  have f1 : (1 - u ^ 2) * (1 - ε) ≤ (1 - u ^ 2) * kr :=
    mul_le_mul_of_nonneg_left hkr (by linarith)
  have f2 : u * (-ι) ≤ u * ki := mul_le_mul_of_nonneg_left hki'.1 hu.le
  have f2' : u * ki ≤ u * ι := mul_le_mul_of_nonneg_left hki'.2 hu.le
  have f3 : (1 - u ^ 2) * ki ≤ (1 - u ^ 2) * ι := mul_le_mul_of_nonneg_left hki'.2 (by linarith)
  have f4 : u * (1 - ε) ≤ u * kr := mul_le_mul_of_nonneg_left hkr hu.le
  have hre : 1 / 2 ≤ ((1 - u ^ 2) * kr + 2 * u * ki) / (1 + u ^ 2) := by
    rw [le_div_iff₀ hD]
    have : u * ι ≤ 1 / 2 ^ 100 := by
      calc u * ι ≤ 1 * (2 ^ 24 * 1 * (1 / 2 ^ 200)) := by
            rw [hι]; gcongr <;> linarith
        _ ≤ 1 / 2 ^ 100 := by norm_num
    nlinarith [mul_nonneg (sq_nonneg u) hε0]
  have him : u ≤ |((1 - u ^ 2) * ki - 2 * u * kr) / (1 + u ^ 2)| := by
    refine le_trans ?_ (neg_le_abs _)
    rw [← neg_div, le_div_iff₀ hD]
    have : u * (u ^ 2 + 2 * ε + 2 ^ 24 * T) ≤ u * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hu.le
    have : ι = u * (2 ^ 24 * T) := by rw [hι]; ring
    nlinarith [mul_nonneg (sq_nonneg u) hι0]
  have hre2 : 1 - ((1 - u ^ 2) * kr + 2 * u * ki) / (1 + u ^ 2) ≤
      2 * u ^ 2 + ε + 2 * u * ι := by
    have e : 1 - ((1 - u ^ 2) * kr + 2 * u * ki) / (1 + u ^ 2) =
        ((1 + u ^ 2) - ((1 - u ^ 2) * kr + 2 * u * ki)) / (1 + u ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ hD]
    linarith [mul_nonneg (sq_nonneg u) hε0, mul_nonneg (pow_nonneg hu.le 3) hι0,
      pow_nonneg hu.le 4]
  have hph : |φ| * σ1 / tz ≤ 2 ^ 29 * v * u * T := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : |φ| * σ1 ≤ (32 * v) * (2 ^ 22 * u * T) :=
      mul_le_mul hφ hσ hσ0 (by linarith)
    have h2 : 0 ≤ |φ| * σ1 := mul_nonneg (abs_nonneg _) hσ0
    nlinarith
  have hmain := him.trans (H hre)
  have hY : 1000 * n * (1 - ((1 - u ^ 2) * kr + 2 * u * ki) / (1 + u ^ 2) + |φ| * σ1 / tz) ≤
      1000 * n * (2 * u ^ 2 + ε + 2 * u * ι + 2 ^ 29 * v * u * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e1 : n * ε = 2 ^ 24 * (c * v ^ 2) := by rw [hε, ← hnT]; ring
  have e2 : n * (u * ι) = 2 ^ 24 * (c * u ^ 2) := by rw [hι, ← hnT]; ring
  have e3 : n * (v * u * T) = c * (v * u) := by rw [← hnT]; ring
  have g1 : c * v ^ 2 ≤ c * (4 * u ^ 2) := mul_le_mul_of_nonneg_left hvv hc.le
  have g2 : c * (v * u) ≤ c * (2 * u * u) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv2 hu.le) hc.le
  have hk : u ≤ 2000 * n * u ^ 2 + 2 ^ 41 * c * u ^ 2 := by
    have : 0 ≤ c * u ^ 2 := by positivity
    have e5 : 1000 * n * (2 * u ^ 2 + ε + 2 * u * ι + 2 ^ 29 * v * u * T) =
        2000 * n * u ^ 2 + 1000 * (n * ε) + 2000 * (n * (u * ι)) +
          2 ^ 29 * 1000 * (n * (v * u * T)) := by ring
    rw [e1, e2, e3] at e5
    linarith only [hmain, hY, e5, g1, g2, this]
  have hk' : u * 1 ≤ u * (2000 * n * u + 2 ^ 41 * c * u) := by linarith only [hk]
  have hk2 := le_of_mul_le_mul_left hk' hu
  have hcu : c * u ≤ 1 / 2 ^ 200 * (1 / 2 ^ 64) := mul_le_mul hcle hus hu.le (by norm_num)
  have hnu : 1 ≤ 2001 * n * u := by
    norm_num at hcu
    have : 0 ≤ n * u := mul_nonneg (zero_le_one.trans hn1) hu.le
    linarith only [hk2, hcu, this]
  have := mul_le_mul_of_nonneg_left hnu hT0
  have e4 : T * (2001 * n * u) = 2001 * c * u := by rw [← hnT]; ring
  linarith only [this, e4]

set_option maxHeartbeats 1000000 in
lemma arith2 {u v n m T c tz φ σ0 σ1 a b qr qi : ℝ} (hu : 0 < u) (hus : u ≤ 1 / 2 ^ 64)
    (hvu : v - u = u ^ 2 / 2 ^ 32) (hv2 : v ≤ 2 * u) (hc : 0 < c) (hcle : c ≤ 1 / 2 ^ 200)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) (hum : m * u ^ 2 = 1) (hnT : n * T = c) (hT0 : 0 ≤ T)
    (hT2 : T ≤ 2001 * c * u) (htz : 1 / 4 ≤ tz) (hφ : |φ| ≤ 32 * v) (hσ0 : 0 ≤ σ0)
    (hσ1 : 0 ≤ σ1) (hσ0' : σ0 ≤ 2 ^ 22 * u * T) (hσ1' : σ1 ≤ 2 ^ 22 * u * T)
    (ha : 1 - a = 2 * (v - u) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)))
    (hb : b = 2 * (v - u) * (1 + u * v) / ((1 + u ^ 2) * (1 + v ^ 2)))
    (hqr : 1 - 2 * (2 ^ 24 * v ^ 2 * T) - (2 ^ 24 * u * T) ^ 2 ≤ qr) (hqr1 : qr ≤ 1)
    (hqi : |qi| ≤ 2 * (2 ^ 24 * u * T))
    (H : 1 / 2 ≤ a * qr - b * qi → |a * qi + b * qr| ≤
      1000 * n * (1 - (a * qr - b * qi) + |φ| * (σ1 + σ0 + σ1 * σ0) / tz)) : False := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 ^ 24 * v ^ 2 * T := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι, ι = 2 ^ 24 * u * T := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = v - u := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + u ^ 2) * (1 + v ^ 2) := ⟨_, rfl⟩
  rw [← hε, ← hι] at hqr
  rw [← hι] at hqi
  rw [← hd, ← hD] at ha hb
  rw [← hd] at hvu
  have hu2 : u ^ 2 ≤ 1 / 2 ^ 128 := by
    calc u ^ 2 ≤ (1 / 2 ^ 64) ^ 2 := pow_le_pow_left₀ hu.le hus 2
      _ = 1 / 2 ^ 128 := by norm_num
  have hu2p : 0 < u ^ 2 := by positivity
  have hd0 : 0 < d := by rw [hvu]; positivity
  have hv0 : 0 ≤ v := by linarith only [hd, hd0, hu]
  have hvv : v ^ 2 ≤ 4 * u ^ 2 := by
    have := mul_le_mul hv2 hv2 hv0 (by linarith only [hu])
    linarith only [this]
  have hdu : d ≤ u := by
    have : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith only [hus]) hu.le
    rw [hvu]; linarith only [this, hu2p]
  have hTc : T ≤ c := by
    have := mul_le_mul_of_nonneg_left hn1 hT0
    linarith only [this, hnT]
  have hTs : T ≤ 1 / 2 ^ 200 := hTc.trans hcle
  have huv : u * v ≤ 1 / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left hv2 hu.le
    linarith only [this, hu2]
  have hD1 : 1 ≤ D := by
    rw [hD]; linarith only [mul_nonneg (sq_nonneg u) (sq_nonneg v), sq_nonneg u, sq_nonneg v]
  have hD2 : D ≤ 1 + 1 / 2 ^ 100 := by
    rw [hD]
    have : u ^ 2 * v ^ 2 ≤ u ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hvv, hu2]) (sq_nonneg u)
    linarith only [this, hvv, hu2]
  have hDp : 0 < D := by linarith
  have ha1 : 1 - a ≤ 2 * d ^ 2 := by rw [ha]; exact div_le_self (by positivity) hD1
  have ha0 : 0 ≤ 1 - a := by rw [ha]; positivity
  have hbD : b * D = 2 * d * (1 + u * v) := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hduv : d * (u * v) ≤ d * (1 / 2 ^ 100) := mul_le_mul_of_nonneg_left huv hd0.le
  have hduv0 : 0 ≤ d * (u * v) := mul_nonneg hd0.le (by positivity)
  have hb3 : b ≤ 3 * d := by
    have : b * 1 ≤ b * D := mul_le_mul_of_nonneg_left hD1 hb0
    linarith only [this, hbD, hduv, hd0]
  have hb2 : 2 * d - 3 * d / 2 ^ 100 ≤ b := by
    have : b * D ≤ b * (1 + 1 / 2 ^ 100) := mul_le_mul_of_nonneg_left hD2 hb0
    linarith only [this, hbD, hduv0, hb3]
  have hd2 : d ^ 2 ≤ 1 / 2 ^ 128 := (pow_le_pow_left₀ hd0.le hdu 2).trans hu2
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hι0 : 0 ≤ ι := by rw [hι]; positivity
  have hεs : ε ≤ 1 / 2 ^ 100 := by
    calc ε ≤ 2 ^ 24 * (4 * (1 / 2 ^ 128)) * (1 / 2 ^ 200) := by
          rw [hε]; gcongr; linarith
      _ ≤ 1 / 2 ^ 100 := by norm_num
  have hιs : ι ≤ 1 / 2 ^ 100 := by
    calc ι ≤ 2 ^ 24 * (1 / 2 ^ 64) * (1 / 2 ^ 200) := by
          rw [hι]; gcongr
      _ ≤ 1 / 2 ^ 100 := by norm_num
  have hιι : ι ^ 2 ≤ ι := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hιs] : ι ≤ 1) hι0
    linarith only [this]
  have hqi' := abs_le.mp hqi
  have hqr0 : 9 / 10 ≤ qr := by linarith only [hqr, hεs, hιι, hιs]
  have ha9 : 9 / 10 ≤ a := by linarith only [ha1, hd2]
  -- real part
  have r1 : 9 / 10 * qr ≤ a * qr := mul_le_mul_of_nonneg_right ha9 (by linarith)
  have r2 : b * qi ≤ b * (2 * ι) := mul_le_mul_of_nonneg_left hqi'.2 hb0
  have r3 : b * ι ≤ 1 * ι := mul_le_mul_of_nonneg_right (by linarith) hι0
  have hre : 1 / 2 ≤ a * qr - b * qi := by linarith only [r1, r2, r3, hqr0, hιs]
  have hmain := H hre
  -- imaginary part
  have i1 : a * (-(2 * ι)) ≤ a * qi := mul_le_mul_of_nonneg_left hqi'.1 (by linarith)
  have i2 : a * ι ≤ 1 * ι := mul_le_mul_of_nonneg_right (by linarith) hι0
  have i3 : b * (1 - 2 * ε - ι ^ 2) ≤ b * qr := mul_le_mul_of_nonneg_left hqr hb0
  have i4 : b * (2 * ε + ι ^ 2) ≤ (3 * d) * (3 / 2 ^ 100) :=
    mul_le_mul hb3 (by linarith) (by positivity) (by positivity)
  have hιc : ι ≤ 2 ^ 24 * 2001 * (c * u ^ 2) := by
    rw [hι]
    have := mul_le_mul_of_nonneg_left hT2 (by positivity : (0:ℝ) ≤ 2 ^ 24 * u)
    linarith only [this]
  have him : 19 / 10 * d - 2 ^ 36 * (c * u ^ 2) ≤ |a * qi + b * qr| := by
    refine le_trans ?_ (le_abs_self _)
    have : 0 ≤ c * u ^ 2 := by positivity
    linarith only [i1, i2, i3, i4, hιc, hb2, hd0, this]
  -- the error term
  have j1 : a * (1 - 2 * ε - ι ^ 2) ≤ a * qr := mul_le_mul_of_nonneg_left hqr (by linarith)
  have j2 : a * (2 * ε + ι ^ 2) ≤ 1 * (2 * ε + ι ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hσ : σ1 + σ0 + σ1 * σ0 ≤ 2 ^ 24 * u * T := by
    have hs : 2 ^ 22 * u * T ≤ 1 := by
      calc 2 ^ 22 * u * T ≤ 2 ^ 22 * (1 / 2 ^ 64) * (1 / 2 ^ 200) := by gcongr
        _ ≤ 1 := by norm_num
    have : σ1 * σ0 ≤ σ1 * 1 := mul_le_mul_of_nonneg_left (hσ0'.trans hs) hσ1
    linarith only [this, hσ0', hσ1', mul_nonneg hu.le hT0]
  have hph : |φ| * (σ1 + σ0 + σ1 * σ0) / tz ≤ 2 ^ 31 * (v * u * T) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : |φ| * (σ1 + σ0 + σ1 * σ0) ≤ (32 * v) * (2 ^ 24 * u * T) :=
      mul_le_mul hφ hσ (by positivity) (by positivity)
    have h2 : 0 ≤ |φ| * (σ1 + σ0 + σ1 * σ0) := by positivity
    have h3 : (v * u * T) * (1 / 4) ≤ (v * u * T) * tz :=
      mul_le_mul_of_nonneg_left htz (by positivity)
    linarith only [h1, h3]
  have hX : 1 - (a * qr - b * qi) + |φ| * (σ1 + σ0 + σ1 * σ0) / tz ≤
      2 * d ^ 2 + 2 * ε + ι ^ 2 + 2 * (b * ι) + 2 ^ 31 * (v * u * T) := by
    linarith only [j1, j2, r2, ha1, hph]
  have hn0 : 0 ≤ 1000 * n := by linarith only [hn1]
  have hY := mul_le_mul_of_nonneg_left hX hn0
  -- the pieces times n
  have k1 : n * d ^ 2 ≤ u ^ 2 / 2 ^ 64 := by
    have : n * d ^ 2 ≤ m * d ^ 2 := mul_le_mul_of_nonneg_right hnm (sq_nonneg d)
    have e : m * d ^ 2 = u ^ 2 / 2 ^ 64 := by
      rw [hvu]
      have : m * (u ^ 2 / 2 ^ 32) ^ 2 = (m * u ^ 2) * u ^ 2 / 2 ^ 64 := by ring
      rw [this, hum]; ring
    linarith only [this, e]
  have k2 : n * ε ≤ 2 ^ 26 * (c * u ^ 2) := by
    have e : n * ε = 2 ^ 24 * (c * v ^ 2) := by rw [hε, ← hnT]; ring
    have := mul_le_mul_of_nonneg_left hvv hc.le
    linarith only [e, this]
  have k3 : n * ι ^ 2 ≤ c * u ^ 2 := by
    have e : n * ι ^ 2 = 2 ^ 48 * (c * u ^ 2) * T := by rw [hι, ← hnT]; ring
    have : 2 ^ 48 * (c * u ^ 2) * T ≤ 2 ^ 48 * (c * u ^ 2) * (1 / 2 ^ 200) :=
      mul_le_mul_of_nonneg_left hTs (by positivity)
    have : 0 ≤ c * u ^ 2 := by positivity
    linarith only [e, this, ‹2 ^ 48 * (c * u ^ 2) * T ≤ _›]
  have k4 : n * (b * ι) ≤ 3 * 2 ^ 24 * (c * u ^ 2) := by
    have e : n * (b * ι) = 2 ^ 24 * c * u * b := by rw [hι, ← hnT]; ring
    have : 2 ^ 24 * c * u * b ≤ 2 ^ 24 * c * u * (3 * d) :=
      mul_le_mul_of_nonneg_left hb3 (by positivity)
    have : 2 ^ 24 * c * u * (3 * d) ≤ 2 ^ 24 * c * u * (3 * u) :=
      mul_le_mul_of_nonneg_left (by linarith only [hdu]) (by positivity)
    linarith only [e, ‹2 ^ 24 * c * u * b ≤ _›, this]
  have k5 : n * (v * u * T) ≤ 2 * (c * u ^ 2) := by
    have e : n * (v * u * T) = c * u * v := by rw [← hnT]; ring
    have := mul_le_mul_of_nonneg_left hv2 (by positivity : (0:ℝ) ≤ c * u)
    linarith only [e, this]
  have e6 : 1000 * n * (2 * d ^ 2 + 2 * ε + ι ^ 2 + 2 * (b * ι) + 2 ^ 31 * (v * u * T)) =
      1000 * (2 * (n * d ^ 2) + 2 * (n * ε) + n * ι ^ 2 + 2 * (n * (b * ι)) +
        2 ^ 31 * (n * (v * u * T))) := by ring
  have hcu : c * u ^ 2 ≤ 1 / 2 ^ 200 * u ^ 2 := mul_le_mul_of_nonneg_right hcle hu2p.le
  rw [hvu] at him
  linarith only [him, hmain, hY, e6, k1, k2, k3, k4, k5, hcu, hu2p]

end WordAux

open WordAux in

theorem word_test {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    [Nonempty Z] (hn : Fintype.card Z ≤ m)
    (B : Fin 2 → Fin 3 → Z → Z → ℝ) (hB : ∀ y x j k, 0 ≤ B y x j k)
    {R0 R1 : ℝ} (hR0 : 0 < R0) (hR1 : 0 < R1)
    (L : Fin 2 → ℝ → ℝ) (hL : ∀ y, 0 < L y 0)
    (hsub : ∀ τ : ℝ, |τ| ≤ tz → ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      (∀ j, ∑ k, (R1 * B 0 1 j k + Real.exp τ * R0 * B 0 0 j k) * r k ≤ L 0 τ * r j) ∧
      (∀ j, ∑ k, (R1 * B 1 1 j k + Real.exp τ * R0 * B 1 0 j k) * r k ≤ L 1 τ * r j))
    {σ0 σ1 : ℝ} (hσ0 : 0 ≤ σ0) (hσ1 : 0 ≤ σ1)
    (hL0 : ∀ τ : ℝ, |τ| ≤ tz → Real.exp (-τ) * L 0 τ ≤ (1 + σ0) * L 0 0)
    (hL1 : ∀ τ : ℝ, |τ| ≤ tz → L 1 τ ≤ (1 + σ1) * L 1 0)
    (hσ0' : σ0 ≤ 2 ^ 22 * uu m * (cst / Fintype.card Z))
    (hσ1' : σ1 ≤ 2 ^ 22 * uu m * (cst / Fintype.card Z))
    {φ : ℝ} (hφ : |φ| ≤ 32 * vv m) (p : ℂ) (hp : p ≠ 0)
    (w : Z → ℂ) (hw : w ≠ 0) (lam κ : Fin 2 → ℂ)
    (heig : ∀ y j, ∑ k, (p * (R1 : ℂ) * (B y 1 j k : ℂ) +
        p * Complex.exp ((φ : ℂ) * I) * (R0 : ℂ) * (B y 0 j k : ℂ)) * w k = lam y * w j)
    (hlam1 : lam 1 = om m 1 * p * κ 1 * (L 1 0 : ℂ))
    (hlam0 : lam 0 = om m 0 * p * Complex.exp ((φ : ℂ) * I) * κ 0 * (L 0 0 : ℂ))
    (hκn : ∀ y, ‖κ y‖ ≤ 1)
    (hκre : ∀ y, 1 - 2 ^ 24 * vv m ^ 2 * (cst / Fintype.card Z) ≤ (κ y).re)
    (hκim : ∀ y, |(κ y).im| ≤ 2 ^ 24 * uu m * (cst / Fintype.card Z)) :
    False := by
  classical
  have hL10 := hL 1
  have hL00 := hL 0
  -- the tilt log-ratio
  have htz : 1 / 4 ≤ tz := by
    have := Real.one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
    unfold tz; norm_num at this ⊢; linarith
  have htz0 : 0 < tz := by linarith
  have hφtz : |φ| ≤ tz := by
    have := vv_small hm; linarith
  have hab : |tz| ≤ tz := (abs_of_pos htz0).le
  have hab' : |-tz| ≤ tz := by rw [abs_neg]; exact hab
  have hab0 : |(0 : ℝ)| ≤ tz := by simp; exact htz0.le
  have hLnn : ∀ τ, |τ| ≤ tz → 0 ≤ L 0 τ ∧ 0 ≤ L 1 τ := by
    intro τ hτ
    obtain ⟨r, hr, h0, h1⟩ := hsub τ hτ
    obtain ⟨j⟩ := ‹Nonempty Z›
    have hs : ∀ y, 0 ≤ ∑ k, (R1 * B y 1 j k + Real.exp τ * R0 * B y 0 j k) * r k := fun y =>
      Finset.sum_nonneg (fun k _ => mul_nonneg (add_nonneg (mul_nonneg hR1.le (hB _ _ _ _))
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le hR0.le) (hB _ _ _ _))) (hr k).le)
    exact ⟨(mul_nonneg_iff_of_pos_right (hr j)).mp ((hs 0).trans (h0 j)),
      (mul_nonneg_iff_of_pos_right (hr j)).mp ((hs 1).trans (h1 j))⟩
  obtain ⟨r0, hr0, hr00, hr01⟩ := hsub 0 hab0
  obtain ⟨r1, hr1, hr10, hr11⟩ := hsub tz hab
  obtain ⟨r2, hr2, hr20, hr21⟩ := hsub (-tz) hab'
  have hE : ∀ τ : ℝ, Real.exp τ * Real.exp (-τ) = 1 := fun τ => by
    rw [← Real.exp_add]; simp
  have hEc : Complex.exp ((φ : ℂ) * I) * (Complex.exp ((φ : ℂ) * I))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  -- Step 1: the minus outcome alone
  set a1 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0 with ha1
  set μ1 : ℂ := lam 1 / (p * L 1 0) with hμ1
  have hμ1e : μ1 = om m 1 * κ 1 := by
    rw [hμ1, hlam1]; have : (L 1 0 : ℂ) ≠ 0 := by exact_mod_cast hL10.ne'
    field_simp
  have step1 : 1 / 2 ≤ μ1.re → |μ1.im| ≤ 1000 * (Fintype.card Z : ℝ) * (1 - μ1.re + |φ| * σ1 / tz) := by
    intro hre
    refine tilt_imag_bound a1 (G R0 R1 B 1 (L 1 0)) (fun i j k => G_nonneg hB hR0 hR1 _ hL10 _ _ _)
      htz0 hσ1 r0 r1 r2 hr0 hr1 hr2 ?_ ?_ ?_ hφtz w hw μ1 ?_ hre
    · intro j
      rw [sum2']
      exact (tilt1 1 hL10 1 (L 1 0) 1 r0 hr0 (by simpa using hr01) (by simp) j).trans_eq (one_mul _)
    · intro j
      rw [sum2 (Real.exp tz) 1 _ (by simp [ha1]) (by simp [ha1])]
      exact tilt1 1 hL10 _ (L 1 tz) _ r1 hr1 hr11 (hL1 tz hab) j
    · intro j
      rw [sum2 (Real.exp (-tz)) 1 _ (by simp [ha1]) (by simp [ha1])]
      exact tilt1 1 hL10 _ (L 1 (-tz)) _ r2 hr2 hr21 (hL1 (-tz) hab') j
    · intro j
      rw [sum2 (Complex.exp ((φ : ℂ) * I)) 1 _ (by simp [ha1]) (by simp [ha1])
        (fun i j k => (G R0 R1 B 1 (L 1 0) i j k : ℂ))]
      rw [rowC 1 hp hL10.ne', heig 1 j, hμ1]
      have : (L 1 0 : ℂ) ≠ 0 := by exact_mod_cast hL10.ne'
      field_simp
  -- Step 2: the word minus-then-plus
  set a2 : Fin 2 × Fin 2 → ℝ := fun i => (if i.1 = 0 then 1 else 0) + (if i.2 = 0 then 0 else -1)
    with ha2
  set N2 : Fin 2 × Fin 2 → Z → Z → ℝ := fun i j k =>
    ∑ l, G R0 R1 B 1 (L 1 0) i.1 j l * G R0 R1 B 0 (L 0 0) i.2 l k with hN2
  have hN2r : ∀ i j k, N2 i j k = ∑ l, G R0 R1 B 1 (L 1 0) i.1 j l * G R0 R1 B 0 (L 0 0) i.2 l k :=
    fun _ _ _ => rfl
  have hN2c : ∀ i j k, (N2 i j k : ℂ) = ∑ l, (G R0 R1 B 1 (L 1 0) i.1 j l : ℂ) *
      (G R0 R1 B 0 (L 0 0) i.2 l k : ℂ) := fun _ _ _ => by simp [hN2]
  have hN2nn : ∀ i j k, 0 ≤ N2 i j k := fun i j k => Finset.sum_nonneg (fun l _ =>
    mul_nonneg (G_nonneg hB hR0 hR1 _ hL10 _ _ _) (G_nonneg hB hR0 hR1 _ hL00 _ _ _))
  set μ2 : ℂ := (Complex.exp ((φ : ℂ) * I))⁻¹ * lam 0 / (p * L 0 0) * (lam 1 / (p * L 1 0))
    with hμ2
  have hμ2e : μ2 = (om m 1 * om m 0) * (κ 1 * κ 0) := by
    rw [hμ2, hlam1, hlam0]
    have : (L 1 0 : ℂ) ≠ 0 := by exact_mod_cast hL10.ne'
    have : (L 0 0 : ℂ) ≠ 0 := by exact_mod_cast hL00.ne'
    have := Complex.exp_ne_zero ((φ : ℂ) * I)
    field_simp
  have hwt : ∀ τ : ℝ, Real.exp (a2 (0, 0) * τ) = Real.exp τ * 1 ∧
      Real.exp (a2 (0, 1) * τ) = Real.exp τ * Real.exp (-τ) ∧
      Real.exp (a2 (1, 0) * τ) = 1 * 1 ∧ Real.exp (a2 (1, 1) * τ) = 1 * Real.exp (-τ) := by
    intro τ; refine ⟨by simp [ha2], by simp [ha2, hE], by simp [ha2], by simp [ha2]⟩
  have hwt' : ∀ τ : ℝ, Real.exp (-(a2 (0, 0) * τ)) = Real.exp (-τ) * 1 ∧
      Real.exp (-(a2 (0, 1) * τ)) = Real.exp (-τ) * Real.exp (- -τ) ∧
      Real.exp (-(a2 (1, 0) * τ)) = 1 * 1 ∧ Real.exp (-(a2 (1, 1) * τ)) = 1 * Real.exp (- -τ) := by
    intro τ
    refine ⟨by simp [ha2], by simp [ha2]; rw [mul_comm]; exact (hE τ).symm, by simp [ha2],
      by simp [ha2]⟩
  set σ := σ1 + σ0 + σ1 * σ0 with hσ
  have hσnn : 0 ≤ σ := by positivity
  have hS : ∀ τ, |τ| ≤ tz → Real.exp (-τ) * L 0 τ * L 1 τ ≤ (1 + σ) * L 0 0 * L 1 0 := by
    intro τ hτ
    have h0 := hL0 τ hτ
    have h1 := hL1 τ hτ
    have hn0 : 0 ≤ Real.exp (-τ) * L 0 τ := mul_nonneg (Real.exp_pos _).le (hLnn τ hτ).1
    have e : (1 + σ) * L 0 0 * L 1 0 = ((1 + σ0) * L 0 0) * ((1 + σ1) * L 1 0) := by
      rw [hσ]; ring
    rw [e]
    exact mul_le_mul h0 h1 (hLnn τ hτ).2 (by positivity)
  have step2 : 1 / 2 ≤ μ2.re → |μ2.im| ≤ 1000 * (Fintype.card Z : ℝ) * (1 - μ2.re + |φ| * σ / tz) := by
    intro hre
    refine tilt_imag_bound a2 N2 hN2nn htz0 hσnn r0 r1 r2 hr0 hr1 hr2 ?_ ?_ ?_ hφtz w hw μ2 ?_ hre
    · intro j
      rw [sum22' _ _ N2 hN2r]
      have := tilt2 hB hR0 hR1 hL00 hL10 1 1 (by ring) zero_le_one zero_le_one (L 0 0) (L 1 0) 1
        hL00.le r0 hr0 (by simpa using hr00) (by simpa using hr01) (by simp) j
      exact this.trans_eq (one_mul _)
    · intro j
      obtain ⟨e1, e2, e3, e4⟩ := hwt tz
      rw [sum22 _ _ _ _ _ e1 e2 e3 e4 _ _ N2 hN2r]
      exact tilt2 hB hR0 hR1 hL00 hL10 _ _ (hE tz) (Real.exp_pos _).le (Real.exp_pos _).le
        (L 0 tz) (L 1 tz) _ (hLnn tz hab).1 r1 hr1 hr10 hr11 (hS tz hab) j
    · intro j
      obtain ⟨e1, e2, e3, e4⟩ := hwt' tz
      rw [sum22 _ _ _ _ _ e1 e2 e3 e4 _ _ N2 hN2r]
      have hS' := hS (-tz) hab'
      rw [neg_neg] at hS' ⊢
      exact tilt2 hB hR0 hR1 hL00 hL10 _ _ (by rw [mul_comm]; exact hE tz) (Real.exp_pos _).le
        (Real.exp_pos _).le (L 0 (-tz)) (L 1 (-tz)) _ (hLnn (-tz) hab').1 r2 hr2 hr20 hr21 hS' j
    · intro j
      have h00 : Complex.exp (((φ * a2 (0, 0) : ℝ) : ℂ) * I) = Complex.exp ((φ : ℂ) * I) * 1 := by
        simp [ha2]
      have h01 : Complex.exp (((φ * a2 (0, 1) : ℝ) : ℂ) * I) =
          Complex.exp ((φ : ℂ) * I) * (Complex.exp ((φ : ℂ) * I))⁻¹ := by
        rw [hEc]; simp [ha2]
      have h10 : Complex.exp (((φ * a2 (1, 0) : ℝ) : ℂ) * I) = 1 * 1 := by simp [ha2]
      have h11 : Complex.exp (((φ * a2 (1, 1) : ℝ) : ℂ) * I) =
          1 * (Complex.exp ((φ : ℂ) * I))⁻¹ := by
        rw [one_mul, ← Complex.exp_neg]; congr 1; simp [ha2]
      rw [sum22 _ _ _ _ _ h00 h01 h10 h11 (fun x j l => (G R0 R1 B 1 (L 1 0) x j l : ℂ))
        (fun x l k => (G R0 R1 B 0 (L 0 0) x l k : ℂ)) (fun i j k => (N2 i j k : ℂ)) hN2c]
      have inner : ∀ l, ∑ k, (1 * (G R0 R1 B 0 (L 0 0) 0 l k : ℂ) +
          (Complex.exp ((φ : ℂ) * I))⁻¹ * (G R0 R1 B 0 (L 0 0) 1 l k : ℂ)) * w k =
          (Complex.exp ((φ : ℂ) * I))⁻¹ * lam 0 / (p * L 0 0) * w l := by
        intro l
        rw [rowC' 0 hp hL00.ne' _ _ hEc, heig 0 l]; ring
      simp_rw [inner]
      calc _ = (Complex.exp ((φ : ℂ) * I))⁻¹ * lam 0 / (p * L 0 0) *
            ∑ l, (Complex.exp ((φ : ℂ) * I) * (G R0 R1 B 1 (L 1 0) 0 j l : ℂ) +
              1 * (G R0 R1 B 1 (L 1 0) 1 j l : ℂ)) * w l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
        _ = μ2 * w j := by
            rw [rowC 1 hp hL10.ne', heig 1 j, hμ2]; ring
  -- numerics
  have hu := uu_pos hm
  have hn1 : (1 : ℝ) ≤ (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnT : (Fintype.card Z : ℝ) * (cst / Fintype.card Z) = cst := by
    field_simp
  have hT0 : 0 ≤ cst / (Fintype.card Z : ℝ) := div_nonneg cst_pos.le (by linarith)
  have hTc : cst / (Fintype.card Z : ℝ) ≤ cst := div_le_self cst_pos.le hn1
  have hum : (m : ℝ) * uu m ^ 2 = 1 := by
    rw [uu_sq hm]; field_simp [(m_pos hm).ne']
  have hκr1 : ∀ y, (κ y).re ≤ 1 := fun y => (Complex.re_le_norm _).trans (hκn y)
  have e1re : μ1.re = ((1 - uu m ^ 2) * (κ 1).re + 2 * uu m * (κ 1).im) / (1 + uu m ^ 2) := by
    rw [hμ1e, Complex.mul_re, om1_re, om1_im]
    field_simp
    ring
  have e1im : μ1.im = ((1 - uu m ^ 2) * (κ 1).im - 2 * uu m * (κ 1).re) / (1 + uu m ^ 2) := by
    rw [hμ1e, Complex.mul_im, om1_re, om1_im]
    field_simp
    ring
  have hT2 := arith1 hu (uu_small hm) (vv_le_two hm) (uu_lt_vv hm).le cst_pos cst_le hn1 hnT
    hT0 htz hφ hσ1 hσ1' (hκre 1) (hκr1 1) (hκim 1) (by rw [← e1re, ← e1im]; exact step1)
  have hεle : 2 ^ 24 * vv m ^ 2 * (cst / Fintype.card Z) ≤ 1 := by
    have h1 : vv m ^ 2 ≤ (1 / 2 ^ 63) ^ 2 := pow_le_pow_left₀ (vv_pos hm).le (vv_small hm) 2
    calc 2 ^ 24 * vv m ^ 2 * (cst / Fintype.card Z) ≤
          2 ^ 24 * (1 / 2 ^ 63) ^ 2 * (1 / 2 ^ 200) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (hTc.trans cst_le) hT0
            (by positivity)
      _ ≤ 1 := by norm_num
  obtain ⟨hq1, hq2, hq3⟩ := qb hεle (mul_nonneg (mul_nonneg (by norm_num) hu.le) hT0)
    (hκre 1) (hκre 0) (hκim 1) (hκim 0) (hκn 1) (hκn 0)
  have hD : (1 + uu m ^ 2) * (1 + vv m ^ 2) ≠ 0 := by positivity
  have ha : 1 - (om m 1 * om m 0).re =
      2 * (vv m - uu m) ^ 2 / ((1 + uu m ^ 2) * (1 + vv m ^ 2)) := by
    rw [Complex.mul_re, om1_re, om1_im, om0_re, om0_im]
    field_simp
    ring
  have hb : (om m 1 * om m 0).im =
      2 * (vv m - uu m) * (1 + uu m * vv m) / ((1 + uu m ^ 2) * (1 + vv m ^ 2)) := by
    rw [Complex.mul_im, om1_re, om1_im, om0_re, om0_im]
    field_simp
    ring
  have e2re : μ2.re = (om m 1 * om m 0).re * (κ 1 * κ 0).re -
      (om m 1 * om m 0).im * (κ 1 * κ 0).im := by
    rw [hμ2e, Complex.mul_re]
  have e2im : μ2.im = (om m 1 * om m 0).re * (κ 1 * κ 0).im +
      (om m 1 * om m 0).im * (κ 1 * κ 0).re := by
    rw [hμ2e, Complex.mul_im]
  exact arith2 hu (uu_small hm) (vv_sub hm) (vv_le_two hm) cst_pos cst_le hn1
    (by exact_mod_cast hn) hum hnT hT0 hT2 htz hφ hσ0 hσ1 hσ0' hσ1' ha hb hq1 hq2 hq3
    (by rw [← e2re, ← e2im]; exact step2)

end Release010.TwoThirds
