import CatalystSize.TwoThirds.Params

/-! # The linear program (3.3) at word length one -/

noncomputable section
namespace Release010.TwoThirds

namespace LPAux

theorem core {h k x y α0 β0 α1 s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα0 : 0 ≤ α0) (hα0' : α0 ≤ 11/10) (hβ0 : 9/10 ≤ β0) (hβ0' : β0 ≤ 11/10)
    (hα1 : 9/10 ≤ α1) (hα1' : α1 ≤ 11/10) (hs : 9/10 ≤ s) (hs' : s ≤ 22/10)
    (h0 : h*α0 - k*β0 ≤ 1/2^50 * (1 + |h| + |k|) + 1/2^50 * x)
    (h1 : h*α1 + k*s ≤ 1/2^50 * (1 + |h| + |k|) + 1/2^50 * y)
    (hD : x/5 + y/5 - h/8 - 1/2^50 * |h| - 1/2^50 * |k| ≤ 6144) :
    x ≤ 2^20 ∧ y ≤ 2^20 ∧ |h| ≤ 2^20 ∧ |k| ≤ 2^20 := by
  rcases le_or_gt 0 h with hh | hh <;> rcases le_or_gt 0 k with hk | hk
  · simp only [abs_of_nonneg hh, abs_of_nonneg hk] at h0 h1 hD ⊢
    have := mul_nonneg hh hα0
    have := mul_le_mul_of_nonneg_left hα1 hh
    have := mul_le_mul_of_nonneg_left hs hk
    have := mul_le_mul_of_nonneg_left hβ0' hk
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [abs_of_nonneg hh, abs_of_neg hk] at h0 h1 hD ⊢
    have := mul_nonneg hh hα0
    have := mul_le_mul_of_nonneg_left hα1 hh
    have := mul_le_mul_of_nonpos_left hs' hk.le
    have := mul_le_mul_of_nonpos_left hβ0 hk.le
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [abs_of_neg hh, abs_of_nonneg hk] at h0 h1 hD ⊢
    have := mul_le_mul_of_nonpos_left hα0' hh.le
    have := mul_le_mul_of_nonpos_left hα1' hh.le
    have := mul_le_mul_of_nonneg_left hs hk
    have := mul_le_mul_of_nonneg_left hβ0' hk
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [abs_of_neg hh, abs_of_neg hk] at h0 h1 hD ⊢
    have := mul_le_mul_of_nonpos_left hα0' hh.le
    have := mul_le_mul_of_nonpos_left hα1' hh.le
    have := mul_le_mul_of_nonpos_left hs' hk.le
    have := mul_le_mul_of_nonpos_left hβ0 hk.le
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem eta_bd {u T η U h k : ℝ} (hu0 : 0 < u) (hu : u ≤ 1/2^64) (hT0 : 0 < T) (hT : T ≤ 1)
    (he0 : 0 ≤ η) (he : η ≤ T*u^6) (hU : U ≤ 4 + (|h| * T + |k| * T)/4) :
    η*(1+128*U) ≤ T*u^2*(1/2^50*(1+|h|+|k|)) := by
  have ha : 0 ≤ |h| + |k| := by positivity
  have hA0 : 0 ≤ 513 + 32*T*(|h|+|k|) := by positivity
  have h1 : η*(1+128*U) ≤ η*(513 + 32*T*(|h|+|k|)) :=
    mul_le_mul_of_nonneg_left (by linarith) he0
  have h2 : η*(513 + 32*T*(|h|+|k|)) ≤ T*u^6*(513 + 32*T*(|h|+|k|)) :=
    mul_le_mul_of_nonneg_right he hA0
  have h3 : T*(|h|+|k|) ≤ |h|+|k| := mul_le_of_le_one_left ha hT
  have hu4 : u^4 ≤ 1/2^256 := by
    have := pow_le_pow_left₀ hu0.le hu 4
    norm_num at this ⊢; exact this
  have h4 : u^4 * (513 + 32*T*(|h|+|k|)) ≤ (1/2^256)*(513+32*(|h|+|k|)) :=
    mul_le_mul hu4 (by linarith) hA0 (by norm_num)
  have h5 : (1/2^256:ℝ)*(513+32*(|h|+|k|)) ≤ 1/2^50*(1+|h|+|k|) := by
    norm_num; nlinarith [abs_nonneg h, abs_nonneg k]
  have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity : (0:ℝ) ≤ T*u^2)
  have : T*u^6*(513 + 32*T*(|h|+|k|)) = T*u^2*(u^4 * (513 + 32*T*(|h|+|k|))) := by ring
  linarith

theorem mid {u v T η : ℝ} (hu0 : 0 < u) (hu : u ≤ 1/2^64) (huv : u ≤ v) (hvu : v ≤ 2*u)
    (hT0 : 0 < T) (hT : T ≤ 1) (he0 : 0 ≤ η) (he : η ≤ T*u^6)
    {dA dB H J U a0 b0 a1 b1 : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB)
    (hU : U ≤ 4 + (|H| + |J|) / 4)
    (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 11 / 10 * v ^ 2)
    (hb0 : 9 / 10 * v ≤ b0) (hb0' : b0 ≤ 11 / 10 * v)
    (ha1 : 9 / 10 * u ^ 2 ≤ a1) (ha1' : a1 ≤ 11 / 10 * u ^ 2)
    (hb1 : 9 / 10 * u ≤ b1) (hb1' : b1 ≤ 11 / 10 * u)
    (hI0 : H * a0 - J * b0 ≤ η * (1 + 128 * U) + 64 * v ^ 2 * dB)
    (hI1 : H * a1 + J * b1 ≤ η * (1 + 128 * U) + 64 * v ^ 2 * dA)
    (hD : dB / (5 * u) + dA / (5 * v) - H / 8 - |H| * u ^ 2 / 8 - |J| * u / 8 ≤ 6144 * T) :
    dB ≤ 2 ^ 20 * u * T ∧ dA ≤ 2 ^ 20 * v * T ∧ |H| ≤ 2 ^ 20 * T ∧ |J| ≤ 2 ^ 20 * v * T := by
  have hv0 : 0 < v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have huT : 0 < u * T := by positivity
  have hvT : 0 < v * T := by positivity
  obtain ⟨x, rfl⟩ : ∃ x, dB = x * (u * T) := ⟨dB / (u*T), by field_simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, dA = y * (v * T) := ⟨dA / (v*T), by field_simp⟩
  obtain ⟨h, rfl⟩ : ∃ h, H = h * T := ⟨H / T, by field_simp⟩
  obtain ⟨k, rfl⟩ : ∃ k, J = k * (v * T) := ⟨J / (v*T), by field_simp⟩
  obtain ⟨α0, rfl⟩ : ∃ α, a0 = α * v^2 := ⟨a0 / v^2, by field_simp⟩
  obtain ⟨β0, rfl⟩ : ∃ β, b0 = β * v := ⟨b0 / v, by field_simp⟩
  obtain ⟨α1, rfl⟩ : ∃ α, a1 = α * u^2 := ⟨a1 / u^2, by field_simp⟩
  obtain ⟨s, rfl⟩ : ∃ s, b1 = s * u^2 / v := ⟨b1 * v / u^2, by field_simp⟩
  have hv2 : 0 < v^2 := by positivity
  have hu2 : 0 < u^2 := by positivity
  have hx : 0 ≤ x := (mul_nonneg_iff_of_pos_right huT).mp hdB
  have hy : 0 ≤ y := (mul_nonneg_iff_of_pos_right hvT).mp hdA
  have hα0 : 0 ≤ α0 := (mul_nonneg_iff_of_pos_right hv2).mp ha0
  have hα0' : α0 ≤ 11/10 := le_of_mul_le_mul_right ha0' hv2
  have hβ0 : 9/10 ≤ β0 := le_of_mul_le_mul_right hb0 hv0
  have hβ0' : β0 ≤ 11/10 := le_of_mul_le_mul_right hb0' hv0
  have hα1 : 9/10 ≤ α1 := le_of_mul_le_mul_right ha1 hu2
  have hα1' : α1 ≤ 11/10 := le_of_mul_le_mul_right ha1' hu2
  have es : s * u^2 = s * u^2 / v * v := by field_simp
  have huu : u * u ≤ u * v := mul_le_mul_of_nonneg_left huv hu0.le
  have huv2 : u * v ≤ u * (2*u) := mul_le_mul_of_nonneg_left hvu hu0.le
  have hs : 9/10 ≤ s := by
    have := mul_le_mul_of_nonneg_right hb1 hv0.le
    exact le_of_mul_le_mul_right (by linarith) hu2
  have hs' : s ≤ 22/10 := by
    have := mul_le_mul_of_nonneg_right hb1' hv0.le
    exact le_of_mul_le_mul_right (by linarith) hu2
  have aH : |h * T| = |h| * T := by rw [abs_mul, abs_of_pos hT0]
  have aJ : |k * (v * T)| = |k| * (v * T) := by rw [abs_mul, abs_of_pos hvT]
  rw [aH, aJ] at hU hD ⊢
  have hkv : |k| * (v * T) ≤ |k| * T :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hT0.le hv1) (abs_nonneg k)
  have hE := eta_bd (U := U) (h := h) (k := k) hu0 hu hT0 hT he0 he (by linarith)
  set Z := (1:ℝ)/2^50*(1+|h|+|k|) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hδ : 64 * u ≤ 1/2^50 := by
    have : (1:ℝ)/2^64 * 64 ≤ 1/2^50 := by norm_num
    linarith
  -- hI0
  have n0 : h*α0 - k*β0 ≤ Z + 1/2^50 * x := by
    have e1 : T*u^2*Z ≤ T*v^2*Z := by
      have : u^2 ≤ v^2 := pow_le_pow_left₀ hu0.le huv 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hT0.le) hZ0
    have e2 : T*v^2*x*(64*u) ≤ T*v^2*x*(1/2^50) :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < T*v^2)
    have : h * T * (α0 * v ^ 2) - k * (v * T) * (β0 * v) = T*v^2*(h*α0 - k*β0) := by ring
    linarith
  have n1 : h*α1 + k*s ≤ Z + 1/2^50 * y := by
    have hv3 : v^3 ≤ (2*u)^3 := pow_le_pow_left₀ hv0.le hvu 3
    have e2 : T*y*(64*v^3) ≤ T*y*(u^2*(1/2^50)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : u^2*(512*u) ≤ u^2*(1/2^50) := by
        refine mul_le_mul_of_nonneg_left ?_ hu2.le
        have : (1:ℝ)/2^64 * 512 ≤ 1/2^50 := by norm_num
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < T*u^2)
    have : h * T * (α1 * u ^ 2) + k * (v * T) * (s * u ^ 2 / v) = T*u^2*(h*α1 + k*s) := by
      field_simp
    linarith
  have nD : x/5 + y/5 - h/8 - 1/2^50 * |h| - 1/2^50 * |k| ≤ 6144 := by
    have e1 : x * (u * T) / (5 * u) = T * (x/5) := by field_simp
    have e2 : y * (v * T) / (5 * v) = T * (y/5) := by field_simp
    have f1 : |h| * T * u^2 / 8 ≤ T * (1/2^50 * |h|) := by
      have : u^2/8 ≤ 1/2^50 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        have h2 : ((1:ℝ)/2^64)^2/8 ≤ 1/2^50 := by norm_num
        linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |h| * T)
      linarith
    have f2 : |k| * (v * T) * u / 8 ≤ T * (1/2^50 * |k|) := by
      have : v*u/8 ≤ 1/2^50 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        have h2 : ((1:ℝ)/2^64)^2/4 ≤ 1/2^50 := by norm_num
        linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ |k| * T)
      linarith
    rw [e1, e2] at hD
    refine le_of_mul_le_mul_left ?_ hT0
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := core hx hy hα0 hα0' hβ0 hβ0' hα1 hα1' hs hs' n0 n1 nD
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right c1 huT.le; linarith
  · have := mul_le_mul_of_nonneg_right c2 hvT.le; linarith
  · have := mul_le_mul_of_nonneg_right c3 hT0.le; linarith
  · have := mul_le_mul_of_nonneg_right c4 hvT.le; linarith

end LPAux


theorem lp_solve {m : ℕ} (hm : 2 ^ 128 ≤ m) {n : ℝ} (hn1 : 1 ≤ n) (hnm : n ≤ m)
    {dA dB H J U a0 b0 a1 b1 : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB)
    (hU : U ≤ 4 + (|H| + |J|) / 4)
    (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 11 / 10 * vv m ^ 2)
    (hb0 : 9 / 10 * vv m ≤ b0) (hb0' : b0 ≤ 11 / 10 * vv m)
    (ha1 : 9 / 10 * uu m ^ 2 ≤ a1) (ha1' : a1 ≤ 11 / 10 * uu m ^ 2)
    (hb1 : 9 / 10 * uu m ≤ b1) (hb1' : b1 ≤ 11 / 10 * uu m)
    (hI0 : H * a0 - J * b0 ≤ eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dB)
    (hI1 : H * a1 + J * b1 ≤ eta m * (1 + 128 * U) + 64 * vv m ^ 2 * dA)
    (hD : dB / (5 * uu m) + dA / (5 * vv m) - H / 8 - |H| * uu m ^ 2 / 8 - |J| * uu m / 8 ≤
      6144 * (cst / n)) :
    dB ≤ 2 ^ 20 * uu m * (cst / n) ∧ dA ≤ 2 ^ 20 * vv m * (cst / n) ∧
      |H| ≤ 2 ^ 20 * (cst / n) ∧ |J| ≤ 2 ^ 20 * vv m * (cst / n) := by
  have hn0 : 0 < n := by linarith
  have hc := cst_pos
  have hT0 : 0 < cst / n := by positivity
  have hT : cst / n ≤ 1 := by
    rw [div_le_one hn0]
    have : (1:ℝ)/2^200 ≤ 1 := by norm_num
    linarith [cst_le]
  have hu0 := uu_pos hm
  have he : eta m ≤ cst / n * uu m ^ 6 := by
    rw [eta_eq hm]
    have h1 : cst * uu m ^ 2 ≤ cst / n := by
      rw [uu_sq hm, mul_one_div]
      exact div_le_div_of_nonneg_left hc.le hn0 hnm
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ uu m ^ 6)
    have e : cst * uu m ^ 8 = cst * uu m ^ 2 * uu m ^ 6 := by ring
    linarith
  exact LPAux.mid hu0 (uu_small hm) (uu_lt_vv hm).le (vv_le_two hm) hT0 hT (eta_pos hm).le he
    hdA hdB hU ha0 ha0' hb0 hb0' ha1 ha1' hb1 hb1' hI0 hI1 hD

#print axioms Release010.TwoThirds.lp_solve

end Release010.TwoThirds
