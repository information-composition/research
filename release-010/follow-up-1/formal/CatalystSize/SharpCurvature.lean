import CatalystSize.SharpGrid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The three-point obstruction on the inflection interval -/

open Set

noncomputable section
namespace Release010.Sharp

abbrev J := Icc (left : ℝ) right

private def e (z : ℝ) := 1-2*z^2
private def d₀ (z : ℝ) := 2*z^4+7*z^2-1
private def u₁ (z : ℝ) := 2*d₀ z/(z^2*(e z)^2)
private def v₁ (z : ℝ) := -2*(z^4-4*z^2+1)/(z*d₀ z)
private def h₁ (z : ℝ) := 2*(1+z^2)*(5*z^2-1)/(z*d₀ z)
private def φ (z : ℝ) := z^4-16*z^2+1
private def χ (z : ℝ) := 5*z^6-3*z^4+15*z^2-1
private def v₂ (z : ℝ) := (1+z^2)*(e z)^3*φ z/(-d₀ z)^3
private def h₂ (z : ℝ) := -(e z)^3*χ z/(-d₀ z)^3

private theorem arc_sq {z : ℝ} (hz : z ∈ J₀) : z^2 ≤ 9/100 := by
  nlinarith [hz.1, hz.2, mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 3/10+z by linarith [hz.1])]

private theorem d₀_le {z : ℝ} (hz : z ∈ J₀) : d₀ z ≤ -(1/3) := by
  have hs := arc_sq hz
  have hp := pow_le_pow_left₀ (sq_nonneg z) hs 2
  unfold d₀
  nlinarith

private theorem inside_denominators {z : ℝ} (hz : z ∈ J₀) :
    0 < z ∧ 0 < e z ∧ d₀ z ≠ 0 := by
  refine ⟨by linarith [hz.1], ?_, ?_⟩
  · unfold e
    linarith [arc_sq hz]
  · exact (lt_of_le_of_lt (d₀_le hz) (by norm_num)).ne

private theorem u_deriv {z : ℝ} (hz : z ∈ J₀) : HasDerivAt u (u₁ z) z := by
  have ⟨hz₀, he, _⟩ := inside_denominators hz
  have ha := hasDerivAt_id z
  have hs := ha.pow 2
  have hN := (ha.const_mul 2).mul (hs.const_add 1)
  have hE := (hs.const_mul 2).const_sub 1
  have hD : D z ≠ 0 := (D_pos hz).ne'
  convert hN.div (hs.mul hE) hD using 1
  simp only [u₁, d₀, e, Pi.pow_apply, Pi.mul_apply, id_eq]
  field_simp [show 1-2*z^2 ≠ 0 from he.ne', hz₀.ne']
  ring

private theorem v_deriv {z : ℝ} (hz : z ∈ J₀) : HasDerivAt v (v₁ z*u₁ z) z := by
  have ⟨hz₀, he, hd₀⟩ := inside_denominators hz
  have hs := (hasDerivAt_id z).pow 2
  have hE := (hs.const_mul 2).const_sub 1
  have hD : D z ≠ 0 := (D_pos hz).ne'
  convert (hs.const_sub 2).div (hs.mul hE) hD using 1
  simp only [v₁, u₁, e, Pi.pow_apply, Pi.mul_apply, id_eq]
  field_simp [show 1-2*z^2 ≠ 0 from he.ne', hz₀.ne', hd₀]
  ring

private theorem h_deriv {z : ℝ} (hz : z ∈ J₀) : HasDerivAt h (h₁ z*u₁ z) z := by
  have ⟨hz₀, he, hd₀⟩ := inside_denominators hz
  have hs := (hasDerivAt_id z).pow 2
  have hE := (hs.const_mul 2).const_sub 1
  have hD : D z ≠ 0 := (D_pos hz).ne'
  convert ((hs.const_add 1).pow 2 |>.const_mul 2).div (hs.mul hE) hD using 1
  simp only [h₁, u₁, e, Pi.pow_apply, Pi.mul_apply, id_eq]
  field_simp [show 1-2*z^2 ≠ 0 from he.ne', hz₀.ne', hd₀]
  ring

private theorem v₁_deriv {z : ℝ} (hz : z ∈ J₀) : HasDerivAt v₁ (v₂ z*u₁ z) z := by
  have ⟨hz₀, he, hd₀⟩ := inside_denominators hz
  have ha := hasDerivAt_id z
  have hD := (((ha.pow 4).const_mul 2).add ((ha.pow 2).const_mul 7)).sub_const 1
  have hN := (((ha.pow 4).sub ((ha.pow 2).const_mul 4)).add_const 1).const_mul (-2)
  convert hN.div (ha.mul hD) (mul_ne_zero hz₀.ne' hd₀) using 1
  simp only [v₂, u₁, e, φ, d₀, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]
  field_simp [show 1-2*z^2 ≠ 0 from he.ne', hz₀.ne', show 2*z^4+7*z^2-1 ≠ 0 from hd₀]
  ring

private theorem h₁_deriv {z : ℝ} (hz : z ∈ J₀) : HasDerivAt h₁ (h₂ z*u₁ z) z := by
  have ⟨hz₀, he, hd₀⟩ := inside_denominators hz
  have ha := hasDerivAt_id z
  have hD := (((ha.pow 4).const_mul 2).add ((ha.pow 2).const_mul 7)).sub_const 1
  have hN := ((ha.pow 2).const_add 1 |>.const_mul 2).mul (((ha.pow 2).const_mul 5).sub_const 1)
  convert hN.div (ha.mul hD) (mul_ne_zero hz₀.ne' hd₀) using 1
  simp only [h₂, u₁, e, χ, d₀, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id_eq]
  field_simp [show 1-2*z^2 ≠ 0 from he.ne', hz₀.ne', show 2*z^4+7*z^2-1 ≠ 0 from hd₀]
  ring

private theorem u₁_le {z : ℝ} (hz : z ∈ J₀) : u₁ z ≤ -1 := by
  have ⟨hz₀, he, _⟩ := inside_denominators hz
  have he' : e z ≤ 1 := by unfold e; linarith [sq_nonneg z]
  have hs : (e z)^2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le he' 2
  have hh := mul_le_mul (arc_sq hz) hs (sq_nonneg _) (by norm_num)
  apply (div_le_iff₀ (show 0 < z^2*(e z)^2 by positivity)).mpr
  linarith [d₀_le hz]

private theorem control_gap {a b : ℝ} (ha : a ∈ J₀) (hb : b ∈ J₀) (hab : a < b) :
    b-a ≤ u a-u b := by
  have hin : Icc a b ⊆ J₀ := Icc_subset_Icc ha.1 hb.2
  obtain ⟨c,hc,hm⟩ := exists_hasDerivAt_eq_slope u u₁ hab
    (fun z hz => (u_deriv (hin hz)).continuousAt.continuousWithinAt)
    (fun z hz => u_deriv (hin (Ioo_subset_Icc_self hz)))
  have hh := (div_le_iff₀ (sub_pos.mpr hab)).mp (hm ▸ u₁_le (hin (Ioo_subset_Icc_self hc)))
  linarith

private def vNum (z : ℝ) := (1+z^2)*(e z)^3*φ z
private def hNum (z : ℝ) := -(e z)^3*χ z
private def vNum' (z : ℝ) :=
  2*z*(e z)^3*φ z + (1+z^2)*(3*(e z)^2*(-4*z))*φ z +
    (1+z^2)*(e z)^3*(4*z^3-32*z)
private def hNum' (z : ℝ) :=
  -(3*(e z)^2*(-4*z))*χ z - (e z)^3*(30*z^5-12*z^3+30*z)
private def denom' (z : ℝ) := -(8*z^3+14*z)

private theorem vNum_deriv (z : ℝ) : HasDerivAt vNum (vNum' z) z := by
  have hi := hasDerivAt_id z
  have he := ((hi.pow 2).const_mul 2).const_sub 1
  have hp := (((hi.pow 4).sub ((hi.pow 2).const_mul 16)).add_const 1)
  convert (((hi.pow 2).const_add 1).mul (he.pow 3)).mul hp using 1
  simp [vNum', e, φ, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  ring

private theorem hNum_deriv (z : ℝ) : HasDerivAt hNum (hNum' z) z := by
  have hi := hasDerivAt_id z
  have he := ((hi.pow 2).const_mul 2).const_sub 1
  have hp := ((((hi.pow 6).const_mul 5).sub ((hi.pow 4).const_mul 3)).add
    ((hi.pow 2).const_mul 15)).sub_const 1
  convert ((he.pow 3).neg).mul hp using 1
  simp [hNum', e, χ, Pi.pow_apply, Pi.sub_apply]
  ring

private theorem denom_deriv (z : ℝ) :
    HasDerivAt (fun x => -d₀ x) (denom' z) z := by
  have hi := hasDerivAt_id z
  convert ((((hi.pow 4).const_mul 2).add ((hi.pow 2).const_mul 7)).sub_const 1).neg using 1
  simp [denom']
  ring

private theorem numerator_bounds {z : ℝ} (hz : z ∈ J₀) :
    |vNum z| ≤ 6 ∧ |hNum z| ≤ 6 ∧ |vNum' z| ≤ 46 ∧ |hNum' z| ≤ 46 ∧ |denom' z| ≤ 5 := by
  have hnon : 0 ≤ z := by linarith [hz.1]
  have hp (n : ℕ) : 0 ≤ z^n ∧ z^n ≤ (3/10)^n :=
    ⟨by positivity, pow_le_pow_left₀ hnon hz.2 n⟩
  have hp2 := hp 2
  have hp3 := hp 3
  have hp4 := hp 4
  have hp5 := hp 5
  have hp6 := hp 6
  have hp7 := hp 7
  have hp8 := hp 8
  have hp9 := hp 9
  have hp10 := hp 10
  have hp11 := hp 11
  have hp12 := hp 12
  simp only [abs_le]
  constructor
  · unfold vNum e φ
    constructor <;> ring_nf at * <;>
      linarith [hp2.1, hp2.2, hp4.1, hp4.2, hp6.1, hp6.2, hp8.1, hp8.2,
        hp10.1, hp10.2, hp12.1, hp12.2]
  constructor
  · unfold hNum e χ
    constructor <;> ring_nf at * <;>
      linarith [hp2.1, hp2.2, hp4.1, hp4.2, hp6.1, hp6.2, hp8.1, hp8.2,
        hp10.1, hp10.2, hp12.1, hp12.2]
  constructor
  · unfold vNum' e φ
    constructor <;> ring_nf at * <;>
      linarith [hnon, hz.2, hp3.1, hp3.2, hp5.1, hp5.2, hp7.1, hp7.2,
        hp9.1, hp9.2, hp11.1, hp11.2]
  constructor
  · unfold hNum' e χ
    constructor <;> ring_nf at * <;>
      linarith [hnon, hz.2, hp3.1, hp3.2, hp5.1, hp5.2, hp7.1, hp7.2,
        hp9.1, hp9.2, hp11.1, hp11.2]
  · unfold denom'
    constructor <;> linarith [hnon, hz.2, hp3.1, hp3.2]

private theorem curvature_deriv_bound {f : ℝ → ℝ} {z a b : ℝ} (hz : z ∈ J₀)
    (hf : HasDerivAt f b z) (ha : f z = a)
    (haval : |a| ≤ 6) (hb : |b| ≤ 46) :
    ∃ r : ℝ, HasDerivAt (fun w => f w/(-d₀ w)^3) r z ∧ |r| ≤ 10000 := by
  let q := -d₀ z
  let k := denom' z
  have hq : 1/3 ≤ q := by dsimp [q]; linarith [d₀_le hz]
  have hq' : 0 < q := by linarith
  have hk : |k| ≤ 5 := (numerator_bounds hz).2.2.2.2
  refine ⟨b/q^3-3*a*k/q^4, ?_, ?_⟩
  · convert hf.div ((denom_deriv z).pow 3) (pow_ne_zero _ hq'.ne') using 1
    rw [ha]
    change b/q^3-3*a*k/q^4 = (b*q^3-a*(3*q^(3-1)*k))/(q^3)^2
    field_simp
    ring
  · have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) hq 3
    have h₄ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) hq 4
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left haval (by norm_num : (0 : ℝ) ≤ 3))
      hk (abs_nonneg _) (by norm_num)
    have hL := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 46) hb
      (by norm_num : (0 : ℝ) < (1/3)^3) h₃
    have hR := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 3*6*5) ht
      (by norm_num : (0 : ℝ) < (1/3)^4) h₄
    have hh := abs_sub_le (b/q^3) 0 (3*a*k/q^4)
    simp only [sub_zero, zero_sub, abs_neg, abs_div, abs_mul] at hh
    rw [abs_of_pos (pow_pos hq' 3), abs_of_pos (pow_pos hq' 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hh
    exact hh.trans (by linarith)

/-- The derivatives of both curvature functions have absolute value at most
ten thousand throughout the full rational interval used for the witness. -/
theorem curvature_derivatives {z : ℝ} (hz : z ∈ J₀) :
    |deriv v₂ z| ≤ 10000 ∧ |deriv h₂ z| ≤ 10000 := by
  obtain ⟨hV,hH,hV',hH',_⟩ := numerator_bounds hz
  obtain ⟨r,hr,hb⟩ := curvature_deriv_bound hz (vNum_deriv z) rfl hV hV'
  obtain ⟨s,hs,hc⟩ := curvature_deriv_bound hz (hNum_deriv z) rfl hH hH'
  exact ⟨(show HasDerivAt v₂ r z from hr).deriv.symm ▸ hb,
    (show HasDerivAt h₂ s z from hs).deriv.symm ▸ hc⟩

/-- The curvature of the rare-input coordinate changes sign in the prescribed
rational bracket. -/
theorem inflection_bracket : 0 < φ (left : ℝ) ∧ φ (right : ℝ) < 0 := by
  norm_num [φ, left, right]

private theorem curvature_gap {f : ℝ → ℝ} {z : ℝ} (hz : z ∈ J)
    (hderiv : ∀ w ∈ J₀, HasDerivAt f (deriv f w) w)
    (hbound : ∀ w ∈ J₀, |deriv f w| ≤ 10000) :
    |f z-f left| ≤ (10000 : ℝ)/2^60 := by
  rcases eq_or_lt_of_le hz.1 with he | hlt
  · rw [← he, sub_self, abs_zero]
    positivity
  · have hJ : Icc (left : ℝ) z ⊆ J₀ :=
      (Icc_subset_Icc_right hz.2).trans interval_subset
    obtain ⟨w,hw,heq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun t ht => (hderiv t (hJ ht)).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (hJ (Ioo_subset_Icc_self ht)))
    have hb := hbound w (hJ (Ioo_subset_Icc_self hw))
    have hpos : 0 < z-left := sub_pos.mpr hlt
    rw [heq, abs_div, abs_of_pos hpos] at hb
    have hwidth : (right : ℝ)-left = 1/2^60 := by norm_num [left, right]
    exact ((div_le_iff₀ hpos).mp hb).trans (by linarith [hz.2])

private theorem v₂_bound {z : ℝ} (hz : z ∈ J) : |v₂ z| ≤ κ*η/(2*(M : ℝ)^2) := by
  have hg := curvature_gap hz (f := v₂) (fun w hw => by
    obtain ⟨r,hr,_⟩ := curvature_deriv_bound hw (vNum_deriv w) rfl
      (numerator_bounds hw).1 (numerator_bounds hw).2.2.1
    change HasDerivAt v₂ r w at hr
    rw [hr.deriv]
    exact hr) (fun w hw => (curvature_derivatives hw).1)
  have hl : |v₂ (left : ℝ)| ≤ (1 : ℝ)/2^40 := by
    norm_num [v₂, e, φ, d₀, left, abs_le]
  have hh := abs_add_le (v₂ z-v₂ left) (v₂ left)
  rw [sub_add_cancel] at hh
  norm_num [κ, η, M] at hg hl ⊢
  linarith

private theorem h₂_bound {z : ℝ} (hz : z ∈ J) : 2*η ≤ h₂ z := by
  have hg := curvature_gap hz (f := h₂) (fun w hw => by
    obtain ⟨r,hr,_⟩ := curvature_deriv_bound hw (hNum_deriv w) rfl
      (numerator_bounds hw).2.1 (numerator_bounds hw).2.2.2.1
    change HasDerivAt h₂ r w at hr
    rw [hr.deriv]
    exact hr) (fun w hw => (curvature_derivatives hw).2)
  have hl : (1 : ℝ)/4 ≤ h₂ (left : ℝ) := by
    norm_num [h₂, e, χ, d₀, left]
  norm_num [η] at hg ⊢
  linarith [(abs_le.mp hg).1]

/-- The normalized second derivative is twice the quadratic interpolant's
leading coefficient at an interior point. This works directly in the curve
parameter, using Rolle's theorem twice. -/
private theorem three_point_mvt {u u₁ f f₁ f₂ : ℝ → ℝ} {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (hu : u x > u y) (hu' : u y > u z)
    (hdu : ∀ s ∈ Icc x z, HasDerivAt u (u₁ s) s)
    (hunz : ∀ s ∈ Icc x z, u₁ s ≠ 0)
    (hdf : ∀ s ∈ Icc x z, HasDerivAt f (f₁ s*u₁ s) s)
    (hdf₁ : ∀ s ∈ Icc x z, HasDerivAt f₁ (f₂ s*u₁ s) s) :
    ∃ s ∈ Ioo x z, f₂ s =
      2*(((f z-f y)/(u z-u y)-(f y-f x)/(u y-u x))/(u z-u x)) := by
  let L := (f y-f x)/(u y-u x)
  let Q := ((f z-f y)/(u z-u y)-L)/(u z-u x)
  let g (s : ℝ) := f s - (f x + L*(u s-u x) + Q*(u s-u x)*(u s-u y))
  let g₁ (s : ℝ) := f₁ s - (L + Q*(2*u s-u x-u y))
  have h₁ (s) (hs : s ∈ Icc x z) : HasDerivAt g (g₁ s*u₁ s) s := by
    let h := hdu s hs
    have hlin := ((h.sub_const (u x)).const_mul L).const_add (f x)
    have hquad := ((h.sub_const (u x)).const_mul Q).mul (h.sub_const (u y))
    convert (hdf s hs).sub (hlin.add hquad) using 1
    simp [g₁]
    ring
  have h₂ (s) (hs : s ∈ Icc x z) : HasDerivAt g₁ ((f₂ s-2*Q)*u₁ s) s := by
    have h := ((hdu s hs).const_mul 2 |>.sub_const (u x) |>.sub_const (u y) |>.const_mul Q).const_add L
    convert (hdf₁ s hs).sub h using 1
    ring
  have hcont : ContinuousOn g (Icc x z) := fun s hs => (h₁ s hs).continuousAt.continuousWithinAt
  have hcont₁ : ContinuousOn g₁ (Icc x z) := fun s hs => (h₂ s hs).continuousAt.continuousWithinAt
  have huxy := (sub_neg.mpr hu).ne
  have huyz := (sub_neg.mpr hu').ne
  have huxz := (sub_neg.mpr (hu'.trans hu)).ne
  have hx : g x = 0 := by simp [g]
  have hy : g y = 0 := by
    simp [g, L, huxy]
  have hz : g z = 0 := by
    dsimp [g, L, Q]
    field_simp
    ring
  obtain ⟨p,hp,hP⟩ := exists_hasDerivAt_eq_slope g (fun s => g₁ s*u₁ s) hxy
    (hcont.mono (Icc_subset_Icc_right hyz.le))
    (fun s hs => h₁ s ⟨hs.1.le, hs.2.le.trans hyz.le⟩)
  obtain ⟨q,hq,hQ⟩ := exists_hasDerivAt_eq_slope g (fun s => g₁ s*u₁ s) hyz
    (hcont.mono (Icc_subset_Icc_left hxy.le))
    (fun s hs => h₁ s ⟨hxy.le.trans hs.1.le, hs.2.le⟩)
  have hp₁ : g₁ p = 0 := by
    simp only [hx, hy, sub_self, zero_div] at hP
    exact (mul_eq_zero.mp hP).resolve_right (hunz p ⟨hp.1.le, hp.2.le.trans hyz.le⟩)
  have hq₁ : g₁ q = 0 := by
    simp only [hy, hz, sub_self, zero_div] at hQ
    exact (mul_eq_zero.mp hQ).resolve_right (hunz q ⟨hxy.le.trans hq.1.le, hq.2.le⟩)
  obtain ⟨s,hs,hS⟩ := exists_hasDerivAt_eq_slope g₁ (fun s => (f₂ s-2*Q)*u₁ s) (hp.2.trans hq.1)
    (hcont₁.mono (Icc_subset_Icc hp.1.le hq.2.le))
    (fun t ht => h₂ t ⟨hp.1.le.trans ht.1.le, ht.2.le.trans hq.2.le⟩)
  have hs' : s ∈ Ioo x z := ⟨hp.1.trans hs.1, hs.2.trans hq.2⟩
  simp only [hp₁, hq₁, sub_self, zero_div] at hS
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hS).resolve_right (hunz s (Ioo_subset_Icc_self hs')))
  exact ⟨s,hs', by simpa [Q, L] using hh⟩

private theorem divided_upper {u f : ℝ → ℝ} {x y z Δ E : ℝ}
    (hΔ : 0 < Δ) (hxy : Δ ≤ u x-u y) (hyz : Δ ≤ u y-u z)
    (hx : |f x| ≤ E) (hy : |f y| ≤ E) (hz : |f z| ≤ E) :
    |((f z-f y)/(u z-u y)-(f y-f x)/(u y-u x))/(u z-u x)| ≤ 3*E/Δ^2 := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hx
  have hsec {a b : ℝ} (hab : Δ ≤ u a-u b) (ha : |f a| ≤ E) (hb : |f b| ≤ E) :
      |(f b-f a)/(u b-u a)| ≤ 2*E/Δ := by
    have hh := abs_sub_le (f b) 0 (f a)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    rw [abs_div, abs_of_neg (by linarith : u b-u a < 0)]
    exact div_le_div₀ (by positivity) (hh.trans (by linarith)) hΔ (by linarith)
  have habs := abs_sub_le ((f z-f y)/(u z-u y)) 0 ((f y-f x)/(u y-u x))
  simp only [sub_zero, zero_sub, abs_neg] at habs
  rw [abs_div, abs_of_neg (by linarith : u z-u x < 0)]
  have hbnd := habs.trans (add_le_add (hsec hyz hy hz) (hsec hxy hx hy))
  have hfour : 2*E/Δ + 2*E/Δ = 4*E/Δ := by ring
  rw [hfour] at hbnd
  calc
    _ ≤ (4*E/Δ)/(2*Δ) :=
      div_le_div₀ (by positivity) hbnd (by positivity) (by linarith)
    _ = 2*E/Δ^2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem node_gap {m : ℕ} (hm : 1 ≤ m) {i j : Grid m} (hij : i < j) :
    (width : ℝ)/(10*(m : ℝ)) ≤ (node m j : ℝ)-(node m i : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hij' : (i.val : ℝ)+1 ≤ j.val := by
    exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have hw : (0 : ℝ) < width := by norm_num [width, left, right]
  have hc (i : Grid m) :
      (node m i : ℝ) = left + ((i.val : ℝ)+1)*width/(8*(m : ℝ)+2) := by
    norm_num [node, width, left, right]
  have hfact := mul_le_mul_of_nonneg_right (show 1 ≤ (j.val : ℝ)-i.val by linarith) hw.le
  calc
    _ ≤ (width : ℝ)/(8*(m : ℝ)+2) :=
      div_le_div_of_nonneg_left hw.le (by positivity) (by linarith)
    _ ≤ ((j.val : ℝ)-i.val)*width/(8*(m : ℝ)+2) :=
      div_le_div_of_nonneg_right (by simpa only [one_mul] using hfact) (by positivity)
    _ = _ := by rw [hc, hc]; ring

private theorem error_scale {m : ℕ} (hm : 1 ≤ m) :
    let Δ : ℝ := width/(10*(m : ℝ))
    let K : ℝ := κ*(tuning m : ℝ)^2
    3*((α : ℝ)/(m : ℝ)^4/K)/Δ^2 = (η : ℝ)/4 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  dsimp only
  norm_num [α, κ, d, η, width, left, right, tuning]
  field_simp
  ring

/-- No three nodes are within the target tolerance of an affine response
whose rare-input slope satisfies the bound from the two positive row pairs. -/
theorem inflectionSeparation : InflectionSeparation := by
  intro m hm S hS a b c hc
  by_contra! hbad
  let k (i : Fin 3) : Grid m := S.orderEmbOfFin rfl (Fin.castLE hS i)
  have hk (i : Fin 3) : k i ∈ S := S.orderEmbOfFin_mem rfl _
  have hmono : StrictMono k := fun _ _ hij =>
    (S.orderEmbOfFin rfl).strictMono (show Fin.castLE hS _ < Fin.castLE hS _ from hij)
  let x : ℝ := node m (k 0)
  let y : ℝ := node m (k 1)
  let z : ℝ := node m (k 2)
  have hxy : x < y := (node_strictMono m) (hmono (by decide : (0 : Fin 3) < 1))
  have hyz : y < z := (node_strictMono m) (hmono (by decide : (1 : Fin 3) < 2))
  have hmem : Icc x z ⊆ J := Icc_subset_Icc (node_mem m (k 0)).1 (node_mem m (k 2)).2
  let Δ : ℝ := width/(10*(m : ℝ))
  have hΔ : 0 < Δ := by dsimp [Δ]; norm_num [width, left, right]; positivity
  have hxy' : Δ ≤ u x-u y :=
    (node_gap hm (hmono (by decide : (0 : Fin 3) < 1))).trans
      (control_gap (node_in_arc m _) (node_in_arc m _) hxy)
  have hyz' : Δ ≤ u y-u z :=
    (node_gap hm (hmono (by decide : (1 : Fin 3) < 2))).trans
      (control_gap (node_in_arc m _) (node_in_arc m _) hyz)
  let K : ℝ := κ*(tuning m : ℝ)^2
  have hK : 0 < K := by dsimp [K, κ]; positivity [tuning_pos hm]
  let E := (α : ℝ)/(m : ℝ)^4/K
  let f (s : ℝ) := h s - ((a-1/2)/K+(b/K)*u s+(c/K)*v s)
  let f₁ (s : ℝ) := h₁ s-b/K-(c/K)*v₁ s
  let f₂ (s : ℝ) := h₂ s-(c/K)*v₂ s
  have herr (i : Fin 3) : |f (node m (k i))| ≤ E := by
    have h := hbad (k i) (hk i)
    rw [grid_cast_output] at h
    have hq : output (tuning m : ℝ) (node m (k i) : ℝ) 0 = 1/2+K*Sharp.h (node m (k i) : ℝ) := by
      simp [output, Ternary.sign, K]
    rw [hq] at h
    apply (le_div_iff₀ hK).mpr
    rw [← abs_of_pos hK, ← abs_mul]
    have he : f (node m (k i)) * K =
        -(a+b*u (node m (k i) : ℝ)+c*v (node m (k i) : ℝ)-
          (1/2+K*Sharp.h (node m (k i) : ℝ))) := by
      dsimp only [f]
      field_simp
      ring
    rw [he, abs_neg]
    exact h
  have hdf (s) (hs : s ∈ Icc x z) : HasDerivAt f (f₁ s*u₁ s) s := by
    have hsJ := interval_subset (hmem hs)
    convert (h_deriv hsJ).sub (((u_deriv hsJ).const_mul (b/K) |>.const_add ((a-1/2)/K)).add
      ((v_deriv hsJ).const_mul (c/K))) using 1
    simp [f₁]
    ring
  have hdf₁ (s) (hs : s ∈ Icc x z) : HasDerivAt f₁ (f₂ s*u₁ s) s := by
    have hsJ := interval_subset (hmem hs)
    convert ((h₁_deriv hsJ).sub_const (b/K)).sub ((v₁_deriv hsJ).const_mul (c/K)) using 1
    simp [f₂]
    ring
  obtain ⟨s,hs,heq⟩ := three_point_mvt hxy hyz (by linarith) (by linarith)
    (fun s hs => u_deriv (interval_subset (hmem hs)))
    (fun s hs => (lt_of_le_of_lt (u₁_le (interval_subset (hmem hs))) (by norm_num)).ne)
    hdf hdf₁
  have hsec := divided_upper hΔ hxy' hyz' (herr 0) (herr 1) (herr 2)
  have hscale : 3*E/Δ^2 = (η : ℝ)/4 := error_scale hm
  rw [hscale] at hsec
  have hcs : |c/K| ≤ 2*(M : ℝ)^2/κ := by
    rw [abs_div, abs_of_pos hK]
    refine (div_le_div_of_nonneg_right hc hK.le).trans_eq ?_
    dsimp [K]
    field_simp [show (κ : ℝ) ≠ 0 by norm_num [κ], (tuning_pos hm).ne']
  have hsJ := hmem (Ioo_subset_Icc_self hs)
  have hvh : |c/K*v₂ s| ≤ (η : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ (2*(M : ℝ)^2/κ)*(κ*η/(2*(M : ℝ)^2)) :=
        mul_le_mul hcs (v₂_bound hsJ) (abs_nonneg _) (by norm_num [κ, M])
      _ = _ := by norm_num [κ, η, M]
  have hf : (η : ℝ) ≤ f₂ s := by
    dsimp [f₂]
    linarith [h₂_bound hsJ, (abs_le.mp hvh).2]
  have hh := (abs_le.mp hsec).2
  norm_num [η] at heq hh hf
  linarith

#print axioms curvature_derivatives
#print axioms inflection_bracket
#print axioms inflectionSeparation

end Release010.Sharp
