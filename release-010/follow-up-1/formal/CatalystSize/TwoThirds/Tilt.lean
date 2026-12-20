import Mathlib

/-! # The tilt estimate (3.5) for nonnegative matrix families

For a finite family `N i` of entrywise nonnegative matrices with real tilt exponents `a i`,
write `N(t) = ∑ i, exp(t a i) N i`. Suppose `N(0)` and `N(±t₀)` have positive subinvariant
vectors with factors `1` and `1 + σ`. Then every eigenvalue `μ` of `N(iφ)` with
`|φ| ≤ t₀` and `Re μ ≥ 1/2` satisfies `|Im μ| ≤ 1000 n (1 - Re μ + |φ| σ / t₀)`,
where `n` is the dimension. -/

noncomputable section
namespace Release010.TwoThirds

namespace TiltAux

open Real

/-- `min (t^2) |t|`. -/
def mfun (t : ℝ) : ℝ := min (t ^ 2) |t|

lemma mfun_le_exp (t : ℝ) : mfun t ≤ 4 * (Real.exp t - 1 - t) := by
  unfold mfun
  by_cases ht : -2 ≤ t
  · have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h3 : (1 + t / 2) ^ 2 ≤ Real.exp (t / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    calc min (t ^ 2) |t| ≤ t ^ 2 := min_le_left _ _
      _ ≤ _ := by nlinarith
  · push_neg at ht
    have := Real.exp_pos t
    calc min (t ^ 2) |t| ≤ |t| := min_le_right _ _
      _ = -t := abs_of_neg (by linarith)
      _ ≤ _ := by linarith

lemma one_sub_cos_le_mfun (s : ℝ) : 1 - Real.cos s ≤ mfun s := by
  unfold mfun
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  refine le_min (by nlinarith [sq_nonneg s]) ?_
  have hs : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  by_cases h : |s| ≤ 2
  · nlinarith [abs_nonneg s]
  · push_neg at h
    linarith [Real.neg_one_le_cos s]

lemma abs_sin_sub_le_mfun (s : ℝ) : |Real.sin s - s| ≤ 2 * mfun s := by
  unfold mfun
  have hA : |Real.sin s - s| ≤ 2 * |s| := by
    calc |Real.sin s - s| ≤ |Real.sin s| + |s| := abs_sub _ _
      _ ≤ |s| + |s| := by linarith [Real.abs_sin_le_abs (x := s)]
      _ = 2 * |s| := by ring
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min ?_ hA
  have hs : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  by_cases h : |s| ≤ 1
  · have hb := Real.sin_bound h
    have h3 : |s| ^ 3 ≤ |s| ^ 2 := by
      have := abs_nonneg s
      nlinarith [pow_le_pow_left₀ this h 2]
    have h4 : |s| ^ 4 ≤ |s| ^ 2 := by
      have := abs_nonneg s
      nlinarith [pow_le_pow_left₀ this h 2]
    have : |Real.sin s - s| ≤ |s| ^ 3 / 6 + |s| ^ 4 * (5 / 96) := by
      have e : Real.sin s - s = (Real.sin s - (s - s ^ 3 / 6)) + (- (s ^ 3 / 6)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_pow]
      norm_num
      linarith
    nlinarith
  · push_neg at h
    nlinarith [abs_nonneg s]

lemma mfun_scale {ψ : ℝ} (hψ : |ψ| ≤ 1) (t : ℝ) : mfun (ψ * t) ≤ |ψ| * mfun t := by
  unfold mfun
  rw [mul_min_of_nonneg _ _ (abs_nonneg ψ)]
  apply min_le_min
  · have : ψ ^ 2 ≤ |ψ| := by
      rw [← sq_abs]; nlinarith [abs_nonneg ψ]
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right this (sq_nonneg t)
  · rw [abs_mul]

lemma one_sub_cos_ge {x : ℝ} (hx : |x| ≤ π) : x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have : x ^ 2 / 5 ≤ 2 / π ^ 2 * x ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : π ^ 2 ≤ 10 := by nlinarith
    nlinarith [sq_nonneg x]
  linarith

lemma sin_sq_le (x : ℝ) : Real.sin x ^ 2 ≤ 2 * (1 - Real.cos x) := by
  nlinarith [Real.sin_sq_add_cos_sq x, Real.cos_le_one x, Real.neg_one_le_cos x]

lemma chord (X Y : ℝ) : 1 - Real.cos (X - Y) ≤ 2 * (1 - Real.cos X) + 2 * (1 - Real.cos Y) := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos X - 1 + Real.cos Y - 1), sq_nonneg (Real.sin X + Real.sin Y),
    Real.sin_sq_add_cos_sq X, Real.sin_sq_add_cos_sq Y]

lemma sin_sub_approx (X Y : ℝ) :
    |Real.sin (X - Y) - (Real.sin X - Real.sin Y)| ≤ (1 - Real.cos X) + (1 - Real.cos Y) := by
  rw [Real.sin_sub]
  have e : Real.sin X * Real.cos Y - Real.cos X * Real.sin Y - (Real.sin X - Real.sin Y)
      = Real.sin X * (Real.cos Y - 1) + Real.sin Y * (1 - Real.cos X) := by ring
  rw [e]
  have h1 : |Real.sin X * (Real.cos Y - 1)| ≤ 1 - Real.cos Y := by
    rw [abs_mul, abs_of_nonpos (a := Real.cos Y - 1) (by linarith [Real.cos_le_one Y])]
    have := Real.abs_sin_le_one X
    nlinarith [Real.cos_le_one Y, abs_nonneg (Real.sin X)]
  have h2 : |Real.sin Y * (1 - Real.cos X)| ≤ 1 - Real.cos X := by
    rw [abs_mul, abs_of_nonneg (a := 1 - Real.cos X) (by linarith [Real.cos_le_one X])]
    have := Real.abs_sin_le_one Y
    nlinarith [Real.cos_le_one X, abs_nonneg (Real.sin Y)]
  linarith [abs_add_le (Real.sin X * (Real.cos Y - 1)) (Real.sin Y * (1 - Real.cos X))]

/-- Per-cycle inequality. -/
lemma cycle_bound {α : Type*} (s : Finset α) (Δ : α → ℝ) (h : ∑ j ∈ s, Δ j = 0) :
    |∑ j ∈ s, Real.sin (Δ j)| ≤ 10 * s.card * ∑ j ∈ s, (1 - Real.cos (Δ j)) := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  set r : α → ℝ := fun j => toIocMod Real.two_pi_pos (-π) (Δ j) with hr
  set m : α → ℤ := fun j => toIocDiv Real.two_pi_pos (-π) (Δ j) with hm
  have hrΔ : ∀ j, r j = Δ j - (m j : ℝ) * (2 * π) := by
    intro j; simp only [hr, hm]; rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
  have hsin : ∀ j, Real.sin (r j) = Real.sin (Δ j) := by
    intro j; rw [hrΔ, Real.sin_sub_int_mul_two_pi]
  have hcos : ∀ j, Real.cos (r j) = Real.cos (Δ j) := by
    intro j; rw [hrΔ, Real.cos_sub_int_mul_two_pi]
  have hrI : ∀ j, |r j| ≤ π := by
    intro j
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) (Δ j)
    rw [abs_le]; constructor <;> [linarith [this.1]; linarith [this.2]]
  simp_rw [← hsin, ← hcos]
  have hT0 : 0 ≤ ∑ j ∈ s, (1 - Real.cos (r j)) :=
    Finset.sum_nonneg (fun j _ => by linarith [Real.cos_le_one (r j)])
  have hsum : ∑ j ∈ s, r j = -((∑ j ∈ s, m j : ℤ) : ℝ) * (2 * π) := by
    simp_rw [hrΔ]; rw [Finset.sum_sub_distrib, h, ← Finset.sum_mul]; push_cast; ring
  by_cases hM : (∑ j ∈ s, m j : ℤ) = 0
  · rw [hM] at hsum
    simp at hsum
    have e : ∑ j ∈ s, Real.sin (r j) = ∑ j ∈ s, (Real.sin (r j) - r j) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero]
    rw [e]
    calc |∑ j ∈ s, (Real.sin (r j) - r j)| ≤ ∑ j ∈ s, |Real.sin (r j) - r j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, 10 * (1 - Real.cos (r j)) := by
          apply Finset.sum_le_sum; intro j _
          have h1 := abs_sin_sub_le_mfun (r j)
          have h2 : mfun (r j) ≤ r j ^ 2 := min_le_left _ _
          have h3 := one_sub_cos_ge (hrI j)
          linarith
      _ = 10 * ∑ j ∈ s, (1 - Real.cos (r j)) := by rw [Finset.mul_sum]
      _ ≤ 10 * s.card * ∑ j ∈ s, (1 - Real.cos (r j)) := by nlinarith
  · have hM1 : (1 : ℝ) ≤ |((∑ j ∈ s, m j : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hM
    have hp := Real.pi_gt_three
    have habs : 2 * π ≤ |∑ j ∈ s, r j| := by
      rw [hsum, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
      nlinarith
    have hCS := sq_sum_le_card_mul_sum_sq (s := s) (f := r)
    have hsq : (2 * π) ^ 2 ≤ (∑ j ∈ s, r j) ^ 2 := by
      rw [← sq_abs (∑ j ∈ s, r j)]; exact pow_le_pow_left₀ (by positivity) habs 2
    have hT : ∑ j ∈ s, r j ^ 2 / 5 ≤ ∑ j ∈ s, (1 - Real.cos (r j)) :=
      Finset.sum_le_sum (fun j _ => one_sub_cos_ge (hrI j))
    rw [← Finset.sum_div] at hT
    set T := ∑ j ∈ s, (1 - Real.cos (r j))
    have hLT : 7 ≤ (s.card : ℝ) * T := by nlinarith
    have hCS2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => Real.sin (r j))
    have hS2 : ∑ j ∈ s, Real.sin (r j) ^ 2 ≤ 2 * T := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => sin_sq_le (r j))
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun a b => abs_le.mpr ⟨a, b⟩)
    nlinarith

lemma exists_stationary {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : V → V → ℝ) (hP : ∀ j k, 0 ≤ P j k) (hrow : ∀ j, ∑ k, P j k = 1) :
    ∃ ν : V → ℝ, (∀ j, 0 ≤ ν j) ∧ ∑ j, ν j = 1 ∧ ∀ k, ∑ j, ν j * P j k = ν k := by
  set M : Matrix V V ℝ := Matrix.of P - 1 with hM
  have hdet : M.det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => by simpa using congrFun h (Classical.arbitrary V), ?_⟩
    ext j
    simp [hM, Matrix.mulVec, dotProduct, hrow, Matrix.one_apply]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hv' : ∀ k, ∑ j, v j * P j k = v k := by
    intro k
    have := congrFun hv k
    simp [hM, Matrix.vecMul, dotProduct, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib] at this
    linarith
  set u : V → ℝ := fun j => |v j| with hu
  have hge : ∀ k, u k ≤ ∑ j, u j * P j k := by
    intro k
    simp only [hu]
    rw [← hv' k]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hP j k)]
  have htot : ∑ k, (∑ j, u j * P j k - u k) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one, sub_self]
  have heq : ∀ k, ∑ j, u j * P j k = u k := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hge k))).mp htot k
      (Finset.mem_univ _)
    linarith
  have hupos : 0 < ∑ j, u j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    exact lt_of_lt_of_le (abs_pos.mpr hj)
      (Finset.single_le_sum (f := u) (fun i _ => abs_nonneg (v i)) (Finset.mem_univ j))
  refine ⟨fun j => u j / ∑ i, u i, fun j => div_nonneg (abs_nonneg _) hupos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hupos.ne']
  · intro k
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, heq]

/-- Circulation lemma. -/
lemma circulation_bound {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hW : ∀ j k, 0 ≤ W j k) (hcirc : ∀ j, ∑ k, W j k = ∑ k, W k j)
    (ζ : V → ℝ) :
    |∑ j, ∑ k, W j k * Real.sin (ζ k - ζ j)| ≤
      10 * Fintype.card V * ∑ j, ∑ k, W j k * (1 - Real.cos (ζ k - ζ j)) := by
  classical
  suffices H : ∀ m : ℕ, ∀ W : V → V → ℝ, (∀ j k, 0 ≤ W j k) → (∀ j, ∑ k, W j k = ∑ k, W k j) →
      (Finset.univ.filter (fun p : V × V => 0 < W p.1 p.2)).card = m →
      |∑ j, ∑ k, W j k * Real.sin (ζ k - ζ j)| ≤
        10 * Fintype.card V * ∑ j, ∑ k, W j k * (1 - Real.cos (ζ k - ζ j)) from
    H _ W hW hcirc rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro W hW hcirc hm
  by_cases hz : ∀ j k, W j k = 0
  · simp [hz]
  push_neg at hz
  obtain ⟨j0, k0, hjk0⟩ := hz
  have hpos0 : 0 < W j0 k0 := lt_of_le_of_ne (hW _ _) (Ne.symm hjk0)
  -- successor function
  let s : V → V := fun v => if h : ∃ k, 0 < W v k then h.choose else v
  have hs : ∀ v, (∃ k, 0 < W v k) → 0 < W v (s v) := by
    intro v h; simp only [s, dif_pos h]; exact h.choose_spec
  have hclos : ∀ v, (∃ k, 0 < W v k) → ∃ k, 0 < W (s v) k := by
    intro v h
    have h1 : 0 < ∑ j, W j (s v) :=
      lt_of_lt_of_le (hs v h) (Finset.single_le_sum (f := fun j => W j (s v))
        (fun j _ => hW _ _) (Finset.mem_univ v))
    rw [← hcirc] at h1
    by_contra hc
    push_neg at hc
    have : ∑ k, W (s v) k ≤ 0 := Finset.sum_nonpos (fun k _ => hc k)
    linarith
  have hiter : ∀ r : ℕ, ∃ k, 0 < W (s^[r] j0) k := by
    intro r
    induction r with
    | zero => exact ⟨k0, hpos0⟩
    | succ r ih => rw [Function.iterate_succ_apply']; exact hclos _ ih
  obtain ⟨a, b, hab, habeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (Fintype.card V + 1) => s^[r.val] j0) (by simp)
  -- get a periodic point
  obtain ⟨u, p, hp, hup, hTu⟩ : ∃ u : V, ∃ p : ℕ, 0 < p ∧ s^[p] u = u ∧
      ∀ r, ∃ k, 0 < W (s^[r] u) k := by
    have key : ∀ a b : ℕ, a < b → s^[a] j0 = s^[b] j0 → ∃ u : V, ∃ p : ℕ, 0 < p ∧ s^[p] u = u ∧
        ∀ r, ∃ k, 0 < W (s^[r] u) k := by
      intro a b hlt heq
      refine ⟨s^[a] j0, b - a, by omega, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
      · intro r; rw [← Function.iterate_add_apply]; exact hiter _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact key _ _ h habeq
    · exact key _ _ h habeq.symm
  -- orbit
  set O : Finset V := Finset.univ.filter (fun v => ∃ r, s^[r] u = v) with hO
  have huO : u ∈ O := by simp [hO]; exact ⟨0, rfl⟩
  have hmaps : Set.MapsTo s (O : Set V) (O : Set V) := by
    intro v hv
    simp only [hO, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
    obtain ⟨r, rfl⟩ := hv
    exact ⟨r + 1, Function.iterate_succ_apply' _ _ _⟩
  have hsurj : Set.SurjOn s (O : Set V) (O : Set V) := by
    intro v hv
    simp only [hO, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
    obtain ⟨r, rfl⟩ := hv
    rcases r with _ | r
    · refine ⟨s^[p - 1] u, ?_, ?_⟩
      · simp [hO]
      · simp only [Function.iterate_zero, id]
        rw [← Function.iterate_succ_apply' s, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hup]
    · refine ⟨s^[r] u, ?_, (Function.iterate_succ_apply' _ _ _).symm⟩
      simp [hO]
  have hbij : Set.BijOn s (O : Set V) (O : Set V) :=
    (Set.Finite.surjOn_iff_bijOn_of_mapsTo O.finite_toSet hmaps).mp hsurj
  have hOT : ∀ v ∈ O, 0 < W v (s v) := by
    intro v hv
    simp only [hO, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨r, rfl⟩ := hv
    exact hs _ (hTu r)
  have hsumO : ∀ f : V → ℝ, ∑ v ∈ O, f (s v) = ∑ v ∈ O, f v := fun f =>
    Finset.sum_nbij s (fun a ha => hmaps ha) hbij.injOn hsurj (fun a _ => rfl)
  -- minimal weight
  obtain ⟨jm, hjmO, hjm⟩ := Finset.exists_min_image O (fun v => W v (s v)) ⟨u, huO⟩
  set c := W jm (s jm) with hc
  have hc0 : 0 < c := hOT jm hjmO
  let C : V → V → ℝ := fun j k => if j ∈ O then (if k = s j then 1 else 0) else 0
  have hCsum : ∀ f : V → V → ℝ, ∑ j, ∑ k, C j k * f j k = ∑ j ∈ O, f j (s j) := by
    intro f
    have e : ∀ j, ∑ k, C j k * f j k = if j ∈ O then f j (s j) else 0 := by
      intro j; simp only [C]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_mem, Finset.univ_inter]
  have hCout : ∀ j, ∑ k, C j k = if j ∈ O then 1 else 0 := by
    intro j; simp only [C]; split_ifs <;> simp
  have hCin : ∀ k, ∑ j, C j k = if k ∈ O then 1 else 0 := by
    intro k
    have := hCsum (fun j k' => if k' = k then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    have e : ∀ j, ∑ k', (if k' = k then C j k' else 0) = C j k := by
      intro j; rw [Finset.sum_ite_eq']; simp
    simp only [e] at this
    rw [this, hsumO (fun v => if v = k then (1:ℝ) else 0), Finset.sum_ite_eq']
  set W' : V → V → ℝ := fun j k => W j k - c * C j k with hW'
  have hW'nn : ∀ j k, 0 ≤ W' j k := by
    intro j k
    simp only [hW', C]
    split_ifs with h1 h2
    · subst h2; have := hjm j h1; simp at this; linarith
    · simp [hW]
    · simp [hW]
  have hW'circ : ∀ j, ∑ k, W' j k = ∑ k, W' k j := by
    intro j
    simp only [hW', Finset.sum_sub_distrib, ← Finset.mul_sum, hCout, hCin, hcirc]
  have hW'lt : (Finset.univ.filter (fun p : V × V => 0 < W' p.1 p.2)).card < m := by
    rw [← hm]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(jm, s jm), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc0, ?_⟩
      simp [hW', C, hjmO, ← hc]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have : 0 ≤ c * C q.1 q.2 := by
        apply mul_nonneg hc0.le; simp only [C]; split_ifs <;> norm_num
      simp only [hW'] at hq
      linarith
  have IH' := IH _ hW'lt W' hW'nn hW'circ rfl
  have hdec : ∀ f : V → V → ℝ, ∑ j, ∑ k, W j k * f j k =
      ∑ j, ∑ k, W' j k * f j k + c * ∑ j ∈ O, f j (s j) := by
    intro f
    rw [← hCsum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    simp only [hW']; ring
  rw [hdec, hdec]
  have hcyc := cycle_bound O (fun v => ζ (s v) - ζ v) (by
    rw [Finset.sum_sub_distrib, hsumO ζ, sub_self])
  have hcard : (O.card : ℝ) ≤ Fintype.card V := by exact_mod_cast O.card_le_univ
  have hR0 : 0 ≤ ∑ j ∈ O, (1 - Real.cos (ζ (s j) - ζ j)) :=
    Finset.sum_nonneg (fun j _ => by linarith [Real.cos_le_one (ζ (s j) - ζ j)])
  calc _ ≤ |∑ j, ∑ k, W' j k * Real.sin (ζ k - ζ j)| +
        |c * ∑ j ∈ O, Real.sin (ζ (s j) - ζ j)| := abs_add_le _ _
    _ = |∑ j, ∑ k, W' j k * Real.sin (ζ k - ζ j)| +
        c * |∑ j ∈ O, Real.sin (ζ (s j) - ζ j)| := by rw [abs_mul, abs_of_pos hc0]
    _ ≤ 10 * Fintype.card V * ∑ j, ∑ k, W' j k * (1 - Real.cos (ζ k - ζ j)) +
        c * (10 * O.card * ∑ j ∈ O, (1 - Real.cos (ζ (s j) - ζ j))) := by
        gcongr
    _ ≤ _ := by
        have h1 : c * (10 * O.card * ∑ j ∈ O, (1 - Real.cos (ζ (s j) - ζ j))) ≤
            10 * Fintype.card V * (c * ∑ j ∈ O, (1 - Real.cos (ζ (s j) - ζ j))) := by
          have := mul_le_mul_of_nonneg_right hcard (mul_nonneg hc0.le hR0); nlinarith
        rw [mul_add]; linarith

section Ex
variable {Z ι : Type*} [Fintype Z] [Fintype ι]

/-- Expectation under the joint law `ν j * Q j i k`. -/
def Ex (ν : Z → ℝ) (Q : Z → ι → Z → ℝ) (F : Z → ι → Z → ℝ) : ℝ :=
  ∑ j, ν j * ∑ i, ∑ k, Q j i k * F j i k

variable (ν : Z → ℝ) (Q : Z → ι → Z → ℝ)

lemma Ex_add (F G : Z → ι → Z → ℝ) :
    Ex ν Q (fun j i k => F j i k + G j i k) = Ex ν Q F + Ex ν Q G := by
  simp only [Ex, mul_add, Finset.sum_add_distrib]

lemma Ex_sub (F G : Z → ι → Z → ℝ) :
    Ex ν Q (fun j i k => F j i k - G j i k) = Ex ν Q F - Ex ν Q G := by
  simp only [Ex, mul_sub, Finset.sum_sub_distrib]

lemma Ex_mul (c : ℝ) (F : Z → ι → Z → ℝ) :
    Ex ν Q (fun j i k => c * F j i k) = c * Ex ν Q F := by
  simp only [Ex, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun k _ => by ring)))

lemma Ex_const (c : ℝ) : Ex ν Q (fun _ _ _ => c) = c * Ex ν Q (fun _ _ _ => 1) := by
  rw [← Ex_mul]; simp

variable {ν Q}

lemma Ex_mono (hν : ∀ j, 0 ≤ ν j) (hQ : ∀ j i k, 0 ≤ Q j i k) {F G : Z → ι → Z → ℝ}
    (h : ∀ j i k, F j i k ≤ G j i k) : Ex ν Q F ≤ Ex ν Q G := by
  unfold Ex
  gcongr with j _ i _ k _
  · exact hν j
  · exact hQ j i k
  · exact h j i k

lemma Ex_abs_le (hν : ∀ j, 0 ≤ ν j) (hQ : ∀ j i k, 0 ≤ Q j i k) {F G : Z → ι → Z → ℝ}
    (h : ∀ j i k, |F j i k| ≤ G j i k) : |Ex ν Q F| ≤ Ex ν Q G := by
  rw [abs_le]
  constructor
  · have := Ex_mono hν hQ (F := fun j i k => -G j i k) (G := F)
      (fun j i k => by linarith [neg_abs_le (F j i k), h j i k])
    rw [show (fun j i k => -G j i k) = (fun j i k => (-1) * G j i k) by ext; ring, Ex_mul] at this
    linarith
  · exact Ex_mono hν hQ (fun j i k => (le_abs_self _).trans (h j i k))

end Ex

/-- The combination step. -/
lemma core {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι]
    (ν : Z → ℝ) (Q : Z → ι → Z → ℝ) (hν : ∀ j, 0 ≤ ν j) (hQ : ∀ j i k, 0 ≤ Q j i k)
    (hone : Ex ν Q (fun _ _ _ => 1) = 1)
    (hstat : ∀ g : Z → ℝ, Ex ν Q (fun _ _ k => g k) = Ex ν Q (fun j _ _ => g j))
    (X V : Z → ι → Z → ℝ) (ζ : Z → ℝ) (ψ : ℝ) (hψ : |ψ| ≤ 1)
    (hG : ∀ j i k, X j i k - ψ * V j i k = ζ k - ζ j)
    (B re im K : ℝ) (hB : 1 ≤ B) (hre : 0 ≤ re)
    (hcos : Ex ν Q (fun j i k => Real.cos (X j i k)) = B * re)
    (hsin : Ex ν Q (fun j i k => Real.sin (X j i k)) = B * im)
    (hV : |Ex ν Q V| ≤ K)
    (hexpV : Ex ν Q (fun j i k => Real.exp (V j i k) - 1 - V j i k) ≤ 2 * K) :
    |im| ≤ 10 * Fintype.card Z * (2 * (1 - re) + 16 * (|ψ| * K)) + 17 * (|ψ| * K) + (1 - re)
      + 8 * (|ψ| * K) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hV
  have hn : 0 ≤ (Fintype.card Z : ℝ) := Nat.cast_nonneg _
  set gV := Ex ν Q (fun j i k => Real.exp (V j i k) - 1 - V j i k)
  -- p
  set p := Ex ν Q (fun j i k => 1 - Real.cos (X j i k)) with hp
  have hpv : p = 1 - B * re := by rw [hp, Ex_sub, hone, hcos]
  have hp1 : p ≤ 1 - re := by rw [hpv]; nlinarith
  -- q
  set q := Ex ν Q (fun j i k => 1 - Real.cos (ψ * V j i k)) with hq
  have hq1 : q ≤ 8 * (|ψ| * K) := by
    have : q ≤ Ex ν Q (fun j i k => (4 * |ψ|) * (Real.exp (V j i k) - 1 - V j i k)) := by
      apply Ex_mono hν hQ
      intro j i k
      have h1 := one_sub_cos_le_mfun (ψ * V j i k)
      have h2 := mfun_scale hψ (V j i k)
      have h3 := mfun_le_exp (V j i k)
      nlinarith [abs_nonneg ψ]
    rw [Ex_mul] at this
    have : 4 * |ψ| * gV ≤ 4 * |ψ| * (2 * K) := by
      apply mul_le_mul_of_nonneg_left hexpV; positivity
    linarith
  -- sin Y
  set sY := Ex ν Q (fun j i k => Real.sin (ψ * V j i k)) with hsY
  have hsY1 : |sY| ≤ 17 * (|ψ| * K) := by
    have h1 : |Ex ν Q (fun j i k => Real.sin (ψ * V j i k) - ψ * V j i k)| ≤
        Ex ν Q (fun j i k => (8 * |ψ|) * (Real.exp (V j i k) - 1 - V j i k)) := by
      apply Ex_abs_le hν hQ
      intro j i k
      have h1 := abs_sin_sub_le_mfun (ψ * V j i k)
      have h2 := mfun_scale hψ (V j i k)
      have h3 := mfun_le_exp (V j i k)
      nlinarith [abs_nonneg ψ]
    rw [Ex_mul, Ex_sub, Ex_mul] at h1
    have h2 : 8 * |ψ| * gV ≤ 8 * |ψ| * (2 * K) := by
      apply mul_le_mul_of_nonneg_left hexpV; positivity
    have h3 : |ψ * Ex ν Q V| ≤ |ψ| * K := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub sY (ψ * Ex ν Q V)
    linarith
  -- G
  have hcG : Ex ν Q (fun j _ k => 1 - Real.cos (ζ k - ζ j)) ≤ 2 * p + 2 * q := by
    have := Ex_mono hν hQ (F := fun j _ k => 1 - Real.cos (ζ k - ζ j))
      (G := fun j i k => 2 * (1 - Real.cos (X j i k)) + 2 * (1 - Real.cos (ψ * V j i k)))
      (fun j i k => by beta_reduce; rw [← hG j i k]; exact chord _ _)
    rw [Ex_add, Ex_mul, Ex_mul] at this; exact this
  have hsG : |B * im - sY - Ex ν Q (fun j _ k => Real.sin (ζ k - ζ j))| ≤ p + q := by
    have := Ex_abs_le hν hQ
      (F := fun j i k => Real.sin (X j i k) - Real.sin (ψ * V j i k) - Real.sin (ζ k - ζ j))
      (G := fun j i k => (1 - Real.cos (X j i k)) + (1 - Real.cos (ψ * V j i k)))
      (fun j i k => by beta_reduce; rw [← hG j i k, abs_sub_comm]; exact sin_sub_approx _ _)
    rw [Ex_sub, Ex_sub, Ex_add, hsin] at this; exact this
  -- circulation
  have hjk : ∀ f : Z → Z → ℝ, Ex ν Q (fun j _ k => f j k) =
      ∑ j, ∑ k, (ν j * ∑ i, Q j i k) * f j k := by
    intro f
    unfold Ex; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
  have hW : ∀ j k, 0 ≤ ν j * ∑ i, Q j i k := fun j k =>
    mul_nonneg (hν j) (Finset.sum_nonneg (fun i _ => hQ j i k))
  have hcirc : ∀ j, ∑ k, ν j * ∑ i, Q j i k = ∑ k, ν k * ∑ i, Q k i j := by
    intro j0
    have := hstat (fun k => if k = j0 then 1 else 0)
    have e1 := hjk (fun _ k => if k = j0 then (1:ℝ) else 0)
    have e2 := hjk (fun j _ => if j = j0 then (1:ℝ) else 0)
    simp only at e1 e2
    rw [e1, e2] at this
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at this
    exact this.symm
  have hC := circulation_bound _ hW hcirc ζ
  rw [← hjk (fun j k => Real.sin (ζ k - ζ j)), ← hjk (fun j k => 1 - Real.cos (ζ k - ζ j))] at hC
  set sG := Ex ν Q (fun j _ k => Real.sin (ζ k - ζ j))
  set cG := Ex ν Q (fun j _ k => 1 - Real.cos (ζ k - ζ j))
  have hBim : |im| ≤ |B * im| := by
    rw [abs_mul, abs_of_pos (a := B) (by linarith)]; nlinarith [abs_nonneg im]
  have h1 : |B * im| ≤ |B * im - sY - sG| + |sY| + |sG| := by
    have := abs_add_le (B * im - sY - sG) sY
    have := abs_add_le (B * im - sY - sG + sY) sG
    rw [show B * im - sY - sG + sY + sG = B * im by ring] at this
    linarith
  have h2 : 10 * (Fintype.card Z : ℝ) * cG ≤ 10 * (Fintype.card Z : ℝ) * (2 * (1 - re) + 16 * (|ψ| * K)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  linarith

end TiltAux

open Complex TiltAux

theorem tilt_imag_bound {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι]
    (a : ι → ℝ) (N : ι → Z → Z → ℝ) (hN : ∀ i j k, 0 ≤ N i j k)
    {t₀ σ : ℝ} (ht₀ : 0 < t₀) (hσ : 0 ≤ σ)
    (y₀ y₁ y₂ : Z → ℝ) (hy₀ : ∀ j, 0 < y₀ j) (hy₁ : ∀ j, 0 < y₁ j) (hy₂ : ∀ j, 0 < y₂ j)
    (h₀ : ∀ j, ∑ i, ∑ k, N i j k * y₀ k ≤ y₀ j)
    (h₁ : ∀ j, ∑ i, ∑ k, Real.exp (a i * t₀) * N i j k * y₁ k ≤ (1 + σ) * y₁ j)
    (h₂ : ∀ j, ∑ i, ∑ k, Real.exp (-(a i * t₀)) * N i j k * y₂ k ≤ (1 + σ) * y₂ j)
    {φ : ℝ} (hφ : |φ| ≤ t₀) (x : Z → ℂ) (hx : x ≠ 0) (μ : ℂ)
    (heig : ∀ j, ∑ i, ∑ k, Complex.exp (((φ * a i : ℝ) : ℂ) * I) * (N i j k : ℂ) * x k = μ * x j)
    (hμ : 1 / 2 ≤ μ.re) :
    |μ.im| ≤ 1000 * (Fintype.card Z : ℝ) * (1 - μ.re + |φ| * σ / t₀) := by
  classical
  have hμn : 1 / 2 ≤ ‖μ‖ := hμ.trans (Complex.re_le_norm μ)
  have hμpos : 0 < ‖μ‖ := by linarith
  obtain ⟨j0, hj0⟩ : ∃ j0, x j0 ≠ 0 := Function.ne_iff.mp hx
  haveI : Nonempty Z := ⟨j0⟩
  obtain ⟨b, hb⟩ : ∃ b : Z → ℝ, ∀ j, b j = ‖x j‖ := ⟨_, fun _ => rfl⟩
  have hb0 : ∀ j, 0 ≤ b j := fun j => by rw [hb]; exact norm_nonneg _
  have hbz : ∀ j, b j = 0 ↔ x j = 0 := fun j => by rw [hb, norm_eq_zero]
  have hbpos : ∀ j, x j ≠ 0 → 0 < b j := fun j hj =>
    lt_of_le_of_ne (hb0 j) (fun h => hj ((hbz j).mp h.symm))
  obtain ⟨D, hD⟩ : ∃ D : Z → ℝ, ∀ j, D j = ∑ i, ∑ k, N i j k * b k := ⟨_, fun _ => rfl⟩
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    rw [hD]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun k _ => mul_nonneg (hN _ _ _) (hb0 _)))
  have htri : ∀ j, ‖μ‖ * b j ≤ D j := by
    intro j
    rw [hb, ← norm_mul, ← heig j, hD]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_)))))
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (hN _ _ _), hb]
    ring
  have hDpos : ∀ j, x j ≠ 0 → 0 < D j := fun j hj => by
    have := hbpos j hj
    nlinarith [htri j]
  obtain ⟨Q, hQ⟩ : ∃ Q : Z → ι → Z → ℝ, ∀ j i k, Q j i k = N i j k * b k / D j :=
    ⟨_, fun _ _ _ => rfl⟩
  have hQ0 : ∀ j i k, 0 ≤ Q j i k := fun j i k => by
    rw [hQ]; exact div_nonneg (mul_nonneg (hN _ _ _) (hb0 _)) (hD0 _)
  have hQrow : ∀ j, x j ≠ 0 → ∑ i, ∑ k, Q j i k = 1 := by
    intro j hj
    simp_rw [hQ, ← Finset.sum_div]
    rw [← hD j, div_self (hDpos j hj).ne']
  have hQk : ∀ j i k, x k = 0 → Q j i k = 0 := by
    intro j i k hk; rw [hQ, (hbz k).mpr hk]; simp
  obtain ⟨P, hP⟩ : ∃ P : Z → Z → ℝ, ∀ j k,
      P j k = if x j = 0 then (if k = j0 then 1 else 0) else ∑ i, Q j i k :=
    ⟨_, fun _ _ => rfl⟩
  have hP0 : ∀ j k, 0 ≤ P j k := by
    intro j k; rw [hP]
    split_ifs
    · norm_num
    · norm_num
    · exact Finset.sum_nonneg (fun i _ => hQ0 _ _ _)
  have hProw : ∀ j, ∑ k, P j k = 1 := by
    intro j; simp_rw [hP]
    by_cases hj : x j = 0
    · simp [hj]
    · simp only [hj, if_false]; rw [Finset.sum_comm]; exact hQrow j hj
  obtain ⟨ν, hν0, hν1, hνst⟩ := exists_stationary P hP0 hProw
  have hνz : ∀ j, x j = 0 → ν j = 0 := by
    intro k hk
    rw [← hνst k]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [hP]
    by_cases hj : x j = 0
    · have : k ≠ j0 := fun h => hj0 (h ▸ hk)
      simp [hj, this]
    · simp [hj, hQk _ _ _ hk]
  have Ex_row_eq : ∀ (F : Z → ι → Z → ℝ) (r : Z → ℝ),
      (∀ j, x j ≠ 0 → ∑ i, ∑ k, Q j i k * F j i k = r j) → Ex ν Q F = ∑ j, ν j * r j := by
    intro F r h; unfold Ex; refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : x j = 0
    · simp [hνz j hj]
    · rw [h j hj]
  have hone : Ex ν Q (fun _ _ _ => 1) = 1 := by
    rw [Ex_row_eq _ (fun _ => 1) (fun j hj => by simpa using hQrow j hj)]
    simpa using hν1
  have hstat : ∀ g : Z → ℝ, Ex ν Q (fun _ _ k => g k) = Ex ν Q (fun j _ _ => g j) := by
    intro g
    rw [Ex_row_eq (fun j _ _ => g j) g (fun j hj => by
      simp_rw [← Finset.sum_mul]; rw [hQrow j hj, one_mul])]
    have e1 : ∀ j, ν j * ∑ i, ∑ k, Q j i k * g k = ∑ k, ν j * P j k * g k := by
      intro j
      by_cases hj : x j = 0
      · simp [hνz j hj]
      · simp only [hP, hj, if_false]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    unfold Ex
    rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul, hνst k]
  obtain ⟨B, hBdef⟩ : ∃ B, B = ∑ j, ν j * (b j / D j) := ⟨_, rfl⟩
  have hbD : ∀ j, b j / D j ≤ 1 / ‖μ‖ := by
    intro j
    by_cases hj : x j = 0
    · rw [(hbz j).mpr hj, zero_div]; positivity
    · rw [div_le_div_iff₀ (hDpos j hj) hμpos]; linarith [htri j]
  have hBle : B ≤ 1 / ‖μ‖ := by
    rw [hBdef]
    calc ∑ j, ν j * (b j / D j) ≤ ∑ j, ν j * (1 / ‖μ‖) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hbD j) (hν0 j))
      _ = 1 / ‖μ‖ := by rw [← Finset.sum_mul, hν1, one_mul]
  -- tilt
  have htilt : ∀ (c : ι → ℝ) (y : Z → ℝ), (∀ j, 0 < y j) → ∀ R : ℝ,
      (∀ j, ∑ i, ∑ k, Real.exp (c i) * N i j k * y k ≤ R * y j) →
      Ex ν Q (fun j i k => Real.exp (c i + (Real.log (y k / b k) - Real.log (y j / b j))))
        ≤ R * B ∧ 1 + Ex ν Q (fun _ i _ => c i) ≤ R * B := by
    intro c y hy R hR
    have h1 : Ex ν Q (fun j i k => Real.exp (c i + (Real.log (y k / b k) -
        Real.log (y j / b j)))) ≤ R * B := by
      rw [hBdef, Finset.mul_sum]
      unfold Ex
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hj : x j = 0
      · simp [hνz j hj]
      · rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (hν0 j)
        have hbj := hbpos j hj
        have hDj := hDpos j hj
        have hyj := hy j
        calc ∑ i, ∑ k, Q j i k * Real.exp (c i + (Real.log (y k / b k) - Real.log (y j / b j)))
            ≤ ∑ i, ∑ k, (Real.exp (c i) * N i j k * y k) * (b j / (D j * y j)) := by
              refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => ?_))
              by_cases hk : x k = 0
              · rw [hQk j i k hk, zero_mul]
                have := hy k; have := hN i j k; positivity
              · have hbk := hbpos k hk
                have hyk := hy k
                apply le_of_eq
                rw [hQ, Real.exp_add, Real.exp_sub, Real.exp_log (div_pos (hy k) hbk),
                  Real.exp_log (div_pos (hy j) hbj)]
                field_simp
          _ = (∑ i, ∑ k, Real.exp (c i) * N i j k * y k) * (b j / (D j * y j)) := by
              rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
          _ ≤ (R * y j) * (b j / (D j * y j)) :=
              mul_le_mul_of_nonneg_right (hR j) (by positivity)
          _ = R * (b j / D j) := by field_simp
    refine ⟨h1, ?_⟩
    have h2 := Ex_mono hν0 hQ0
      (F := fun j i k => c i + (Real.log (y k / b k) - Real.log (y j / b j)) + 1)
      (G := fun j i k => Real.exp (c i + (Real.log (y k / b k) - Real.log (y j / b j))))
      (fun j i k => Real.add_one_le_exp _)
    rw [Ex_add, Ex_add, Ex_sub, hstat (fun k => Real.log (y k / b k)), hone] at h2
    linarith
  have hzero : Ex ν Q (fun _ _ _ => (0:ℝ)) = 0 := by simp [Ex]
  have hB1 : 1 ≤ B := by
    have := (htilt (fun _ => 0) y₀ hy₀ 1 (fun j => by simpa using h₀ j)).2
    simp only at this
    rw [hzero] at this; linarith
  have hμ1 : ‖μ‖ ≤ 1 := by
    have := hB1.trans hBle
    rw [le_div_iff₀ hμpos] at this; linarith
  set K : ℝ := (1 + σ) / ‖μ‖ - 1 with hKdef
  have hRB : (1 + σ) * B ≤ 1 + K := by
    have : (1 + σ) * B ≤ (1 + σ) * (1 / ‖μ‖) := mul_le_mul_of_nonneg_left hBle (by linarith)
    rw [hKdef]; rw [mul_one_div] at this; linarith
  have t1 := htilt (fun i => a i * t₀) y₁ hy₁ (1 + σ) h₁
  have t2 := htilt (fun i => -(a i * t₀)) y₂ hy₂ (1 + σ) h₂
  simp only at t1 t2
  have eneg : Ex ν Q (fun _ i _ => -(a i * t₀)) = - Ex ν Q (fun _ i _ => a i * t₀) := by
    simp [Ex, Finset.sum_neg_distrib, mul_neg]
  rw [eneg] at t2
  have hEV : Ex ν Q (fun j i k => a i * t₀ + (Real.log (y₁ k / b k) - Real.log (y₁ j / b j)))
      = Ex ν Q (fun _ i _ => a i * t₀) := by
    rw [Ex_add, Ex_sub, hstat (fun k => Real.log (y₁ k / b k))]; ring
  have hV : |Ex ν Q (fun j i k => a i * t₀ + (Real.log (y₁ k / b k) - Real.log (y₁ j / b j)))|
      ≤ K := by
    rw [hEV, abs_le]; constructor <;> linarith [t1.2, t2.2]
  have hexpV : Ex ν Q (fun j i k => Real.exp (a i * t₀ + (Real.log (y₁ k / b k) -
      Real.log (y₁ j / b j))) - 1 - (a i * t₀ + (Real.log (y₁ k / b k) -
      Real.log (y₁ j / b j)))) ≤ 2 * K := by
    rw [Ex_sub, Ex_sub, hone, hEV]
    have := abs_le.mp (hEV ▸ hV)
    linarith [t1.1]
  -- eigen-identity
  set θ : Z → ℝ := fun j => Complex.arg (x j) with hθ
  have hxk : ∀ k, x k = (b k : ℂ) * Complex.exp ((θ k : ℂ) * I) := fun k => by
    rw [hb]; exact (Complex.norm_mul_exp_arg_mul_I (x k)).symm
  have hrowC : ∀ j, ∑ i, ∑ k, ((N i j k * b k : ℝ) : ℂ) *
      Complex.exp (((θ k - θ j + φ * a i : ℝ) : ℂ) * I) = μ * (b j : ℂ) := by
    intro j
    have key : ∀ i k, ((N i j k * b k : ℝ) : ℂ) *
        Complex.exp (((θ k - θ j + φ * a i : ℝ) : ℂ) * I) =
        Complex.exp (((φ * a i : ℝ) : ℂ) * I) * (N i j k : ℂ) * x k *
          Complex.exp (-(θ j : ℂ) * I) := by
      intro i k
      rw [hxk k]
      push_cast
      rw [show ((θ k : ℂ) - θ j + φ * a i) * I = (φ * a i) * I + θ k * I + (-(θ j : ℂ) * I) by
        ring, Complex.exp_add, Complex.exp_add]
      ring
    simp_rw [key, ← Finset.sum_mul]
    rw [heig j, hxk j, mul_assoc, mul_assoc, ← Complex.exp_add,
      show (θ j : ℂ) * I + -(θ j : ℂ) * I = 0 by ring, Complex.exp_zero, mul_one]
  have hrowcos : ∀ j, x j ≠ 0 → ∑ i, ∑ k, Q j i k * Real.cos (θ k - θ j + φ * a i) =
      μ.re * (b j / D j) := by
    intro j hj
    have := congrArg Complex.re (hrowC j)
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simp_rw [hQ, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc] at this ⊢
    rw [this]; simp; ring
  have hrowsin : ∀ j, x j ≠ 0 → ∑ i, ∑ k, Q j i k * Real.sin (θ k - θ j + φ * a i) =
      μ.im * (b j / D j) := by
    intro j hj
    have := congrArg Complex.im (hrowC j)
    simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simp_rw [hQ, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc] at this ⊢
    rw [this]; simp; ring
  have hBsum : ∀ c : ℝ, ∑ j, ν j * (c * (b j / D j)) = B * c := by
    intro c; rw [hBdef, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hcos : Ex ν Q (fun j i k => Real.cos (θ k - θ j + φ * a i)) = B * μ.re := by
    rw [Ex_row_eq _ _ hrowcos, hBsum]
  have hsin : Ex ν Q (fun j i k => Real.sin (θ k - θ j + φ * a i)) = B * μ.im := by
    rw [Ex_row_eq _ _ hrowsin, hBsum]
  -- phases
  have hψ : |φ / t₀| ≤ 1 := by
    rw [abs_div, abs_of_pos ht₀, div_le_one ht₀]; exact hφ
  have hmain := core ν Q hν0 hQ0 hone hstat
    (fun j i k => θ k - θ j + φ * a i)
    (fun j i k => a i * t₀ + (Real.log (y₁ k / b k) - Real.log (y₁ j / b j)))
    (fun j => θ j - φ / t₀ * Real.log (y₁ j / b j)) (φ / t₀) hψ
    (fun j i k => by field_simp; ring) B μ.re μ.im K hB1 (by linarith) hcos hsin hV hexpV
  -- arithmetic
  set A := 1 - μ.re + |φ| * σ / t₀ with hA
  have hpsi : |φ / t₀| = |φ| / t₀ := by rw [abs_div, abs_of_pos ht₀]
  have hK2 : K ≤ 2 * (1 + σ - ‖μ‖) := by
    rw [hKdef, sub_le_iff_le_add, div_le_iff₀ hμpos]; nlinarith
  have hA0 : 0 ≤ 1 - μ.re := by linarith [Complex.re_le_norm μ]
  have hu : |φ / t₀| * K ≤ 2 * A := by
    have h1 : |φ / t₀| * K ≤ |φ / t₀| * (2 * (1 + σ - ‖μ‖)) :=
      mul_le_mul_of_nonneg_left hK2 (abs_nonneg _)
    have h2 : |φ / t₀| * (1 - ‖μ‖) ≤ 1 - ‖μ‖ := by
      have := abs_nonneg (φ / t₀); nlinarith
    have h3 : |φ / t₀| * σ = |φ| * σ / t₀ := by rw [hpsi]; ring
    have h1' : |φ / t₀| * (2 * (1 + σ - ‖μ‖)) = 2 * (|φ / t₀| * (1 - ‖μ‖)) + 2 * (|φ / t₀| * σ) := by
      ring
    rw [hA]; linarith only [h1, h1', h2, h3, Complex.re_le_norm μ]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hV
  have hu0 : 0 ≤ |φ / t₀| * K := mul_nonneg (abs_nonneg _) hK0
  have hsA : 0 ≤ |φ| * σ / t₀ := by positivity
  have hreA : 1 - μ.re ≤ A := by rw [hA]; linarith only [hsA]
  have hAA : 0 ≤ A := by linarith only [hreA, hA0]
  have hn1 : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have e1 : 10 * (Fintype.card Z : ℝ) * (2 * (1 - μ.re) + 16 * (|φ / t₀| * K)) ≤
      340 * ((Fintype.card Z : ℝ) * A) := by
    have : 2 * (1 - μ.re) + 16 * (|φ / t₀| * K) ≤ 34 * A := by linarith only [hreA, hu]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 10 * (Fintype.card Z : ℝ))
    linarith only [this, show 10 * (Fintype.card Z : ℝ) * (34 * A) =
      340 * ((Fintype.card Z : ℝ) * A) by ring]
  have e2 : 1 * A ≤ (Fintype.card Z : ℝ) * A := mul_le_mul_of_nonneg_right hn1 hAA
  have e3 : 0 ≤ (Fintype.card Z : ℝ) * A := by positivity
  rw [show 1000 * (Fintype.card Z : ℝ) * A = 1000 * ((Fintype.card Z : ℝ) * A) by ring]
  linarith only [hmain, e1, e2, e3, hu, hreA]

end Release010.TwoThirds

end

#print axioms Release010.TwoThirds.tilt_imag_bound
