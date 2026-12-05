import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CutCube

variable {ι : Type*}

/-- A quadratic with the terms involving two distinguished vertices displayed separately. -/
def pairValue (s : Finset ι) (c u v tail : ℝ) (a b z : ι → ℝ) : ℝ :=
  1 + c * u * v + (∑ i ∈ s, (u * a i + v * b i) * z i) + tail

theorem identify_signs (s : Finset ι) (c u τ tail : ℝ) (a b z : ι → ℝ)
    (hu : u ^ 2 = 1) :
    pairValue s c u (τ * u) tail a b z =
      (1 + τ * c) + (∑ i ∈ s, u * (a i + τ * b i) * z i) + tail := by
  unfold pairValue
  have h : (∑ i ∈ s, (u * a i + τ * u * b i) * z i) =
      ∑ i ∈ s, u * (a i + τ * b i) * z i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h]
  nlinarith only [show c * τ * u ^ 2 = c * τ by rw [hu, mul_one]]

/-- Nonnegativity on the original cube descends to each identified cube. -/
theorem restrict_nonneg (s : Finset ι) (c τ : ℝ) (a b : ι → ℝ)
    (tail : (ι → ℝ) → ℝ) (hτ : τ ^ 2 = 1)
    (h : ∀ u v z, u ^ 2 = 1 → v ^ 2 = 1 → (∀ i ∈ s, z i ^ 2 = 1) →
      0 ≤ pairValue s c u v (tail z) a b z)
    (u : ℝ) (z : ι → ℝ) (hu : u ^ 2 = 1) (hz : ∀ i ∈ s, z i ^ 2 = 1) :
    0 ≤ (1 + τ * c) + (∑ i ∈ s, u * (a i + τ * b i) * z i) + tail z := by
  rw [← identify_signs s c u τ (tail z) a b z hu]
  apply h u (τ * u) z hu _ hz
  rw [mul_pow, hτ, hu, mul_one]

theorem restrict_energy (s : Finset ι) (τ c rest : ℝ) (a b : ι → ℝ)
    (hτ : τ ^ 2 = 1) :
    rest + (∑ i ∈ s, (a i + τ * b i) ^ 2) =
      (rest + c ^ 2 + ∑ i ∈ s, ((a i)^2 + (b i)^2)) - c^2 +
        2 * τ * (∑ i ∈ s, a i * b i) := by
  have ht (i : ι) : (a i + τ * b i)^2 =
      ((a i)^2 + (b i)^2) + (2*τ) * (a i * b i) := by
    nlinarith only [show τ^2 * (b i)^2 = (b i)^2 by rw [hτ, one_mul]]
  simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The two lower-dimensional homogeneous energy bounds imply the local pair bound. -/
theorem pair_bound_of_restrictions (s : Finset ι) (c rest : ℝ) (a b : ι → ℝ)
    (ih : ∀ τ : ℝ, τ ^ 2 = 1 →
      rest + (∑ i ∈ s, (a i + τ * b i)^2) ≤ 3 * (1 + τ*c)^2) :
    2 * |(∑ i ∈ s, a i * b i) - 3*c| ≤
      3 + 4*c^2 - (rest + c^2 + ∑ i ∈ s, ((a i)^2 + (b i)^2)) := by
  have hp := ih 1 (by norm_num)
  have hm := ih (-1) (by norm_num)
  rw [restrict_energy s 1 c rest a b (by norm_num)] at hp
  rw [restrict_energy s (-1) c rest a b (by norm_num)] at hm
  rcases le_total (∑ i ∈ s, a i * b i) (3*c) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [hm]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [hp]

private theorem sign_cases {u : ℝ} (h : u^2 = 1) : u = 1 ∨ u = -1 := by
  have hz : (u - 1) * (u + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with hp | hm
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- On three vertices the switched positive triangle has values zero and four. -/
theorem triangle_values (x y z : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    1+x*y+x*z+y*z = 0 ∨ 1+x*y+x*z+y*z = 4 := by
  rcases sign_cases hx with rfl | rfl <;> rcases sign_cases hy with rfl | rfl <;>
    rcases sign_cases hz with rfl | rfl <;> norm_num

/-- Once the three edge magnitudes are one, nonnegativity forces the switching class. -/
theorem triangle_sign_product (a b c : ℝ) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c^2 = 1)
    (hn : ∀ x y z : ℝ, x^2 = 1 → y^2 = 1 → z^2 = 1 →
      0 ≤ 1 + a*x*y + b*x*z + c*y*z) : a*b*c = 1 := by
  have h := hn 1 (-a) (-b) (by norm_num) (by nlinarith) (by nlinarith)
  rcases sign_cases ha with rfl | rfl <;> rcases sign_cases hb with rfl | rfl <;>
    rcases sign_cases hc with rfl | rfl <;> norm_num at *


/-- A quadratic with no square terms is affine in each coordinate separately. -/
def affineQuad (s : Finset ι) (m : ℝ) (a : ι → ℝ) (c : ι → ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  m + (∑ j ∈ s, a j * x j) + ∑ j ∈ s, ∑ k ∈ s, c j k * x j * x k

theorem quad_midpoint [DecidableEq ι] (s : Finset ι) (m : ℝ) (a : ι → ℝ)
    (c : ι → ι → ℝ) (hd : ∀ i, c i i = 0) (x : ι → ℝ) (i : ι) :
    affineQuad s m a c (Function.update x i 1) + affineQuad s m a c (Function.update x i (-1))
      = 2 * affineQuad s m a c (Function.update x i 0) := by
  have hl (j : ι) : a j * Function.update x i 1 j + a j * Function.update x i (-1) j =
      2 * (a j * Function.update x i 0 j) := by
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]; ring
  have hq (j k : ι) :
      c j k * Function.update x i 1 j * Function.update x i 1 k +
        c j k * Function.update x i (-1) j * Function.update x i (-1) k =
        2 * (c j k * Function.update x i 0 j * Function.update x i 0 k) := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k; simp [hd]
      · simp [Function.update_of_ne hk]
    · by_cases hk : k = i
      · subst k; simp [Function.update_of_ne hj]
      · simp [Function.update_of_ne hj, Function.update_of_ne hk]; ring
  have hl' := Finset.sum_congr (s₁ := s) rfl (fun j _ => hl j)
  have hq' := Finset.sum_congr (s₁ := s) rfl
    (fun j _ => Finset.sum_congr (s₁ := s) rfl (fun k _ => hq j k))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hl' hq'
  unfold affineQuad
  linarith

/-- Successive midpoint identities remove all free signs without changing the constant. -/
theorem constant_nonneg (s : Finset ι) (m : ℝ) (a : ι → ℝ) (c : ι → ι → ℝ)
    (hd : ∀ i, c i i = 0)
    (h : ∀ x : ι → ℝ, (∀ i ∈ s, x i ^ 2 = 1) → 0 ≤ affineQuad s m a c x) :
    0 ≤ m := by
  classical
  have aux (t : Finset ι) : ∀ x : ι → ℝ,
      (∀ j ∈ s, j ∉ t → x j ^ 2 = 1) → (∀ j ∈ t, x j = 0) →
        0 ≤ affineQuad s m a c x := by
    induction t using Finset.induction_on with
    | empty =>
      intro x hs _
      exact h x (fun j hj => hs j hj (by simp))
    | @insert i t hi ih =>
      intro x hs hz
      have hside (b : ℝ) (hb : b^2=1) : 0 ≤ affineQuad s m a c (Function.update x i b) := by
        apply ih
        · intro j hj hnot
          by_cases hji : j=i
          · subst j; simpa using hb
          · simpa [Function.update_of_ne hji] using hs j hj (by simp [hji,hnot])
        · intro j hj
          have hji : j ≠ i := fun he => hi (he ▸ hj)
          simpa [Function.update_of_ne hji] using hz j (Finset.mem_insert_of_mem hj)
      have hu : Function.update x i 0 = x := by
        funext j
        by_cases hji : j=i
        · subst j; simp [hz i (by simp)]
        · simp [Function.update_of_ne hji]
      have hh := quad_midpoint s m a c hd x i
      rw [hu] at hh
      linarith [hside 1 (by norm_num), hside (-1) (by norm_num)]
  simpa [affineQuad] using aux s (fun _ => 0) (by simp) (by simp)

/-- The pair-coefficient bound follows directly from nonnegativity on sign words. -/
theorem pair_coefficient_bound (s : Finset ι) (e : ℝ) (a b : ι → ℝ) (c : ι → ι → ℝ)
    (hd : ∀ i, c i i = 0)
    (hn : ∀ u v : ℝ, u^2 = 1 → v^2 = 1 → ∀ x : ι → ℝ, (∀ i ∈ s, x i ^ 2 = 1) →
      0 ≤ affineQuad s (1+e*u*v) (fun i => u*a i + v*b i) c x) : |e| ≤ 1 := by
  have h (v : ℝ) (hv : v^2=1) : 0 ≤ 1+e*1*v :=
    constant_nonneg s _ _ c hd (hn 1 v (by norm_num) hv)
  exact abs_le.mpr ⟨by linarith [h 1 (by norm_num)], by linarith [h (-1) (by norm_num)]⟩


/-- Sum over undirected edges of a symmetric zero-diagonal matrix. -/
noncomputable def edgeSum (s : Finset ι) (f : ι → ι → ℝ) : ℝ :=
  (∑ j ∈ s, ∑ k ∈ s, f j k) / 2

theorem edgeSum_insert [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℝ)
    (sy : ∀ j k, f j k = f k j) (hd : ∀ i, f i i = 0)
    (i : ι) (hi : i ∉ s) :
    edgeSum (insert i s) f = edgeSum s f + ∑ k ∈ s, f i k := by
  have hs : (∑ j ∈ s, f j i) = ∑ j ∈ s, f i j := by
    exact Finset.sum_congr rfl fun j _ => sy j i
  simp only [edgeSum, Finset.sum_insert hi, hd, zero_add, Finset.sum_add_distrib, hs]
  ring

theorem edgeSum_pair [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℝ)
    (sy : ∀ j k, f j k = f k j) (hd : ∀ i, f i i = 0)
    (i j : ι) (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    edgeSum (insert i (insert j s)) f =
      f i j + (∑ k ∈ s, (f i k + f j k)) + edgeSum s f := by
  rw [edgeSum_insert _ f sy hd i (by simp [hne, hi]), edgeSum_insert s f sy hd j hj,
    Finset.sum_insert hj, Finset.sum_add_distrib]
  ring

theorem quadratic_pair [DecidableEq ι] (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ j k, c j k = c k j) (hd : ∀ i, c i i = 0)
    (i j : ι) (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) (x : ι → ℝ) :
    1 + edgeSum (insert i (insert j s)) (fun u v => c u v * x u * x v) =
    pairValue s (c i j) (x i) (x j)
      (edgeSum s (fun u v => c u v * x u * x v)) (c i) (c j) x := by
  rw [edgeSum_pair s _ (fun u v => by rw [sy u v]; ring) (fun u => by simp [hd])
    i j hi hj hne]
  have hs : (∑ k ∈ s, (c i k*x i*x k + c j k*x j*x k)) =
      ∑ k ∈ s, (x i*c i k + x j*c j k)*x k := by
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  unfold pairValue
  ring

theorem energy_pair [DecidableEq ι] (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ j k, c j k = c k j) (hd : ∀ i, c i i = 0)
    (i j : ι) (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    edgeSum (insert i (insert j s)) (fun u v => c u v ^ 2) =
       edgeSum s (fun u v => c u v ^ 2) + c i j ^ 2 +
        ∑ k ∈ s, ((c i k)^2 + (c j k)^2) := by
  rw [edgeSum_pair s _ (fun u v => by rw [sy u v]) (fun u => by simp [hd])
    i j hi hj hne]
  ring


/-- An arbitrary pair of named coefficients in a finite nonnegative cube form is bounded.
The two marked vertices are displayed outside the finite set of all other vertices. -/
theorem edge_coefficient_le [DecidableEq ι] (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ j k, c j k = c k j) (hd : ∀ i, c i i = 0)
    (i j : ι) (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j)
    (pos : ∀ x : ι → ℝ, (∀ v ∈ insert i (insert j s), x v ^ 2 = 1) →
      0 ≤ 1 + edgeSum (insert i (insert j s)) (fun u v => c u v * x u * x v)) :
    |c i j| ≤ 1 := by
  apply pair_coefficient_bound s (c i j) (c i) (c j) (fun k l => c k l / 2)
      (fun k => by simp [hd])
  intro u v hu hv x hx
  let y := Function.update (Function.update x j v) i u
  have yi : y i = u := by simp [y]
  have yj : y j = v := by simp [y, Function.update_of_ne (Ne.symm hne)]
  have ys (k : ι) (hk : k ∈ s) : y k = x k := by
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [y, Function.update_of_ne hki, Function.update_of_ne hkj]
  have hpos := pos y (by
    intro k hk
    simp only [Finset.mem_insert] at hk
    rcases hk with rfl | rfl | hs
    · simpa only [yi] using hu
    · simpa only [yj] using hv
    · simpa only [ys k hs] using hx k hs)
  rw [quadratic_pair s c sy hd i j hi hj hne y, yi, yj] at hpos
  unfold pairValue edgeSum at hpos
  have hl : (∑ k ∈ s, (u*c i k + v*c j k)* y k)
      = (∑ k ∈ s, (u*c i k + v*c j k)* x k) :=
    Finset.sum_congr rfl (fun k hk => by rw [ys k hk])
  have hc : (∑ k ∈ s, ∑ l ∈ s, c k l * y k * y l) =
      ∑ k ∈ s, ∑ l ∈ s, c k l * x k * x l :=
    Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl
      (fun l hL => by rw [ys k hk, ys l hL]))
  rw [hl, hc] at hpos
  unfold affineQuad
  have hhalf : (∑ k ∈ s, ∑ l ∈ s, c k l / 2 * x k * x l) =
      (∑ k ∈ s, ∑ l ∈ s, c k l * x k * x l)/2 := by
    simp_rw [show ∀ k l, c k l / 2 * x k * x l = (2:ℝ)⁻¹ * (c k l * x k * x l) by
      intro k l; ring, ← Finset.mul_sum]
    ring
  rw [hhalf]
  exact hpos

end CutCube
