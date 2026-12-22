import CatalystSize.Approximate

/-! # Classical lift of the conic instrument from finite rotation kernels -/

open scoped Matrix
noncomputable section
namespace Release010.Approximate

private abbrev Vec := Fin 3 → ℝ

private def rotSin (δ : ℝ) : ℝ := 2 * δ / (1 + δ ^ 2)
private def rotLoss (δ : ℝ) : ℝ := 2 * δ ^ 2 / (1 + δ ^ 2)

/-- The three coordinate-plane infinitesimal rotations. -/
private def generator (i : Fin 3) (r : Vec) : Vec :=
  (![![0, -r 2, r 1], ![r 2, 0, -r 0], ![-r 1, r 0, 0]] : Fin 3 → Vec) i

/-- The signs are those of the two physical outcomes. -/
def rotationAt (δ : ℝ) (i : Fin 3) (y : Fin 2) (r : Vec) : Vec :=
  fun d => r d - rotLoss δ * (if d = i then 0 else r d) +
    Ternary.sign y * rotSin δ * generator i r d

theorem rotationAt_dot (δ : ℝ) (i : Fin 3) (y : Fin 2) (a r : Vec) :
    a ⬝ᵥ rotationAt δ i y r = rotationAt δ i (1 - y) a ⬝ᵥ r := by
  fin_cases i <;> fin_cases y <;>
    simp [rotationAt, generator, Ternary.sign, dotProduct, Fin.sum_univ_three] <;> ring

theorem rotationAt_unit (δ : ℝ) (i : Fin 3) (y : Fin 2) (a : Vec) :
    rotationAt δ i y a ⬝ᵥ rotationAt δ i y a = a ⬝ᵥ a := by
  fin_cases i <;> fin_cases y <;>
    simp [rotationAt, rotLoss, rotSin, generator, Ternary.sign, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- Discrete first and second moments, together with stochastic realizations of
the six elementary spatial rotations with one common loss factor. -/
structure ConicRotationKernels (n : ℕ) (δ : ℝ) where
  direction : Fin n → Vec
  weight : Fin n → ℝ
  weight_pos : ∀ j, 0 < weight j
  weight_sum : ∑ j, weight j = 1
  unit : ∀ j, direction j ⬝ᵥ direction j = 1
  center : ∀ d, ∑ j, weight j * direction j d = 0
  covariance : ∀ d f, ∑ j, weight j * direction j d * direction j f =
    if d = f then 1 / 3 else 0
  ρ : ℝ
  loss_nonneg : 0 ≤ 1 - ρ
  loss_le : 1 - ρ ≤ δ ^ 2 / 64
  kernel : Fin 3 → Fin 2 → Matrix (Fin n) (Fin n) ℝ
  kernel_nonneg : ∀ i y j k, 0 ≤ kernel i y j k
  kernel_sum : ∀ i y k, ∑ j, kernel i y j k = 1
  kernel_action : ∀ i y v (r : Vec) j,
    ∑ k, kernel i y j k * (weight k * (v + direction k ⬝ᵥ r)) =
      weight j * (v + ρ * (direction j ⬝ᵥ rotationAt δ i y r))

namespace ConicRotationKernels

variable {n : ℕ} {δ : ℝ} (G : ConicRotationKernels n δ)

private def encode (v : ℝ) (r : Vec) (j : Fin n) : ℝ :=
  G.weight j * (v + G.direction j ⬝ᵥ r)

private def rArc (u : ℝ) : Vec :=
  ![w u ^ 2 / 6, t u * w u / 6, -w u / 6]

private def rReset : Vec := ![1 / 2, 0, 0]

private theorem direction_bound (j : Fin n) (d : Fin 3) : |G.direction j d| ≤ 1 := by
  have h := G.unit j
  rw [dotProduct, Fin.sum_univ_three] at h
  fin_cases d <;> simp only [Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg (G.direction j 0), sq_nonneg (G.direction j 1),
      sq_nonneg (G.direction j 2)]

private theorem dot_bound (j k : Fin n) : |G.direction j ⬝ᵥ G.direction k| ≤ 1 := by
  have hj := G.unit j
  have hk := G.unit k
  simp only [dotProduct, Fin.sum_univ_three] at hj hk ⊢
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (G.direction j 0 + G.direction k 0),
      sq_nonneg (G.direction j 1 + G.direction k 1), sq_nonneg (G.direction j 2 + G.direction k 2)]
  · nlinarith [sq_nonneg (G.direction j 0 - G.direction k 0),
      sq_nonneg (G.direction j 1 - G.direction k 1), sq_nonneg (G.direction j 2 - G.direction k 2)]

private theorem encode_sum (v : ℝ) (r : Vec) : ∑ j, G.encode v r j = v := by
  simp only [encode, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, G.weight_sum, one_mul,
    dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp only [← mul_assoc, ← Finset.sum_mul, G.center, zero_mul, Finset.sum_const_zero, add_zero]

private theorem encode_moment (v : ℝ) (r : Vec) (d : Fin 3) :
    ∑ j, G.encode v r j * G.direction j d = r d / 3 := by
  simp only [encode, dotProduct, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  have h (j : Fin n) : G.weight j * v * G.direction j d =
      (G.weight j * G.direction j d) * v := by ring
  simp_rw [h, ← Finset.sum_mul, G.center, zero_mul, zero_add]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h' (f : Fin 3) (j : Fin n) :
      G.weight j * (G.direction j f * r f) * G.direction j d =
        (G.weight j * G.direction j d * G.direction j f) * r f := by ring
  simp_rw [h', ← Finset.sum_mul, G.covariance]
  simp [div_eq_mul_inv, mul_comm]

private theorem state_pos (u : ℝ) (hu : Arc u) (j : Fin n) : 0 < G.encode 1 (rArc u) j := by
  have hc := conic u (by positivity)
  have hw := (arc_bounds hu).2.2.1
  have hr : rArc u ⬝ᵥ rArc u = w u ^ 2 / 12 := by
    simp [rArc, dotProduct, Fin.sum_univ_three]
    linear_combination (norm := ring_nf) w u ^ 2 / 36 * hc
  have hr' : rArc u ⬝ᵥ rArc u ≤ 1 / 6 := by rw [hr]; nlinarith [sq_nonneg (t u)]
  have hj := G.unit j
  simp only [dotProduct, Fin.sum_univ_three] at hr' hj
  apply mul_pos (G.weight_pos j)
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (G.direction j 0 + rArc u 0), sq_nonneg (G.direction j 1 + rArc u 1),
      sq_nonneg (G.direction j 2 + rArc u 2)]

private def tangent (y : Fin 2) (x i : Fin 3) : ℝ :=
  (![Ternary.s x / 2, e x / 2, -Ternary.sign y * κ * Ternary.s x] : Vec) i

private theorem tangent_bound (y : Fin 2) (x i : Fin 3) : |tangent y x i| ≤ 1 / 128 := by
  fin_cases i <;> fin_cases y <;> fin_cases x <;>
    norm_num [tangent, Ternary.s, e, Ternary.sign, κ]

private def baseline : ℝ := 1 / 128

private def mixing (y : Fin 2) (x i : Fin 3) (σ : Fin 2) : ℝ :=
  (baseline + Ternary.sign σ * tangent y x i * ((1 + δ ^ 2) / (2 * G.ρ))) / 2

private def correction : ℝ :=
  baseline * (3 * (1 - G.ρ) + 2 * G.ρ * rotLoss δ)

private def beta (δ : ℝ) : ℝ := (1 - δ ^ 2) / 2

private def liftBranch (y : Fin 2) (x : Fin 3) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k =>
    (beta δ - 3 * baseline) * (if j = k then 1 else 0) +
    (∑ i, ∑ σ, G.mixing y x i σ * G.kernel i σ j k) +
    G.weight j * ((δ ^ 2 / 2) * (1 + G.direction j 0 / 2) +
      3 * G.correction * (G.direction j ⬝ᵥ G.direction k) +
      Ternary.sign y * κ * δ ^ 2 *
        (18 * G.direction k 2 + 6 * G.direction j 0 * G.direction k 2 +
          3 * G.direction j 2 * G.direction k 0))


private theorem rho_bounds (hδ' : δ ≤ 1 / 1536) (hδ : 0 ≤ δ) :
    0 < G.ρ ∧ G.ρ ≤ 1 ∧ (1 + δ ^ 2) / (2 * G.ρ) ≤ 1 := by
  have hsmall : δ ^ 2 ≤ 1 / 4 := by
    calc
      δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hδ (by linarith) 2
      _ = _ := by norm_num
  have hp : 0 < G.ρ := by linarith [G.loss_le]
  exact ⟨hp, by linarith [G.loss_nonneg], (div_le_iff₀ (by positivity)).mpr
    (by linarith [G.loss_le])⟩

private theorem mixing_nonneg (hδ' : δ ≤ 1 / 1536) (hδ : 0 ≤ δ)
    (y : Fin 2) (x i : Fin 3) (σ : Fin 2) : 0 ≤ G.mixing y x i σ := by
  obtain ⟨hp, _, hb⟩ := G.rho_bounds hδ' hδ
  have hfac : 0 ≤ (1 + δ ^ 2) / (2 * G.ρ) := by positivity
  have hsign : |Ternary.sign (F := ℝ) σ| = 1 := by fin_cases σ <;> norm_num [Ternary.sign]
  have h : |Ternary.sign σ * tangent y x i * ((1 + δ ^ 2) / (2 * G.ρ))| ≤ baseline := by
    rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg hfac]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (tangent_bound y x i)
  exact div_nonneg (by linarith [(abs_le.mp h).1]) (by norm_num)

private theorem mixing_sum (y : Fin 2) (x i : Fin 3) :
    ∑ σ, G.mixing y x i σ = baseline := by
  simp [mixing, Fin.sum_univ_two, Ternary.sign]
  ring

private theorem correction_bounds (hδ' : δ ≤ 1 / 1536) (hδ : 0 ≤ δ) :
    0 ≤ G.correction ∧ G.correction ≤ 5 * δ ^ 2 / 128 := by
  obtain ⟨hp, hr, _⟩ := G.rho_bounds hδ' hδ
  have hL : 0 ≤ rotLoss δ := by unfold rotLoss; positivity
  have hL' : rotLoss δ ≤ 2 * δ ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + δ ^ 2)).mpr
    nlinarith [sq_nonneg (δ ^ 2)]
  have hrL := (mul_le_of_le_one_left hL hr).trans hL'
  exact ⟨by unfold correction baseline; positivity [G.loss_nonneg], by
    unfold correction baseline
    linarith [G.loss_le]⟩

private theorem branch_pos (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1536)
    (y : Fin 2) (x : Fin 3) (j k : Fin n) : 0 < G.liftBranch y x j k := by
  obtain ⟨hD, hD'⟩ := G.correction_bounds hδ' hδ.le
  have hβ : 0 ≤ beta δ - 3 * baseline := by
    have hδ₂ := pow_le_pow_left₀ hδ.le (show δ ≤ 1 / 2 by linarith) 2
    unfold beta baseline
    linarith
  have hdiag : 0 ≤ (if j = k then (1 : ℝ) else 0) := by split <;> norm_num
  have hkernel : 0 ≤ ∑ i, ∑ σ, G.mixing y x i σ * G.kernel i σ j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (G.mixing_nonneg hδ' hδ.le y x i σ) (G.kernel_nonneg i σ j k)
  have hreset : 0 ≤ G.direction j 0 / 2 + 1 / 2 := by
    linarith [(abs_le.mp (G.direction_bound j 0)).1]
  have hdot : -3 * G.correction ≤ 3 * G.correction * (G.direction j ⬝ᵥ G.direction k) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (G.dot_bound j k)).1
      (show 0 ≤ 3 * G.correction by positivity)
    linarith
  have habs : |18 * G.direction k 2 + 6 * G.direction j 0 * G.direction k 2 +
          3 * G.direction j 2 * G.direction k 0| ≤ 27 := by
    have hb (l : Fin n) (d : Fin 3) := G.direction_bound l d
    have hprod (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 :=
      (mul_le_of_le_one_right (abs_nonneg a) hb).trans ha
    have h₁ := (abs_add_le (18 * G.direction k 2) (6 * G.direction j 0 * G.direction k 2))
    have h₂ := abs_add_le (18 * G.direction k 2 + 6 * G.direction j 0 * G.direction k 2)
      (3 * G.direction j 2 * G.direction k 0)
    simp only [abs_mul] at h₁ h₂
    norm_num at h₁ h₂
    linarith only [h₁, h₂, hb k 2, hprod _ _ (hb j 0) (hb k 2),
      hprod _ _ (hb j 2) (hb k 0)]
  have hsign : |Ternary.sign (F := ℝ) y| = 1 := by fin_cases y <;> norm_num [Ternary.sign]
  have hκ : 0 ≤ (κ : ℝ) := by norm_num [κ]
  have hSigned : -(27 * κ * δ ^ 2) ≤ Ternary.sign y * κ * δ ^ 2 *
        (18 * G.direction k 2 + 6 * G.direction j 0 * G.direction k 2 +
          3 * G.direction j 2 * G.direction k 0) := by
    apply (abs_le.mp ?_).1
    simp only [abs_mul, hsign, one_mul, abs_of_nonneg hκ, abs_pow,
      abs_of_nonneg hδ.le]
    calc
      _ ≤ (κ * δ ^ 2) * 27 := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = _ := by ring
  have hcore : 0 < (δ ^ 2 / 2) * (1 + G.direction j 0 / 2) +
      3 * G.correction * (G.direction j ⬝ᵥ G.direction k) +
      Ternary.sign y * κ * δ ^ 2 * (18 * G.direction k 2 +
        6 * G.direction j 0 * G.direction k 2 + 3 * G.direction j 2 * G.direction k 0) := by
    have hfloor := mul_nonneg (show 0 ≤ δ ^ 2 / 2 by positivity) hreset
    unfold κ at hSigned ⊢
    linarith only [hfloor, hdot, hD', hSigned, sq_pos_of_pos hδ]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hβ hdiag) hkernel)
    (mul_pos (G.weight_pos j) hcore)

private theorem branch_column (y : Fin 2) (x : Fin 3) (k : Fin n) :
    ∑ j, G.liftBranch y x j k = 1 / 2 + Ternary.sign y * κ * δ ^ 2 * (18 * G.direction k 2) := by
  classical
  have hdiag : ∑ j : Fin n, (beta δ - 3 * baseline) *
      (if j = k then (1 : ℝ) else 0) = beta δ - 3 * baseline := by
    rw [← Finset.mul_sum]
    simp
  have hk : ∑ j, ∑ i, ∑ σ, G.mixing y x i σ * G.kernel i σ j k = 3 * baseline := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
      ← Finset.mul_sum, G.kernel_sum, mul_one, G.mixing_sum]
    simp
  have hreset : ∑ j, G.weight j * (1 + G.direction j 0 / 2) = 1 := by
    convert G.encode_sum 1 rReset using 1
    apply Finset.sum_congr rfl
    intro j _
    simp [encode, rReset, dotProduct, Fin.sum_univ_three, div_eq_mul_inv]
  have hd : ∑ j, G.weight j * (G.direction j ⬝ᵥ G.direction k) = 0 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, G.center, zero_mul, Finset.sum_const_zero]
  have hsignal : ∑ j, G.weight j * (18 * G.direction k 2 +
      6 * G.direction j 0 * G.direction k 2 + 3 * G.direction j 2 * G.direction k 0) =
      18 * G.direction k 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have h (a b : ℝ) (d : Fin 3) :
        ∑ j, G.weight j * (a * G.direction j d * b) = 0 := by
      simp_rw [show ∀ j : Fin n, G.weight j * (a * G.direction j d * b) =
        (G.weight j * G.direction j d) * (a * b) by intro j; ring,
        ← Finset.sum_mul, G.center, zero_mul]
    rw [h, h, add_zero, add_zero, ← Finset.sum_mul, G.weight_sum, one_mul]
  have hform (j : Fin n) : G.liftBranch y x j k =
      (beta δ - 3 * baseline) * (if j = k then 1 else 0) +
      (∑ i, ∑ σ, G.mixing y x i σ * G.kernel i σ j k) +
      δ ^ 2 / 2 * (G.weight j * (1 + G.direction j 0 / 2)) +
      3 * G.correction * (G.weight j * (G.direction j ⬝ᵥ G.direction k)) +
      (Ternary.sign y * κ * δ ^ 2) * (G.weight j * (18 * G.direction k 2 +
        6 * G.direction j 0 * G.direction k 2 + 3 * G.direction j 2 * G.direction k 0)) := by
    unfold liftBranch
    ring
  simp only [hform, Finset.sum_add_distrib, hdiag, hk, ← Finset.mul_sum, hreset, hd, hsignal,
    mul_zero, mul_one, add_zero]
  unfold beta
  ring

private theorem branch_stochastic (x : Fin 3) (k : Fin n) :
    ∑ y, ∑ j, G.liftBranch y x j k = 1 := by
  simp [G.branch_column, Fin.sum_univ_two, Ternary.sign]
  ring

private def drift (y : Fin 2) (x : Fin 3) (r : Vec) : Vec :=
  fun d => ∑ i, tangent y x i * generator i r d

private theorem mix_coordinate (hρ : G.ρ ≠ 0) (y : Fin 2) (x i : Fin 3)
    (v base skew : ℝ) :
    ∑ σ, G.mixing y x i σ * (v + G.ρ * (base + Ternary.sign σ * rotSin δ * skew)) =
      baseline * (v + G.ρ * base) + δ * tangent y x i * skew := by
  simp [mixing, Fin.sum_univ_two, Ternary.sign, rotSin]
  field_simp
  ring

private theorem mix_action (hρ : G.ρ ≠ 0) (y : Fin 2) (x : Fin 3) (v : ℝ) (r : Vec)
    (j : Fin n) :
    ∑ k, (∑ i, ∑ σ, G.mixing y x i σ * G.kernel i σ j k) * G.encode v r k =
      G.weight j * (3 * baseline * v + baseline * G.ρ * (3 - 2 * rotLoss δ) *
        (G.direction j ⬝ᵥ r) + δ * (G.direction j ⬝ᵥ drift y x r)) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
    mul_assoc, ← Finset.mul_sum]
  have h (i : Fin 3) (σ : Fin 2) :
      (∑ k, G.kernel i σ j k * G.encode v r k) =
        G.weight j * (v + G.ρ * ((G.direction j ⬝ᵥ
          fun d => r d - rotLoss δ * (if d = i then 0 else r d)) +
          Ternary.sign σ * rotSin δ * (G.direction j ⬝ᵥ generator i r))) := by
    unfold encode
    rw [G.kernel_action]
    simp [rotationAt, dotProduct, Fin.sum_univ_three, (G.weight_pos j).ne', hρ]
    ring
  simp_rw [h, mul_left_comm (G.mixing y x _ _) (G.weight j), ← Finset.mul_sum,
    G.mix_coordinate hρ]
  simp [Fin.sum_univ_three, dotProduct, drift, (G.weight_pos j).ne']
  ring

private def branchSpatial (y : Fin 2) (x : Fin 3) (v : ℝ) (r : Vec) : Vec :=
  fun d => beta δ * r d + δ * drift y x r d + δ ^ 2 / 2 * v * rReset d +
    Ternary.sign y * κ * δ ^ 2 * (![2 * r 2, 0, r 0] : Vec) d

private theorem branch_action (hρ : G.ρ ≠ 0) (y : Fin 2) (x : Fin 3)
    (v : ℝ) (r : Vec) (j : Fin n) :
    (G.liftBranch y x *ᵥ G.encode v r) j =
      G.encode (v / 2 + Ternary.sign y * κ * δ ^ 2 * (6 * r 2))
        (branchSpatial (δ := δ) y x v r) j := by
  classical
  have hdiag : ∑ k : Fin n, (beta δ - 3 * baseline) *
      (if j = k then 1 else 0) * G.encode v r k = (beta δ - 3 * baseline) * G.encode v r j := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
    simp
  have hreset : ∑ k, G.weight j * (δ ^ 2 / 2 * (1 + G.direction j 0 / 2)) *
      G.encode v r k = G.weight j * (δ ^ 2 / 2 * (1 + G.direction j 0 / 2)) * v := by
    rw [← Finset.mul_sum, G.encode_sum]
  have hmoment (d : Fin 3) (a : ℝ) :
      ∑ k, (a * G.direction k d) * G.encode v r k = a * (r d / 3) := by
    simp_rw [mul_assoc, mul_comm (G.direction _ d), ← Finset.mul_sum, G.encode_moment]
  have hd : ∑ k, G.weight j * (3 * G.correction * (G.direction j ⬝ᵥ G.direction k)) *
      G.encode v r k = G.weight j * (G.correction * (G.direction j ⬝ᵥ r)) := by
    simp only [dotProduct, Fin.sum_univ_three]
    simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, hmoment]
    ring
  have hb : ∑ k, G.weight j * (Ternary.sign y * κ * δ ^ 2 * (18 * G.direction k 2 +
      6 * G.direction j 0 * G.direction k 2 + 3 * G.direction j 2 * G.direction k 0)) *
      G.encode v r k =
      G.weight j * (Ternary.sign y * κ * δ ^ 2 *
        (6 * r 2 + 2 * G.direction j 0 * r 2 + G.direction j 2 * r 0)) := by
    have hterm (k : Fin n) :
        G.weight j * (Ternary.sign y * κ * δ ^ 2 * (18 * G.direction k 2 +
          6 * G.direction j 0 * G.direction k 2 + 3 * G.direction j 2 * G.direction k 0)) *
            G.encode v r k =
        (G.weight j * (Ternary.sign y * κ * δ ^ 2)) *
         ((18 * G.direction k 2) * G.encode v r k +
           ((6 * G.direction j 0) * G.direction k 2) * G.encode v r k +
           ((3 * G.direction j 2) * G.direction k 0) * G.encode v r k) := by ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hmoment]
    ring
  have hform (k : Fin n) : G.liftBranch y x j k * G.encode v r k =
      (beta δ - 3 * baseline) * (if j = k then 1 else 0) * G.encode v r k +
      (∑ i, ∑ σ, G.mixing y x i σ * G.kernel i σ j k) * G.encode v r k +
      G.weight j * (δ ^ 2 / 2 * (1 + G.direction j 0 / 2)) * G.encode v r k +
      G.weight j * (3 * G.correction * (G.direction j ⬝ᵥ G.direction k)) * G.encode v r k +
      G.weight j * (Ternary.sign y * κ * δ ^ 2 * (18 * G.direction k 2 +
        6 * G.direction j 0 * G.direction k 2 + 3 * G.direction j 2 * G.direction k 0)) *
        G.encode v r k := by unfold liftBranch; ring
  change (∑ k, G.liftBranch y x j k * G.encode v r k) = _
  simp only [hform, Finset.sum_add_distrib, hdiag, hreset, G.mix_action hρ, hd, hb]
  simp [encode, branchSpatial, dotProduct, rReset, Fin.sum_univ_three, correction, beta]
  ring

private theorem arc_action (u : ℝ) (hu : Arc u) (y : Fin 2) (j : Fin n) :
    ∑ x, input δ u x * G.encode
      (1 / 2 + Ternary.sign y * κ * δ ^ 2 * (6 * rArc u 2))
      (branchSpatial (δ := δ) y x 1 (rArc u)) j =
      output δ u y * G.encode 1 (rArc u) j := by
  have hc := conic u (by positivity)
  have hw : w u ≠ 0 := by linarith [(arc_bounds hu).2.2.1]
  have hctl : c u * w u = 1 + t u ^ 2 := div_mul_cancel₀ _ hw
  simp [encode, branchSpatial, beta, rArc, rReset, drift, tangent, generator, output,
    dotProduct, Fin.sum_univ_three, input, Ternary.s, e]
  linear_combination (norm := ring_nf)
    (G.weight j * δ ^ 2 * G.direction j 0 * (-1 / 12 +
      Ternary.sign y * κ * w u / 6)) * hc -
    (G.weight j * δ ^ 2 * (G.direction j 0 + G.direction j 2 * w u) / 12) * hctl

/-- Positive branches, stochastic totals, and exact product return on the
whole conic arc from the six rotation kernels. -/
def exactWitness (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1536) :
    ClassicalWitness (Fin n) (fun u : {u : ℝ // Arc u} => input δ u.val)
      (fun u : {u : ℝ // Arc u} => output δ u.val) where
  state u := G.encode 1 (rArc u.val)
  outcome := G.liftBranch
  state_nonneg u j := (G.state_pos u.val u.property j).le
  state_sum u := G.encode_sum 1 (rArc u.val)
  outcome_nonneg y x j k := (G.branch_pos hδ hδ' y x j k).le
  column_stochastic := G.branch_stochastic
  product_return u y := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [G.branch_action (G.rho_bounds hδ' hδ.le).1.ne']
    exact G.arc_action u.val u.property y j


theorem exactWitness_state_pos (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1536)
    (u : {u : ℝ // Arc u}) (j : Fin n) : 0 < (G.exactWitness hδ hδ').state u j :=
  G.state_pos u.val u.property j

theorem exactWitness_outcome_pos (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1536)
    (y : Fin 2) (x : Fin 3) (j k : Fin n) : 0 < (G.exactWitness hδ hδ').outcome y x j k :=
  G.branch_pos hδ hδ' y x j k

end ConicRotationKernels

/-- A uniform cardinality bound for the six finite rotation kernels. -/
def ConicRotationKernelBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 1536 →
    ∃ n : ℕ, (n : ℝ) ≤ C / δ ^ 2 ∧ Nonempty (ConicRotationKernels n δ)

theorem exactConicLift_of_rotationKernels (h : ConicRotationKernelBound) : ExactConicLift := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun δ hδ hδ' => ?_⟩
  obtain ⟨n, hn, ⟨G⟩⟩ := h δ hδ hδ'
  have hn' : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    subst n
    simpa using G.weight_sum
  exact ⟨n, hn', hn, ⟨G.exactWitness hδ hδ'⟩⟩

#print axioms ConicRotationKernels.exactWitness
#print axioms exactConicLift_of_rotationKernels

end Release010.Approximate
