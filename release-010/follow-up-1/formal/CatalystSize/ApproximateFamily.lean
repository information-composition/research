import CatalystSize.TernaryPositive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # The rational conic experiment of the approximate comparison -/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.Approximate

def t {F : Type*} [Field F] (u : F) : F := (u ^ 2 - 2 * u - 1) / (1 + u ^ 2)
def w {F : Type*} [Field F] (u : F) : F := (1 - 2 * u - u ^ 2) / (1 + u ^ 2)
def c {F : Type*} [Field F] (u : F) : F := (1 + t u ^ 2) / w u
def κ {F : Type*} [Field F] : F := 1 / 1024

def input {F : Type*} [Field F] (δ u : F) (x : Fin 3) : F :=
  1 / 3 + 32 * δ * (![t u + c u, -t u + c u, -2 * c u] : Fin 3 → F) x

def output {F : Type*} [Field F] (δ u : F) (y : Fin 2) : F :=
  1 / 2 - Ternary.sign y * κ * δ ^ 2 * w u

abbrev Arc (u : ℝ) := u ∈ Set.Icc (-(2 / 3 : ℝ)) (-(3 / 5 : ℝ))

theorem conic {F : Type*} [Field F] (u : F) (h : 1 + u ^ 2 ≠ 0) :
    t u ^ 2 + w u ^ 2 = 2 := by
  unfold t w
  field_simp
  ring

theorem arc_bounds {u : ℝ} (hu : Arc u) :
    2 / 5 ≤ t u ∧ t u ≤ 3 / 5 ∧ 1 < w u ∧ w u < 2 ∧ 0 < c u ∧ c u < 2 := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  have hu₂ : u ^ 2 ≤ 4 / 9 := by
    nlinarith [mul_nonneg (show 0 ≤ u + 2 / 3 from by linarith [hu.1])
      (show 0 ≤ 2 / 3 - u from by linarith [hu.2])]
  have hut₁ : 2 / 5 ≤ t u := by
    rw [t, le_div_iff₀ hd]
    nlinarith [sq_nonneg (u + 3 / 5), hu.2]
  have hut₂ : t u ≤ 3 / 5 := by
    rw [t, div_le_iff₀ hd]
    nlinarith [hu.1]
  have huw₁ : 1 < w u := by
    rw [w, lt_div_iff₀ hd]
    nlinarith [hu.2]
  have hconic := conic u hd.ne'
  have huw₂ : w u < 2 := by nlinarith [sq_nonneg (t u)]
  refine ⟨hut₁, hut₂, huw₁, huw₂, div_pos (by positivity) (by linarith), ?_⟩
  rw [c, div_lt_iff₀ (by linarith : 0 < w u)]
  nlinarith [mul_nonneg (show 0 ≤ t u from by linarith)
    (show 0 ≤ 3 / 5 - t u from by linarith)]

theorem input_sum {F : Type*} [Field F] [CharZero F] (δ u : F) :
    ∑ x, input δ u x = 1 := by
  simp [input, Fin.sum_univ_succ]
  ring

theorem output_sum {F : Type*} [Field F] [CharZero F] (δ u : F) :
    ∑ y, output δ u y = 1 := by
  simp [output, Ternary.sign, Fin.sum_univ_succ]

theorem input_floor {δ u : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 1536) (hu : Arc u)
    (x : Fin 3) : 1 / 4 ≤ input δ u x := by
  obtain ⟨ht, ht', _, _, hc, hc'⟩ := arc_bounds hu
  fin_cases x <;> simp [input] <;>
    nlinarith [mul_nonneg hd (show 0 ≤ t u + c u from by linarith),
      mul_nonneg hd (show 0 ≤ 4 - t u + c u from by linarith),
      mul_nonneg hd (show 0 ≤ 2 - c u from by linarith)]

theorem output_floor {δ u : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 1536) (hu : Arc u)
    (y : Fin 2) : 1 / 4 ≤ output δ u y := by
  obtain ⟨_, _, hw, hw', _, _⟩ := arc_bounds hu
  have hδ₂ : δ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hd (show 0 ≤ 1 - δ from by linarith)]
  fin_cases y <;> norm_num [output, Ternary.sign, κ] <;>
    nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ w u from by linarith),
      mul_nonneg (sq_nonneg δ) (show 0 ≤ 2 - w u from by linarith)]

def e (x : Fin 3) : ℝ := (![1 / 192, 1 / 192, -1 / 96] : Fin 3 → ℝ) x

theorem input_s (δ u : ℝ) : ∑ x, input δ u x * Ternary.s x = δ * t u := by
  simp [Fin.sum_univ_succ, input, Ternary.s]
  ring

theorem input_e (δ u : ℝ) : ∑ x, input δ u x * e x = δ * c u := by
  simp [Fin.sum_univ_succ, input, e]
  ring

private def fromEntries (a b c d : Qubit →ₗ[ℂ] ℂ) : Ternary.QubitMap where
  toFun S := !![a S, b S; c S, d S]
  map_add' S T := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r S := by ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem fromEntries_apply (a b c d : Qubit →ₗ[ℂ] ℂ) (S : Qubit) :
    fromEntries a b c d S = !![a S, b S; c S, d S] := rfl

open Ternary (entry)

def K₁ : Ternary.QubitMap :=
  let a := (Complex.I / 2) • (entry 0 1 - entry 1 0)
  let b := (Complex.I / 2) • (entry 0 0 - entry 1 1)
  fromEntries a b (-b) (-a)

def K₂ : Ternary.QubitMap :=
  let a := -(1 / 2 : ℂ) • (entry 0 1 + entry 1 0)
  let b := (1 / 2 : ℂ) • (entry 0 0 - entry 1 1)
  fromEntries a b b (-a)

def B₀ : Ternary.QubitMap :=
  let a := entry 0 0 - entry 1 1
  let b := (1 / 2 : ℂ) • (entry 0 1 + entry 1 0)
  fromEntries ((3 : ℂ) • a + b) a a ((3 : ℂ) • a - b)

/-- The Bloch vector is `(w²/6, tw/6, -w/6)` on the conic. -/
def state (u : ℝ) : Qubit :=
  let v : ℂ := (w u : ℝ)
  let z : ℂ := (t u : ℝ)
  !![1 / 2 - v / 12, (v ^ 2 - Complex.I * z * v) / 12;
     (v ^ 2 + Complex.I * z * v) / 12, 1 / 2 + v / 12]

def total (δ : ℝ) (x : Fin 3) : Ternary.QubitMap :=
  let d : ℂ := δ
  (1 - d ^ 2) • LinearMap.id + d ^ 2 • Ternary.reset +
    d • ((Ternary.s x : ℂ) • K₁ + (e x : ℂ) • K₂)

def branch (δ : ℝ) (y : Fin 2) (x : Fin 3) : Ternary.QubitMap :=
  let d : ℂ := δ
  let k : ℂ := (Ternary.sign y * κ : ℝ)
  (1 / 2 : ℂ) • total δ x + k • (d ^ 2 • B₀ - (d * (Ternary.s x : ℂ)) • Ternary.rotation)

theorem state_trace (u : ℝ) : (state u).trace = 1 := by
  simp [state, Matrix.trace, Fin.sum_univ_succ]
  ring

theorem stationary_pencil {u : ℝ} (hu : Arc u) :
    state u - (((t u : ℝ) : ℂ) • K₁ (state u) + ((c u : ℝ) : ℂ) • K₂ (state u)) = Ternary.sigma := by
  have hw : ((w u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show w u ≠ 0 by linarith [(arc_bounds hu).2.2.1])
  have hconic : ((t u : ℝ) : ℂ) ^ 2 + ((w u : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast conic u (by positivity)
  have hc : ((c u : ℝ) : ℂ) = (1 + ((t u : ℝ) : ℂ) ^ 2) / ((w u : ℝ) : ℂ) := by simp [c]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K₁, K₂, fromEntries_apply, entry, state, Ternary.sigma, hc] <;>
    field_simp <;> ring_nf <;> try simp only [Complex.I_sq] <;> ring_nf
  all_goals linear_combination (norm := ring_nf) (16 * ((w u : ℝ) : ℂ)) * hconic

theorem outcome_pencil (u : ℝ) :
    B₀ (state u) - ((t u : ℝ) : ℂ) • Ternary.rotation (state u) = (-((w u : ℝ) : ℂ)) • state u := by
  have hconic : ((t u : ℝ) : ℂ) ^ 2 + ((w u : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast conic u (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B₀, Ternary.rotation, Ternary.matrixMap_apply, fromEntries_apply, entry, state,
      Matrix.smul_apply] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring_nf
  all_goals linear_combination (norm := ring_nf) ((w u : ℝ) : ℂ) / 12 * hconic

theorem sum_branches (δ : ℝ) (x : Fin 3) : ∑ y, branch δ y x = total δ x := by
  simp [Fin.sum_univ_succ, branch, Ternary.sign, κ]
  module

theorem trace_preserving (δ : ℝ) (x : Fin 3) (S : Qubit) :
    ∑ y, (branch δ y x S).trace = S.trace := by
  have h := LinearMap.congr_fun (sum_branches δ x) S
  rw [LinearMap.sum_apply] at h
  rw [← Matrix.trace_sum, h]
  simp [total, K₁, K₂, fromEntries_apply, Ternary.reset, Ternary.sigma, Matrix.trace,
    Fin.sum_univ_succ]
  ring

/-- The averaged outcome returns the same entire density, separately on both branches. -/
theorem product_return (δ u : ℝ) (hu : Arc u) (y : Fin 2) :
    ∑ x, ((input δ u x : ℝ) : ℂ) • branch δ y x (state u) =
      ((output δ u y : ℝ) : ℂ) • state u := by
  let H := state u
  let d : ℂ := δ
  let k : ℂ := (Ternary.sign y * κ : ℝ)
  let p (x : Fin 3) : ℂ := (input δ u x : ℝ)
  have hp : ∑ x, p x = 1 := by dsimp [p]; exact_mod_cast input_sum δ u
  have hs : ∑ x, p x * (Ternary.s x : ℂ) = d * ((t u : ℝ) : ℂ) := by
    dsimp [p, d]; exact_mod_cast input_s δ u
  have he : ∑ x, p x * (e x : ℂ) = d * ((c u : ℝ) : ℂ) := by
    dsimp [p, d]; exact_mod_cast input_e δ u
  have hr : Ternary.reset H = Ternary.sigma := by simp [Ternary.reset, H, state_trace]
  have hb (x : Fin 3) : branch δ y x H =
      ((1 - d ^ 2) / 2) • H + (d ^ 2 / 2) • Ternary.sigma +
      (d / 2) • ((Ternary.s x : ℂ) • K₁ H) + (d / 2) • ((e x : ℂ) • K₂ H) +
      (k * d ^ 2) • B₀ H - (k * d) • ((Ternary.s x : ℂ) • Ternary.rotation H) := by
    simp only [branch, total, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hr, d, k]
    module
  have ho : ((output δ u y : ℝ) : ℂ) = 1 / 2 - k * d ^ 2 * ((w u : ℝ) : ℂ) := by
    simp only [output, k, d]
    push_cast
    ring
  change ∑ x, p x • branch δ y x H = ((output δ u y : ℝ) : ℂ) • H
  simp only [hb, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [smul_comm (p _) ((1 - d ^ 2) / 2), smul_comm (p _) (d ^ 2 / 2),
    smul_comm (p _) (d / 2), smul_comm (p _) (k * d ^ 2), smul_comm (p _) (k * d),
    ← Finset.smul_sum, smul_smul, ← Finset.sum_smul, hp, hs, he, one_smul]
  have hσ : Ternary.sigma = H - (((t u : ℝ) : ℂ) • K₁ H + ((c u : ℝ) : ℂ) • K₂ H) :=
    (stationary_pencil hu).symm
  have hB : B₀ H = (-((w u : ℝ) : ℂ)) • H + ((t u : ℝ) : ℂ) • Ternary.rotation H :=
    sub_eq_iff_eq_add.mp (outcome_pencil u)
  rw [ho, hσ, hB]
  module

private def rect (r c : ℝ) : ℂ := (r : ℂ) + (c : ℂ) * Complex.I

@[simp] private theorem re_rect (r c : ℝ) : (rect r c).re = r := by
  simp [rect, Complex.add_re, Complex.mul_re]

@[simp] private theorem im_rect (r c : ℝ) : (rect r c).im = c := by
  simp [rect, Complex.add_im, Complex.mul_im]

private theorem conj_rect (r c : ℝ) : star (rect r c) = rect r (-c) := by
  apply Complex.ext <;> simp

private theorem star_two : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  change star (2 : ℂ) = 2
  apply Complex.ext <;> norm_num

private def choiCoordinates (δ a b c k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let v := b + k * δ / 2
  !![rect (2 - 13 * δ ^ 2 / 8) 0, rect (δ / 8 + v) a, rect (δ / 8 - v) a, rect (6 * k * δ) (2 * c);
     rect (δ / 8 + v) (-a), rect (3 / 16 + 3 * k) 0, 0, rect (1 / 8 + 3 * k / 2) 0;
     rect (δ / 8 - v) (-a), 0, rect (3 / 16 - 3 * k) 0, rect (-1 / 8 + 3 * k / 2) 0;
     rect (6 * k * δ) (-(2 * c)), rect (1 / 8 + 3 * k / 2) 0, rect (-1 / 8 + 3 * k / 2) 0, rect (3 / 8) 0]

private def choiScale (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 0, 0, (δ : ℂ) / 2;
     0, δ, 0, 0;
     0, 0, δ, 0;
     1 / 2, 0, 0, -(δ : ℂ) / 2]

private def weightedBranch (δ a b c k : ℝ) : Ternary.QubitMap :=
  let d : ℂ := δ
  ((1 - d ^ 2) / 2) • LinearMap.id + (d ^ 2 / 2) • Ternary.reset +
    (d * (a : ℂ)) • K₁ + (d * (b : ℂ)) • K₂ +
    (d * (c : ℂ)) • Ternary.rotation + (d ^ 2 * (k : ℂ)) • B₀

set_option maxHeartbeats 2000000 in
private theorem weighted_choi (δ a b c k : ℝ) :
    (choi (weightedBranch δ a b c k) - ((δ : ℂ) ^ 2 / 16) • 1).submatrix
      (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm =
      choiScale δ * choiCoordinates δ a b c k * (choiScale δ)ᴴ := by
  have he : (⇑(finProdFinEquiv (m := 2) (n := 2)).symm) =
      (![ (0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × Fin 2) := by
    funext i
    fin_cases i <;> rfl
  have htrace (i j : Fin 2) : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.trace, Fin.sum_univ_succ, Matrix.single_apply]
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [choi, Matrix.submatrix, weightedBranch, choiScale, choiCoordinates, Matrix.one_apply,
      rect, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Ternary.reset,
      Ternary.rotation, K₁, K₂, B₀, Ternary.matrixMap_apply, fromEntries_apply, entry, Ternary.sigma,
      htrace, Matrix.single_apply, Complex.star_def, star_two] <;> ring

private theorem psd_of_row_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ (A i i).re) : A.PosSemidef := by
  apply hA.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  change 0 ≤ hA.eigenvalues j
  have hEig : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues j : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := ⇑(hA.eigenvectorBasis j))
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hA.mulVec_eigenvectorBasis j
    · intro hzero
      apply hA.eigenvectorBasis.toBasis.ne_zero j
      exact WithLp.ofLp_injective 2 hzero
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hEig
  rw [mem_closedBall_iff_norm'] at hi
  have hr := (Complex.abs_re_le_norm (A i i - (hA.eigenvalues j : ℂ))).trans hi
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith [(abs_le.mp (hr.trans (h i))).2]

private def choiBounds : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 32, 1 / 32, 1 / 32;
     1 / 32, 0, 0, 1 / 7;
     1 / 32, 0, 0, 1 / 7;
     1 / 32, 1 / 7, 1 / 7, 0]

private theorem coordinates_psd {δ a b c k : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 1536)
    (ha : |a| ≤ 1 / 128) (hb : |b| ≤ 1 / 192) (hc : |c| ≤ 1 / 65536)
    (hk : |k| ≤ 1 / 1024) : (choiCoordinates δ a b c k).PosSemidef := by
  have hnorm (x y : ℝ) : ‖rect x y‖ ≤ |x| + |y| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (rect x y)
  have hkd : |k| * δ ≤ (1 / 1024 : ℝ) * (1 / 1536) :=
    mul_le_mul hk hd' hd (by positivity)
  have huv : |b + k * δ / 2| ≤ 1 / 192 + 1 / (2 * 1024 * 1536) := by
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_mul, abs_of_nonneg hd]
    norm_num at hkd ⊢
    linarith
  have hplus : |δ / 8 + (b + k * δ / 2)| + |a| ≤ 1 / 32 := by
    have hh := abs_add_le (δ / 8) (b + k * δ / 2)
    rw [abs_of_nonneg (div_nonneg hd (by norm_num))] at hh
    linarith
  have hminus : |δ / 8 - (b + k * δ / 2)| + |a| ≤ 1 / 32 := by
    have hh := abs_add_le (δ / 8) (-(b + k * δ / 2))
    rw [← sub_eq_add_neg, abs_neg] at hh
    rw [abs_of_nonneg (div_nonneg hd (by norm_num))] at hh
    linarith
  have hcross : |6 * k * δ| + |2 * c| ≤ 1 / 32 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd]
    norm_num
    linarith
  have hr (x : ℝ) (hx : |x| = 1 / 8) : |x + 3 * k / 2| ≤ 1 / 7 := by
    apply (abs_add_le _ _).trans
    rw [hx, abs_div, abs_mul]
    norm_num
    linarith
  have hoff (i j : Fin 4) (hij : i ≠ j) :
      ‖choiCoordinates δ a b c k i j‖ ≤ choiBounds i j := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      simp [choiCoordinates, choiBounds] <;>
        refine (hnorm _ _).trans ?_ <;> try simp only [abs_neg, abs_zero, add_zero]
      all_goals first
        | simpa only [one_div] using hplus
        | simpa only [one_div] using hminus
        | simpa only [one_div] using hcross
        | simpa only [one_div] using hr (1 / 8) (by norm_num)
        | simpa only [one_div] using hr (-1 / 8) (by norm_num)
  apply psd_of_row_bound
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [choiCoordinates, conj_rect]
  · intro i
    refine (Finset.sum_le_sum fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm).trans ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [choiBounds, choiCoordinates, Fin.sum_univ_succ] <;>
      nlinarith [(abs_le.mp hk).1, (abs_le.mp hk).2, mul_le_mul_of_nonneg_right hd' hd]

/-- All six branches satisfy the quantitative Choi floor throughout the tuning interval. -/
theorem branch_choi_floor {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 1536)
    (y : Fin 2) (x : Fin 3) :
    (choi (branch δ y x) - ((δ : ℂ) ^ 2 / 16) • 1).PosSemidef := by
  let k : ℝ := Ternary.sign y * κ
  let a := Ternary.s x / 2
  let b := e x / 2
  let c := -k * Ternary.s x
  have hbranch : branch δ y x = weightedBranch δ a b c k := by
    simp only [branch, total, weightedBranch, k, a, b, c]
    push_cast
    module
  have ha : |a| ≤ 1 / 128 := by fin_cases x <;> norm_num [a, Ternary.s]
  have hb : |b| ≤ 1 / 192 := by fin_cases x <;> norm_num [b, e]
  have hc : |c| ≤ 1 / 65536 := by fin_cases x <;> fin_cases y <;> norm_num [c, k, κ, Ternary.s, Ternary.sign]
  have hk : |k| ≤ 1 / 1024 := by fin_cases y <;> norm_num [k, κ, Ternary.sign]
  rw [hbranch, ← Matrix.posSemidef_submatrix_equiv (finProdFinEquiv (m := 2) (n := 2)).symm,
    weighted_choi]
  exact (coordinates_psd hd hd' ha hb hc hk).mul_mul_conjTranspose_same _

theorem branch_choi_psd {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 1536)
    (y : Fin 2) (x : Fin 3) : (choi (branch δ y x)).PosSemidef := by
  have h : ((((δ ^ 2 / 16 : ℝ) : ℂ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simpa only [Complex.ofReal_re] using (show 0 ≤ δ ^ 2 / 16 by positivity), rfl⟩)
  push_cast at h
  simpa using (branch_choi_floor hd hd' y x).add h

/-- In matrix order the stationary qubit is bounded below by `I/4`. -/
theorem state_floor {u : ℝ} (hu : Arc u) :
    (state u - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef := by
  let v := w u
  let a : ℝ := 1 / 4 - v / 12
  let b : ℝ := 1 / 4 + v / 12
  let z := rect (v ^ 2 / 12) (-t u * v / 12)
  have ha : 0 < a := by dsimp [a, v]; linarith [(arc_bounds hu).2.2.2.1]
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hconic : t u ^ 2 + v ^ 2 = 2 := conic u (by positivity)
  have hz : Complex.normSq z = v ^ 2 / 72 := by
    rw [Complex.normSq_apply, re_rect, im_rect]
    linear_combination (norm := ring_nf) v ^ 2 / 144 * hconic
  have hab : 0 ≤ b - Complex.normSq z / a := by
    rw [sub_nonneg, div_le_iff₀ ha, hz]
    dsimp [a, b]
    nlinarith [sq_nonneg (t u)]
  let r : Fin 2 → ℂ := ![1, star z / (a : ℂ)]
  let q : Fin 2 → ℂ := ![0, (b - Complex.normSq z / a : ℝ)]
  have hq : (Matrix.diagonal q).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact le_rfl
    · exact Complex.nonneg_iff.mpr ⟨hab, rfl⟩
  have hr : ((a : ℂ) • Matrix.vecMulVec r (star r)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star r).smul (Complex.nonneg_iff.mpr ⟨ha.le, rfl⟩)
  have hf : state u - (1 / 4 : ℂ) • (1 : Qubit) = !![(a : ℂ), z; star z, (b : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [state, Matrix.one_apply, a, b, v, z, conj_rect, rect] <;> push_cast <;> ring
  rw [hf]
  convert hr.add hq using 1
  ext i j
  have hc : star ((a : ℝ) : ℂ) = (a : ℂ) := by simp
  have hmul : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec, Matrix.diagonal_apply, r, q, hc, haC] <;>
    push_cast <;> field_simp <;> linear_combination hmul.symm

theorem state_posDef {u : ℝ} (hu : Arc u) : (state u).PosDef := by
  have hI : ((1 / 4 : ℂ) • (1 : Qubit)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num [Complex.lt_def])
  simpa using (Matrix.PosDef.posSemidef_add (state_floor hu) hI)

def quantumWitness {I : Type*} (u : I → ℝ) (hu : ∀ i, Arc (u i)) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 1536) :
    FaithfulQubitWitness (fun i => input δ (u i)) (fun i => output δ (u i)) where
  state i := state (u i)
  outcome := branch δ
  state_pos i := state_posDef (hu i)
  state_trace i := state_trace (u i)
  completely_positive y x := branch_choi_psd hd hd' y x
  trace_preserving := trace_preserving δ
  product_return i y := product_return δ (u i) (hu i) y

#print axioms stationary_pencil
#print axioms outcome_pencil
#print axioms product_return
#print axioms trace_preserving
#print axioms branch_choi_floor
#print axioms state_floor
#print axioms quantumWitness

end Release010.Approximate
