import CatalystSize.ApproximateFamily

/-! # The rare-input qubit experiment -/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.Sharp

def κ {F : Type*} [Field F] : F := 1 / 4096
def μ {F : Type*} [Field F] : F := 1 / 64
def M : ℕ := 1024
def d {F : Type*} [Field F] : F := 1 / (10^6 * 1024)
def η {F : Type*} [Field F] : F := 1 / 16

def D {F : Type*} [Field F] (z : F) : F := z^2 * (1 - 2*z^2)
def u {F : Type*} [Field F] (z : F) : F := 2*z*(1+z^2) / D z
def v {F : Type*} [Field F] (z : F) : F := (2-z^2) / D z
def h {F : Type*} [Field F] (z : F) : F := 2*(1+z^2)^2 / D z
def ψ {F : Type*} [Field F] (z : F) : F := 2*z*(1-z^2) / D z

def input {F : Type*} [Field F] (δ z : F) (j : Fin 3) : F :=
  ![(1-2*δ^2*v z + δ*u z/μ)/2, (1-2*δ^2*v z - δ*u z/μ)/2, 2*δ^2*v z] j

def output {F : Type*} [Field F] (δ z : F) (y : Fin 2) : F :=
  1/2 + Ternary.sign y * κ * δ^2 * h z

abbrev J₀ := Set.Icc (1/5 : ℝ) (3/10)

theorem input_sum {F : Type*} [Field F] [CharZero F] (δ z : F) :
    ∑ j, input δ z j = 1 := by
  simp [input, Fin.sum_univ_succ]
  ring

theorem output_sum {F : Type*} [Field F] [CharZero F] (δ z : F) :
    ∑ y, output δ z y = 1 := by
  simp [output, Ternary.sign, Fin.sum_univ_two]
  ring

theorem D_pos {z : ℝ} (hz : z ∈ J₀) : 0 < D z := by
  have hz₁ := hz.1
  have hz₂ := hz.2
  have hh : z^2 ≤ 9/100 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz₂) (show 0 ≤ 3/10+z by linarith)]
  exact mul_pos (by positivity) (by linarith)

theorem arc_bounds {z : ℝ} (hz : z ∈ J₀) :
    0 < u z ∧ u z < 14 ∧ 0 < v z ∧ v z < 62 ∧ 0 < h z ∧ h z < 73 := by
  have hz₁ := hz.1
  have hz₂ := hz.2
  have hzpos : 0 < z := by linarith
  have hzsq₀ : 1/25 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz₁) (show 0 ≤ z+1/5 by linarith)]
  have hzsq₁ : z^2 ≤ 9/100 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz₂) (show 0 ≤ 3/10+z by linarith)]
  have he : (41:ℝ)/50 ≤ 1-2*z^2 := by linarith
  have hd : (41:ℝ)/1250 ≤ D z := by
    convert mul_le_mul hzsq₀ he (by norm_num) (sq_nonneg z) using 1
    norm_num [D]
  have hu : u z = 2*(1+z^2)/(z*(1-2*z^2)) := by
    unfold u D
    field_simp [hzpos.ne', show 1-2*z^2 ≠ 0 by linarith]
  have hzD : (41:ℝ)/250 ≤ z*(1-2*z^2) := by
    convert mul_le_mul hz₁ he (by norm_num) hzpos.le using 1
    norm_num
  refine ⟨by unfold u; exact div_pos (by positivity) (D_pos hz), ?_,
    div_pos (by linarith) (D_pos hz), ?_, div_pos (by positivity) (D_pos hz), ?_⟩
  · rw [hu, div_lt_iff₀ (by linarith)]
    linarith
  · rw [v, div_lt_iff₀ (D_pos hz)]
    linarith
  · rw [h, div_lt_iff₀ (D_pos hz)]
    have hs : (1+z^2)^2 ≤ (109/100)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith

theorem input_pos {δ z : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ d) (hz : z ∈ J₀)
    (j : Fin 3) : 0 < input δ z j := by
  obtain ⟨hu, hu', hv, hv', _, _⟩ := arc_bounds hz
  have hd : δ ≤ 1/10000 := by norm_num [d] at hδ' ⊢; linarith
  have hs : δ^2 ≤ (1/10000)^2 := pow_le_pow_left₀ hδ.le hd _
  have huδ := mul_le_mul hd hu'.le hu.le (by norm_num)
  have hvδ := mul_le_mul hs hv'.le hv.le (by norm_num)
  have hpos := mul_pos hδ hu
  fin_cases j <;> norm_num [input, μ] <;> first | positivity | linarith

theorem output_floor {δ z : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ d) (hz : z ∈ J₀)
    (y : Fin 2) : 1/4 ≤ output δ z y := by
  obtain ⟨_, _, _, _, hh, hh'⟩ := arc_bounds hz
  have hd : δ ≤ 1 := by norm_num [d] at hδ' ⊢; linarith
  have hs : δ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ hd 2
  have hb := mul_le_mul hs hh'.le hh.le (by norm_num)
  have hp := mul_nonneg (sq_nonneg δ) hh.le
  fin_cases y <;> norm_num [output, κ, Ternary.sign] <;> linarith

private def fromEntries (a b c e : Qubit →ₗ[ℂ] ℂ) : Ternary.QubitMap where
  toFun S := !![a S, b S; c S, e S]
  map_add' S T := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r S := by ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem fromEntries_apply (a b c e : Qubit →ₗ[ℂ] ℂ) (S : Qubit) :
    fromEntries a b c e S = !![a S, b S; c S, e S] := rfl

open Ternary (entry)

private def traceEntry : Qubit →ₗ[ℂ] ℂ := entry 0 0 + entry 1 1
private def Xentry : Qubit →ₗ[ℂ] ℂ := entry 0 1 + entry 1 0

private def reset (r : ℂ) : Ternary.QubitMap :=
  fromEntries ((1/2 : ℂ) • traceEntry) ((r/2) • traceEntry)
    ((r/2) • traceEntry) ((1/2 : ℂ) • traceEntry)

private def rot : Ternary.QubitMap :=
  fromEntries 0 ((-Complex.I) • entry 0 1) (Complex.I • entry 1 0) 0

private def boost : Ternary.QubitMap :=
  let a := (Complex.I/2) • (entry 0 1 - entry 1 0)
  let b := (-Complex.I/2) • traceEntry
  fromEntries a b (-b) a

private def pencil (c : ℂ) : Ternary.QubitMap :=
  let a := c • traceEntry - (47/8 : ℂ) • Xentry
  let b := (1/8 : ℂ) • traceEntry
  fromEntries a b b a

private def B₀ := pencil (-(63/32 : ℂ))
private def Bᵥ := pencil (63/32 : ℂ)

private def rare (j : Fin 3) : ℂ := ![0,0,1/2] j

def state (z : ℝ) : Qubit :=
  let w : ℂ := z
  let a := (1-w^2)/(8*(1+w^2))
  let b := w/(8*(1+w^2))
  !![1/2, a-Complex.I*b; a+Complex.I*b, 1/2]

def total (δ : ℝ) (j : Fin 3) : Ternary.QubitMap :=
  let D' : ℂ := δ
  (1-D'^2-rare j) • LinearMap.id + D'^2 • reset (-1/4) +
    rare j • reset (1/4) + (D' * (Ternary.s j : ℂ)) • rot

def branch (δ : ℝ) (y : Fin 2) (j : Fin 3) : Ternary.QubitMap :=
  let D' : ℂ := δ
  let k : ℂ := (Ternary.sign y * κ : ℝ)
  (1/2 : ℂ) • total δ j + k •
    (D'^2 • B₀ + rare j • Bᵥ + (D' * (Ternary.s j : ℂ) / 4) • boost)

theorem state_trace (z : ℝ) : (state z).trace = 1 := by
  norm_num [state, Matrix.trace, Fin.sum_univ_two]

theorem sum_branches (δ : ℝ) (j : Fin 3) : ∑ y, branch δ y j = total δ j := by
  simp [Fin.sum_univ_two, branch, Ternary.sign, κ]
  module

theorem trace_preserving (δ : ℝ) (j : Fin 3) (S : Qubit) :
    ∑ y, (branch δ y j S).trace = S.trace := by
  have h := LinearMap.congr_fun (sum_branches δ j) S
  rw [LinearMap.sum_apply] at h
  rw [← Matrix.trace_sum, h]
  simp [total, reset, rot, traceEntry, fromEntries_apply, entry, Matrix.trace,
    Fin.sum_univ_two]
  ring

private theorem stationary_pencil {z : ℝ} (hz : z ∈ J₀) :
    reset (-1/4) (state z) + ((v z : ℝ) : ℂ) • reset (1/4) (state z) +
      ((u z : ℝ) : ℂ) • rot (state z) = (1 + ((v z : ℝ) : ℂ)) • state z := by
  have hD : D z ≠ 0 := (D_pos hz).ne'
  have hD' : D (z : ℂ) ≠ 0 := by unfold D at hD ⊢; exact_mod_cast hD
  have hu : ((u z : ℝ) : ℂ) = u (z : ℂ) := by push_cast [u, D]; rfl
  have hv : ((v z : ℝ) : ℂ) = v (z : ℂ) := by push_cast [v, D]; rfl
  have hf : 1+(z : ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+z^2 ≠ 0 by positivity)
  rw [hu, hv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reset, rot, fromEntries_apply, traceEntry, entry, state, u, v,
      Matrix.smul_apply] <;>
    field_simp <;> ring_nf <;> try simp only [Complex.I_sq]
  all_goals
    simp [D]
    ring

private theorem outcome_pencil {z : ℝ} (hz : z ∈ J₀) :
    B₀ (state z) + ((v z : ℝ) : ℂ) • Bᵥ (state z) + (((u z : ℝ) : ℂ)/4) • boost (state z) =
      ((h z : ℝ) : ℂ) • state z := by
  have hD : D z ≠ 0 := (D_pos hz).ne'
  have hD' : D (z : ℂ) ≠ 0 := by unfold D at hD ⊢; exact_mod_cast hD
  have hu : ((u z : ℝ) : ℂ) = u (z : ℂ) := by push_cast [u, D]; rfl
  have hv : ((v z : ℝ) : ℂ) = v (z : ℂ) := by push_cast [v, D]; rfl
  have hh : ((h z : ℝ) : ℂ) = h (z : ℂ) := by push_cast [h, D]; rfl
  have hf : 1+(z : ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+z^2 ≠ 0 by positivity)
  rw [hu, hv, hh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B₀, Bᵥ, pencil, boost, fromEntries_apply, traceEntry, Xentry, entry, state, u, v, h,
      Matrix.smul_apply] <;>
    field_simp <;> ring_nf <;> try simp only [Complex.I_sq]
  all_goals
    simp [D]
    ring

theorem product_return (δ z : ℝ) (hz : z ∈ J₀) (y : Fin 2) :
    ∑ j, ((input δ z j : ℝ) : ℂ) • branch δ y j (state z) =
      ((output δ z y : ℝ) : ℂ) • state z := by
  let H := state z
  let a : ℂ := δ
  let k : ℂ := (Ternary.sign y * κ : ℝ)
  let p (j : Fin 3) : ℂ := (input δ z j : ℝ)
  have hp : ∑ j, p j = 1 := by dsimp [p]; exact_mod_cast input_sum δ z
  have hr : ∑ j, p j * rare j = a^2 * ((v z : ℝ) : ℂ) := by
    simp [p, a, rare, input, Fin.sum_univ_succ]
    ring
  have hs : ∑ j, p j * (Ternary.s j : ℂ) = a * ((u z : ℝ) : ℂ) := by
    simp [p, a, input, μ, Ternary.s, Fin.sum_univ_succ]
    ring
  let R := (1/2 : ℂ) • (reset (1/4) H - H) + k • Bᵥ H
  let K := (a/2) • rot H + (k*a/4) • boost H
  have hbranch (j : Fin 3) : branch δ y j H =
      ((1-a^2)/2) • H + (a^2/2) • reset (-1/4) H +
      (rare j) • R + (Ternary.s j : ℂ) • K +
      (k*a^2) • B₀ H := by
    simp only [branch, total, LinearMap.id_apply, LinearMap.add_apply, LinearMap.smul_apply, H, a, k, R, K]
    module
  change ∑ j, p j • branch δ y j H = _
  simp only [hbranch, smul_add, Finset.sum_add_distrib]
  simp_rw [smul_comm (p _) ((1-a^2)/2), smul_comm (p _) (a^2/2),
    smul_comm (p _) (k*a^2), ← Finset.smul_sum, smul_smul, ← Finset.sum_smul, hp, hr, hs, one_smul]
  have hstat := stationary_pencil hz
  have hout := outcome_pencil hz
  change reset (-1/4) H + ((v z : ℝ) : ℂ) • reset (1/4) H + ((u z : ℝ) : ℂ) • rot H =
    (1 + ((v z : ℝ) : ℂ)) • H at hstat
  change B₀ H + ((v z : ℝ) : ℂ) • Bᵥ H + (((u z : ℝ) : ℂ)/4) • boost H = ((h z : ℝ) : ℂ) • H at hout
  have he : reset (-1/4) H = (1+((v z : ℝ) : ℂ)) • H - ((u z : ℝ) : ℂ) • rot H -
      ((v z : ℝ) : ℂ) • reset (1/4) H := by rw [← hstat]; abel
  have hb : B₀ H = ((h z : ℝ) : ℂ) • H - (((u z : ℝ) : ℂ)/4) • boost H - ((v z : ℝ) : ℂ) • Bᵥ H := by
    rw [← hout]; abel
  have ho : ((output δ z y : ℝ) : ℂ) = 1/2 + k*a^2*((h z : ℝ) : ℂ) := by
    simp [output, a, k]
  dsimp only [R, K]
  rw [he, hb, ho]
  module

private def rect (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

@[simp] private theorem re_rect (a b : ℝ) : (rect a b).re = a := by
  simp [rect, Complex.add_re, Complex.mul_re]

@[simp] private theorem im_rect (a b : ℝ) : (rect a b).im = b := by
  simp [rect, Complex.add_im, Complex.mul_im]

private theorem conj_rect (a b : ℝ) : star (rect a b) = rect a (-b) := by
  apply Complex.ext <;> simp

private theorem rect_bound (a b : ℝ) : ‖rect a b‖ ≤ |a| + |b| := by
  simpa using Complex.norm_le_abs_re_add_abs_im (rect a b)

private theorem psd_of_row_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ (A i i).re) : A.PosSemidef := by
  apply hA.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  change 0 ≤ hA.eigenvalues j
  have hEig : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues j : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ⇑(hA.eigenvectorBasis j))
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

private def scale (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, 0, 0, (δ : ℂ)/2; 0, δ, 0, 0; 0, 0, δ, 0; 1/2, 0, 0, -(δ : ℂ)/2]

private def commonChoi (δ a b k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c := -(23*δ*k)/4-δ/16
  let r := 6*k-1/16
  let diag := 1/4-63*k/32
  !![rect (2-3*δ^2/2-63*δ^2*k/16) 0, rect c (-b), rect c b, rect 0 (2*a);
     rect c b, rect diag 0, 0, rect r 0;
     rect c (-b), 0, rect diag 0, rect (-r) 0;
     rect 0 (-(2*a)), rect r 0, rect (-r) 0, rect (1/2-63*k/16) 0]

private def rareChoi (δ k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let diag := -63*δ^2*k/32+63*k/64
  let l := δ^2/4+1/8
  let a := δ^2*k/8-δ^2/16+k/16+1/32
  let b := -(47*(δ^2*k))/8-47*k/16
  let c := 1/4-δ^2/2
  !![rect (diag+1/2-l) 0, rect a 0, rect b 0, rect c 0;
     rect a 0, rect (diag+l) 0, 0, rect b 0;
     rect b 0, 0, rect (diag+l) 0, rect a 0;
     rect c 0, rect b 0, rect a 0, rect (diag+1/2-l) 0]

private def weightedBranch (δ a b k w : ℝ) : Ternary.QubitMap :=
  let e : ℂ := δ
  let f : ℂ := w
  ((1-e^2-f)/2) • LinearMap.id + (e^2/2) • reset (-1/4) +
    (f/2) • reset (1/4) + (e*(a : ℂ)) • rot + (e*(b : ℂ)) • boost +
    ((k : ℂ)*e^2) • B₀ + ((k : ℂ)*f) • Bᵥ

private abbrev indices := (finProdFinEquiv (m := 2) (n := 2)).symm

private theorem indices_table : (⇑indices) =
    (![ (0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × Fin 2) := by
  funext i
  fin_cases i <;> rfl

private theorem star_two : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  change star (2 : ℂ) = 2
  apply Complex.ext <;> norm_num

set_option maxHeartbeats 2000000 in
private theorem common_choi_eq (δ a b k : ℝ) :
    (choi (weightedBranch δ a b k 0)).submatrix indices indices =
      scale δ * commonChoi δ a b k * (scale δ)ᴴ := by
  rw [indices_table]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [choi, Matrix.submatrix, weightedBranch, scale, commonChoi,
      rect, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, reset,
      rot, boost, B₀, Bᵥ, pencil, traceEntry, Xentry, fromEntries_apply, entry,
      Matrix.single_apply, Complex.star_def, star_two] <;> ring

set_option maxHeartbeats 2000000 in
private theorem rare_choi_eq (δ k : ℝ) :
    (choi (weightedBranch δ 0 0 k (1/2))).submatrix indices indices = rareChoi δ k := by
  rw [indices_table]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [choi, Matrix.submatrix, weightedBranch, rareChoi,
      rect, reset, rot, boost, B₀, Bᵥ, pencil, traceEntry, Xentry, fromEntries_apply, entry,
      Matrix.single_apply, Complex.star_def, star_two] <;> ring

private def commonBounds : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1/64, 1/64, 1/64; 1/64, 0, 0, 1/8;
     1/64, 0, 0, 1/8; 1/64, 1/8, 1/8, 0]

private theorem common_psd {δ a b k : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/100)
    (ha : |a| ≤ 1/128) (hb : |b| ≤ 1/1024) (hk : |k| ≤ 1/4096) :
    (commonChoi δ a b k).PosSemidef := by
  have hδk := mul_le_mul hδ' hk (abs_nonneg k) (by norm_num)
  have hδsq : δ^2 ≤ (1/100)^2 := pow_le_pow_left₀ hδ hδ' 2
  have hdsk := mul_le_mul hδsq hk (abs_nonneg k) (by positivity)
  have hdsk' := le_trans (le_abs_self (δ^2*k)) (show |δ^2*k| ≤ _ by
    simpa [abs_mul, abs_of_nonneg (sq_nonneg δ)] using hdsk)
  have hcross : |-(23*δ*k)/4-δ/16| + |b| ≤ 1/64 := by
    have hh := abs_sub_le (-(23*δ*k)/4) 0 (δ/16)
    simp [abs_div, abs_mul, abs_of_nonneg hδ] at hh
    linarith
  have hr : |6*k-1/16| ≤ 1/8 := by
    have hh := abs_sub_le (6*k) 0 (1/16)
    norm_num [abs_mul] at hh
    linarith
  have hr' : |1/16-6*k| ≤ 1/8 := by rw [abs_sub_comm]; exact hr
  have hoff (i j : Fin 4) (hij : i ≠ j) :
      ‖commonChoi δ a b k i j‖ ≤ commonBounds i j := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      simp [commonChoi, commonBounds] <;>
        refine (rect_bound _ _).trans ?_ <;> try simp only [abs_neg, abs_zero, add_zero, zero_add]
      all_goals first
        | simpa only [one_div] using hcross
        | simpa only [one_div] using hr
        | simpa only [one_div] using hr'
        | rw [abs_mul]; norm_num; linarith
  apply psd_of_row_bound
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [commonChoi, conj_rect]
  · intro i
    refine (Finset.sum_le_sum fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm).trans ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;>
      norm_num [commonBounds, commonChoi, Fin.sum_univ_succ] <;>
      linarith [(abs_le.mp hk).2]

private def rareBounds : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1/24, 1/128, 1/4; 1/24, 0, 0, 1/128;
     1/128, 0, 0, 1/24; 1/4, 1/128, 1/24, 0]

private theorem rare_psd {δ k : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/100)
    (hk : |k| ≤ 1/4096) : (rareChoi δ k).PosSemidef := by
  have hδsq : δ^2 ≤ (1/100)^2 := pow_le_pow_left₀ hδ hδ' 2
  have hdsk := mul_le_mul hδsq hk (abs_nonneg k) (by positivity)
  have hdsk' : |δ^2*k| ≤ (1/100)^2*(1/4096) := by
    simpa [abs_mul, abs_of_nonneg (sq_nonneg δ)] using hdsk
  have ha : |δ^2*k/8-δ^2/16+k/16+1/32| ≤ 1/24 := by
    have hh := abs_add_le (δ^2*k/8-δ^2/16+k/16) (1/32)
    have hi := abs_add_le (δ^2*k/8-δ^2/16) (k/16)
    have hj := abs_sub_le (δ^2*k/8) 0 (δ^2/16)
    simp only [sub_zero, zero_sub, abs_neg] at hj
    rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg δ)] at hj
    rw [abs_div] at hi
    norm_num at hh hi hj
    linarith
  have hb : |-(47*(δ^2*k))/8-47*k/16| ≤ 1/128 := by
    have hh := abs_sub_le (-(47*(δ^2*k))/8) 0 (47*k/16)
    simp only [sub_zero, zero_sub, abs_neg, abs_div] at hh
    rw [abs_mul (47 : ℝ), abs_mul (47 : ℝ)] at hh
    norm_num at hh
    linarith
  have hc : |1/4-δ^2/2| ≤ 1/4 := by
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg δ]
  have hoff (i j : Fin 4) (hij : i ≠ j) :
      ‖rareChoi δ k i j‖ ≤ rareBounds i j := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      simp [rareChoi, rareBounds] <;>
        refine (rect_bound _ _).trans ?_ <;> simp only [abs_zero, add_zero]
      all_goals first
        | simpa only [one_div] using ha
        | simpa only [one_div] using hb
        | simpa only [one_div] using hc
  apply psd_of_row_bound
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rareChoi, conj_rect]
  · intro i
    refine (Finset.sum_le_sum fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm).trans ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [rareBounds, rareChoi, Fin.sum_univ_succ] <;>
      linarith [(abs_le.mp hk).1, (abs_le.mp hk).2, (abs_le.mp hdsk').1,
        (abs_le.mp hdsk').2, sq_nonneg δ]

theorem branch_choi_psd {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ d)
    (y : Fin 2) (j : Fin 3) : (choi (branch δ y j)).PosSemidef := by
  let a : ℝ := Ternary.s j / 2
  let k : ℝ := Ternary.sign y * κ
  let b : ℝ := k * Ternary.s j / 4
  let w : ℝ := (![0,0,1/2] : Fin 3 → ℝ) j
  have he : (w : ℂ) = rare j := by fin_cases j <;> norm_num [w, rare]
  have hbranch : branch δ y j = weightedBranch δ a b k w := by
    simp only [branch, total, weightedBranch, a, b, k]
    push_cast
    rw [he]
    module
  have hd : δ ≤ 1/100 := hδ'.trans (by norm_num [d])
  have ha : |a| ≤ 1/128 := by fin_cases j <;> norm_num [a, Ternary.s]
  have hb : |b| ≤ 1/1024 := by
    fin_cases j <;> fin_cases y <;> norm_num [b, k, κ, Ternary.s, Ternary.sign]
  have hk : |k| ≤ 1/4096 := by fin_cases y <;> norm_num [k, κ, Ternary.sign]
  rw [hbranch, ← Matrix.posSemidef_submatrix_equiv indices]
  by_cases hj : j = 2
  · have ha' : a = 0 := by simp [a, hj, Ternary.s]
    have hb' : b = 0 := by simp [b, hj, Ternary.s]
    have hw : w = 1/2 := by simp [w, hj]
    rw [ha', hb', hw, rare_choi_eq]
    exact rare_psd hδ hd hk
  · have hw : w = 0 := by fin_cases j <;> simp_all [w]
    rw [hw, common_choi_eq]
    exact (common_psd hδ hd ha hb hk).mul_mul_conjTranspose_same _

/-- The stationary qubit has smallest eigenvalue at least three eighths. -/
theorem state_floor (z : ℝ) : (state z - (3/8 : ℂ) • (1 : Qubit)).PosSemidef := by
  let a := (1-z^2)/(8*(1+z^2))
  let b := z/(8*(1+z^2))
  have he : state z - (3/8 : ℂ) • (1 : Qubit) =
      !![rect (1/8) 0, rect a (-b); rect a b, rect (1/8) 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [state, Matrix.one_apply, rect, a, b] <;> ring
  have hnorm : ‖rect a b‖ ≤ 1/8 := by
    have hden : 1+z^2 ≠ 0 := by positivity
    have heq : (1+z^2)^2 - ((1-z^2)^2+z^2) = 3*z^2 := by ring
    have hs : a^2+b^2 ≤ (1/8)^2 := by
      dsimp [a, b]
      apply (le_of_mul_le_mul_right (a := (8*(1+z^2))^2) ?_ (by positivity))
      field_simp
      nlinarith [sq_nonneg z]
    have hh : ‖rect a b‖^2 = a^2+b^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, re_rect, im_rect]
      ring
    nlinarith [norm_nonneg (rect a b)]
  have hnorm' : ‖rect a (-b)‖ ≤ 1/8 := by
    rw [← conj_rect, norm_star]
    exact hnorm
  rw [he]
  apply psd_of_row_bound
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [conj_rect]
  · intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [Fin.sum_univ_two] <;> linarith

theorem state_posDef (z : ℝ) : (state z).PosDef := by
  have hI : ((3/8 : ℂ) • (1 : Qubit)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num [Complex.lt_def])
  simpa using (Matrix.PosDef.posSemidef_add (state_floor z) hI)

def quantumWitness {I : Type*} (z : I → ℝ) (hz : ∀ i, z i ∈ J₀) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ d) :
    FaithfulQubitWitness (fun i => input δ (z i)) (fun i => output δ (z i)) where
  state i := state (z i)
  outcome := branch δ
  state_pos i := state_posDef (z i)
  state_trace i := state_trace (z i)
  completely_positive y j := branch_choi_psd hδ hδ' y j
  trace_preserving := trace_preserving δ
  product_return i y := product_return δ (z i) (hz i) y

#print axioms product_return
#print axioms trace_preserving
#print axioms branch_choi_psd
#print axioms state_floor
#print axioms quantumWitness

end Release010.Sharp
