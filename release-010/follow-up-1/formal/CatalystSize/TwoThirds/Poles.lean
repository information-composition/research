import CatalystSize.TwoThirds.Core
import CatalystSize.TwoThirds.Table
import CatalystSize.TwoThirds.CoreDefs

/-! # Real poles: probability pairs and the decomposition (3.1)

At the real pole `1/Y_y` only physical input `y` survives the clearing. A common complex
eigenvector there gives a probability pair. Removing the two real poles from the plus
eigenvalue leaves a quadratic over `1 + t²`. -/

open Polynomial Complex

noncomputable section
namespace Release010.TwoThirds

/-- `B g_0` (plus emission cleared). -/
def G0 (m : ℕ) : ℝ[X] := ell m 0 * ell m 1 * (C (1 / 2) * (1 + X ^ 2) + C (sg 0 / 8) * X)

theorem G0_natDegree (m : ℕ) : (G0 m).natDegree ≤ 4 := by
  unfold G0 ell; compute_degree

theorem G0_eval (m : ℕ) (t : ℝ) :
    (G0 m).eval t = (Bp m).eval t * gg 0 t := by
  simp only [G0, ell, Bp, gg, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_pow]
  have : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem YY0_pos : 0 < YY m 0 := by
  show 0 < eta m / (16 * vv m)
  exact div_pos (eta_pos hm) (by linarith [vv_pos hm])

theorem YY1_neg : YY m 1 < 0 := by
  show -eta m / (4 * uu m) < 0
  exact div_neg_of_neg_of_pos (by linarith [eta_pos hm]) (by linarith [uu_pos hm])

/-- At the pole of input `0` only input `0` survives. -/
theorem pole0_vals :
    (Pin m 1).eval (1 / YY m 0) = 0 ∧ (Pin m 2).eval (1 / YY m 0) = 0 ∧
      (Pin m 0).eval (1 / YY m 0) ≠ 0 := by
  have hY0 := YY0_pos hm
  have hY1 := YY1_neg hm
  have hl0 : (ell m 0).eval (1 / YY m 0) = 0 := by
    rw [ell_eval, one_div, mul_inv_cancel₀ hY0.ne']; ring
  have hl0' : (ell m 0).eval (YY m 0)⁻¹ = 0 := by simpa using hl0
  refine ⟨?_, ?_, ?_⟩
  · simp [Pin, hl0']
  · simp [Pin, Bp, hl0']
  · simp only [Pin, Matrix.cons_val_zero, eval_mul]
    apply mul_ne_zero
    · simp only [Pa, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, hl0,
        mul_zero, zero_mul, sub_zero, zero_add]
      have hh := hh_ne hm 0
      have : 0 < 1 + (1 / YY m 0) ^ 2 := by positivity
      apply mul_ne_zero (mul_ne_zero (by simp [hh]) (by positivity)) this.ne'
    · rw [ell_eval]
      have : YY m 1 * (1 / YY m 0) < 0 := mul_neg_of_neg_of_pos hY1 (by positivity)
      linarith

/-- At the pole of input `1` only input `1` survives. -/
theorem pole1_vals :
    (Pin m 0).eval (1 / YY m 1) = 0 ∧ (Pin m 2).eval (1 / YY m 1) = 0 ∧
      (Pin m 1).eval (1 / YY m 1) ≠ 0 := by
  have hY0 := YY0_pos hm
  have hY1 := YY1_neg hm
  have hl1 : (ell m 1).eval (1 / YY m 1) = 0 := by
    rw [ell_eval, one_div, mul_inv_cancel₀ hY1.ne]; ring
  have hl1' : (ell m 1).eval (YY m 1)⁻¹ = 0 := by simpa using hl1
  refine ⟨?_, ?_, ?_⟩
  · simp [Pin, hl1']
  · simp [Pin, Bp, hl1']
  · simp only [Pin, Matrix.cons_val_one, Matrix.cons_val_zero, eval_mul]
    apply mul_ne_zero
    · simp only [Pa, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, hl1,
        mul_zero, zero_mul, sub_zero, zero_add]
      have hh := hh_ne hm 1
      have : 0 < 1 + (1 / YY m 1) ^ 2 := by positivity
      apply mul_ne_zero (mul_ne_zero (by simp [hh]) (by simp [hY1.ne])) this.ne'
    · rw [ell_eval]
      have : YY m 0 * (1 / YY m 1) < 0 := mul_neg_of_pos_of_neg hY0 (by
        rw [one_div]; exact inv_lt_zero.mpr hY1)
      linarith

end

/-- A probability pair at a real point where only input `x₀` survives. -/
theorem prob_pair {m : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z] (K : ContinuingClass m Z)
    (z : ℝ) (x₀ : Fin 3) (hz : ∀ x, x ≠ x₀ → (Pin m x).eval z = 0)
    (hz₀ : (Pin m x₀).eval z ≠ 0) (y : Fin 2) :
    0 ≤ (K.Q y).eval z / (Pin m x₀).eval z ∧ (K.Q y).eval z / (Pin m x₀).eval z ≤ 1 := by
  classical
  obtain ⟨w, hw, heq⟩ := K.cx (z : ℂ)
  let π (y : Fin 2) : ℝ := (K.Q y).eval z / (Pin m x₀).eval z
  have hev (q : ℝ[X]) : q.eval₂ Complex.ofRealHom (z : ℂ) = ((q.eval z : ℝ) : ℂ) := by
    rw [show (z : ℂ) = Complex.ofRealHom z from rfl, Polynomial.eval₂_at_apply]; rfl
  have hred (y : Fin 2) (j : Z) : ∑ k, (K.B y x₀ j k : ℂ) * w k = (π y : ℂ) * w j := by
    have h := heq y j
    simp only [hev] at h
    rw [Finset.sum_eq_single x₀ (fun x _ hx => by simp [hz x hx]) (by simp)] at h
    have hp : (((Pin m x₀).eval z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz₀
    have h2 : (((Pin m x₀).eval z : ℝ) : ℂ) * ∑ k, (K.B y x₀ j k : ℂ) * w k
        = (((K.Q y).eval z : ℝ) : ℂ) * w j := by
      rw [Finset.mul_sum, ← h]; apply Finset.sum_congr rfl; intro k _; ring
    simp only [π, Complex.ofReal_div]
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    linear_combination h2
  -- norms
  have hnorm (y : Fin 2) (j : Z) : |π y| * ‖w j‖ ≤ ∑ k, K.B y x₀ j k * ‖w k‖ := by
    have h := congrArg norm (hred y j)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    rw [← h]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro k _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K.B_nonneg _ _ _ _)]
  have hW : 0 < ∑ j, ‖w j‖ := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj₀)
      (Finset.single_le_sum (f := fun j => ‖w j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j₀))
  have htot : (|π 0| + |π 1|) * ∑ j, ‖w j‖ ≤ ∑ j, ‖w j‖ := by
    calc (|π 0| + |π 1|) * ∑ j, ‖w j‖ = ∑ y, ∑ j, |π y| * ‖w j‖ := by
          simp [Fin.sum_univ_two, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      _ ≤ ∑ y, ∑ j, ∑ k, K.B y x₀ j k * ‖w k‖ :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => hnorm y j
      _ = ∑ k, (∑ y, ∑ j, K.B y x₀ j k) * ‖w k‖ := by
          simp only [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ j, ‖w j‖ := by simp [K.col]
  have habs : |π 0| + |π 1| ≤ 1 := by
    by_contra h
    push_neg at h
    nlinarith
  have hsum : π 0 + π 1 = 1 := by
    simp only [π]
    rw [← add_div, ← eval_add, K.Q_sum]
    have : (Fp m).eval z = (Pin m x₀).eval z := by
      simp only [Fp, eval_add]
      have h0 := fun x (hx : x ≠ x₀) => hz x hx
      fin_cases x₀ <;> simp_all
    rw [this, div_self hz₀]
  have h0 := le_abs_self (π 0)
  have h1 := le_abs_self (π 1)
  have h0' := neg_abs_le (π 0)
  have h1' := neg_abs_le (π 1)
  have key : ∀ y', 0 ≤ π y' ∧ π y' ≤ 1 :=
    Fin.forall_fin_two.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact key y


/-- Opposite-mark probability at the pole of input `0`. -/
def dA {m : ℕ} {Z : Type*} [Fintype Z] (K : ContinuingClass m Z) : ℝ :=
  (K.Q 1).eval (1 / YY m 0) / (Pin m 0).eval (1 / YY m 0)

/-- Opposite-mark probability at the pole of input `1`. -/
def dB {m : ℕ} {Z : Type*} [Fintype Z] (K : ContinuingClass m Z) : ℝ :=
  (K.Q 0).eval (1 / YY m 1) / (Pin m 1).eval (1 / YY m 1)

theorem dA_mem {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) : 0 ≤ dA K ∧ dA K ≤ 1 := by
  obtain ⟨h1, h2, h0⟩ := pole0_vals hm
  refine prob_pair K _ 0 (fun x hx => ?_) h0 1
  fin_cases x
  · exact absurd rfl hx
  · exact h1
  · exact h2

theorem dB_mem {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) : 0 ≤ dB K ∧ dB K ≤ 1 := by
  obtain ⟨h0, h2, h1⟩ := pole1_vals hm
  refine prob_pair K _ 1 (fun x hx => ?_) h1 0
  fin_cases x
  · exact h0
  · exact absurd rfl hx
  · exact h2

/-- The remainder after removing the real poles. -/
def Rem {m : ℕ} {Z : Type*} [Fintype Z] (K : ContinuingClass m Z) : ℝ[X] :=
  K.Q 0 - (Pin m 0 + G0 m + C (dB K) * Pin m 1 - C (dA K) * Pin m 0)

theorem Rem_root0 {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) : (Rem K).IsRoot (1 / YY m 0) := by
  obtain ⟨h1, h2, h0⟩ := pole0_vals hm
  have hsum := congrArg (Polynomial.eval (1 / YY m 0)) K.Q_sum
  have hG : (G0 m).eval (1 / YY m 0) = 0 := by
    rw [G0_eval, Bp_eval]
    have : 1 - YY m 0 * (1 / YY m 0) = 0 := by
      rw [one_div, mul_inv_cancel₀ (YY0_pos hm).ne']; ring
    rw [this]; ring
  simp only [eval_add, Fp] at hsum
  rw [h1, h2] at hsum
  have hdA : (K.Q 1).eval (1 / YY m 0) = dA K * (Pin m 0).eval (1 / YY m 0) := by
    unfold dA; field_simp
  simp only [Rem, IsRoot, eval_sub, eval_add, eval_mul, eval_C, hG, h1]
  linear_combination hsum - hdA

theorem Rem_root1 {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) : (Rem K).IsRoot (1 / YY m 1) := by
  obtain ⟨h0, h2, h1⟩ := pole1_vals hm
  have hG : (G0 m).eval (1 / YY m 1) = 0 := by
    rw [G0_eval, Bp_eval]
    have : 1 - YY m 1 * (1 / YY m 1) = 0 := by
      rw [one_div, mul_inv_cancel₀ (YY1_neg hm).ne]; ring
    rw [this]; ring
  have hdB : (K.Q 0).eval (1 / YY m 1) = dB K * (Pin m 1).eval (1 / YY m 1) := by
    unfold dB; field_simp
  simp only [Rem, IsRoot, eval_sub, eval_add, eval_mul, eval_C, hG, h0]
  linear_combination hdB

theorem Rem_natDegree {m : ℕ} {Z : Type*} [Fintype Z] (K : ContinuingClass m Z) :
    (Rem K).natDegree ≤ 4 := by
  unfold Rem
  refine (natDegree_sub_le _ _).trans (max_le (K.Q_deg 0) ?_)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_add_le _ _).trans (max_le (Pin_natDegree m 0) (G0_natDegree m))
    · exact natDegree_C_mul_le _ _ |>.trans (Pin_natDegree m 1)
  · exact natDegree_C_mul_le _ _ |>.trans (Pin_natDegree m 0)

/-- The quadratic quotient: `Rem = ℓ₀ ℓ₁ q`. -/
theorem Rem_factor {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) :
    ∃ q : ℝ[X], q.natDegree ≤ 2 ∧ Rem K = ell m 0 * ell m 1 * q := by
  have hY0 := (YY0_pos hm).ne'
  have hY1 := (YY1_neg hm).ne
  set a := 1 / YY m 0
  set b := 1 / YY m 1
  have hab : a ≠ b := by
    intro h
    have : 0 < a := one_div_pos.mpr (YY0_pos hm)
    have : b < 0 := by simp only [b, one_div]; exact inv_lt_zero.mpr (YY1_neg hm)
    linarith
  set q1 := Rem K /ₘ (X - C a)
  have e1 : (X - C a) * q1 = Rem K := mul_divByMonic_eq_iff_isRoot.mpr (Rem_root0 hm K)
  have hq1b : q1.IsRoot b := by
    have := Rem_root1 hm K
    rw [← e1, IsRoot, eval_mul] at this
    simp only [eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab.symm)
  set q2 := q1 /ₘ (X - C b)
  have e2 : (X - C b) * q2 = q1 := mul_divByMonic_eq_iff_isRoot.mpr hq1b
  have hfac : Rem K = (X - C a) * (X - C b) * q2 := by rw [← e1, ← e2]; ring
  have hell : ell m 0 * ell m 1 = C (YY m 0 * YY m 1) * ((X - C a) * (X - C b)) := by
    simp only [ell, a, b]
    have h0 : C (YY m 0) * C (1 / YY m 0) = 1 := by rw [← C_mul, mul_one_div_cancel hY0, C_1]
    have h1 : C (YY m 1) * C (1 / YY m 1) = 1 := by rw [← C_mul, mul_one_div_cancel hY1, C_1]
    rw [C_mul]
    linear_combination (X * C (YY m 1) - C (YY m 1) * C (1 / YY m 1)) * h0 + (X * C (YY m 0) - 1) * h1
  refine ⟨C (1 / (YY m 0 * YY m 1)) * q2, ?_, ?_⟩
  · have hm2 : ((X - C a) * (X - C b)).Monic := (monic_X_sub_C a).mul (monic_X_sub_C b)
    have hdeg2 : ((X - C a) * (X - C b)).natDegree = 2 := by
      rw [natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), natDegree_X_sub_C,
        natDegree_X_sub_C]
    refine (natDegree_C_mul_le _ _).trans ?_
    by_cases hq : q2 = 0
    · simp [hq]
    · have := Rem_natDegree K
      rw [hfac, mul_assoc, natDegree_mul (X_sub_C_ne_zero a)
        (mul_ne_zero (X_sub_C_ne_zero b) hq), natDegree_mul (X_sub_C_ne_zero b) hq,
        natDegree_X_sub_C, natDegree_X_sub_C] at this
      omega
  · rw [hfac, hell]
    have : C (YY m 0 * YY m 1) * C (1 / (YY m 0 * YY m 1)) = (1 : ℝ[X]) := by
      rw [← C_mul, mul_one_div_cancel (mul_ne_zero hY0 hY1), C_1]
    linear_combination (-((X - C a) * (X - C b) * q2)) * this


theorem evI_ell (m : ℕ) (y : Fin 2) : (ell m y).eval₂ ofRealHom I = 1 - (YY m y : ℂ) * I := by
  simp [ell]

theorem evI_Pa (m : ℕ) (y : Fin 2) : (Pa m y).eval₂ ofRealHom I =
    -((sg y : ℂ) / 8) * I * (1 - (YY m y : ℂ) * I) * rho m y := by
  have h : ((rho m y).re : ℂ) + ((rho m y).im : ℂ) * I = rho m y := Complex.re_add_im _
  simp only [Pa, ell, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, eval₂_pow,
    Complex.ofRealHom_eq_coe]
  conv_rhs => rw [← h]
  push_cast
  linear_combination ((off y : ℂ) * (1 - (YY m y : ℂ) * I) + 1 / (4 * (hh m y : ℂ)) * I) * I_sq

theorem evI_Bp (m : ℕ) : (Bp m).eval₂ ofRealHom I = 0 := by
  simp [Bp, ell]

theorem evI_G0 (m : ℕ) : (G0 m).eval₂ ofRealHom I =
    (1 - (YY m 0 : ℂ) * I) * (1 - (YY m 1 : ℂ) * I) * (-(I / 8)) := by
  simp only [G0, ell, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, eval₂_pow,
    Complex.ofRealHom_eq_coe, I_sq]
  simp [sg]
  ring

/-- The perturbation `Z` of (3.2). -/
def Zc (m : ℕ) (dA dB α β : ℝ) : ℂ :=
  (dB : ℂ) * PP m 1 - (dA : ℂ) * PP m 0 + (((-8 * α : ℝ) : ℂ) + ((8 * β : ℝ) : ℂ) * I) * th m

/-- The eigenvalues (3.2) at `t = i`. -/
def lamI (m : ℕ) (dA dB α β : ℝ) : Fin 2 → ℂ :=
  ![(1 - (eta m : ℂ)) * om m 0 * PP m 0 + Zc m dA dB α β,
    (1 - (eta m : ℂ)) * om m 1 * PP m 1 - Zc m dA dB α β]

theorem eig_I {m : ℕ} (hm : 2 ^ 128 ≤ m) {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) (hsum : PP m 0 + PP m 1 = 1)
    (hg0 : gam m 0 * PP m 0 = -th m) (hg1 : gam m 1 * PP m 1 = th m)
    {q : ℝ[X]} (hqd : q.natDegree ≤ 2) (hq : Rem K = ell m 0 * ell m 1 * q) :
    ∃ w : Z → ℂ, w ≠ 0 ∧ ∀ y j, ∑ k, (PP m 0 * (K.B y 0 j k : ℂ) + PP m 1 * (K.B y 1 j k : ℂ)) * w k =
      lamI m (dA K) (dB K) (q.coeff 1) (q.coeff 0 - q.coeff 2) y * w j := by
  have hD : rho m 1 - rho m 0 ≠ 0 := by
    intro h
    have : th m = 0 := by simp [th, h]
    rw [PP, PP, this] at hsum
    simp at hsum
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℂ, Lc = (1 - (YY m 0 : ℂ) * I) * (1 - (YY m 1 : ℂ) * I) := ⟨_, rfl⟩
  have hLc0 : Lc ≠ 0 := by
    rw [hLc]; apply mul_ne_zero <;> intro h <;> have := congrArg Complex.re h <;> simp at this
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = -(I * Lc / 8) * (rho m 1 - rho m 0) := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := by
    rw [hS]; exact mul_ne_zero (by simp [hLc0, I_ne_zero]) hD
  have hSth : S * th m = -(I * Lc / 8) := by
    rw [hS, th]; field_simp
  have ev0 : (Pin m 0).eval₂ ofRealHom I = S * PP m 0 := by
    simp only [Pin, Matrix.cons_val_zero, eval₂_mul, evI_Pa, evI_ell, hS, PP, th, hLc, sg]
    field_simp
  have ev1 : (Pin m 1).eval₂ ofRealHom I = S * PP m 1 := by
    simp only [Pin, Matrix.cons_val_one, Matrix.cons_val_zero, eval₂_mul, evI_Pa, evI_ell, hS,
      PP, th, hLc, sg]
    field_simp
  have ev2 : (Pin m 2).eval₂ ofRealHom I = 0 := by
    simp [Pin, evI_Bp]
  have evq : q.eval₂ ofRealHom I = ((q.coeff 0 - q.coeff 2 : ℝ) : ℂ) + (q.coeff 1 : ℂ) * I := by
    rw [eval₂_eq_sum_range' ofRealHom (n := 3) (by omega)]
    simp [Finset.sum_range_succ, I_sq]
    ring
  have hQ0 : K.Q 0 = Rem K + (Pin m 0 + G0 m + C (dB K) * Pin m 1 - C (dA K) * Pin m 0) := by
    simp [Rem]
  have evQ0 : (K.Q 0).eval₂ ofRealHom I = S * lamI m (dA K) (dB K) (q.coeff 1) (q.coeff 0 - q.coeff 2) 0 := by
    have hom0 : (1 - (eta m : ℂ)) * om m 0 * PP m 0 = PP m 0 + th m := by
      have : gam m 0 = 1 - (1 - (eta m : ℂ)) * om m 0 := rfl
      linear_combination (-1 : ℂ) * hg0 + PP m 0 * this
    rw [hQ0, hq]
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, evI_ell, evq, ev0, ev1, evI_G0, lamI,
      Matrix.cons_val_zero, Zc, Complex.ofRealHom_eq_coe]
    rw [hLc] at hSth
    push_cast
    linear_combination (-S) * hom0 - (1 + (-8 * (q.coeff 1 : ℂ) +
      8 * ((q.coeff 0 : ℂ) - (q.coeff 2 : ℂ)) * I)) * hSth +
      (1 - (YY m 0 : ℂ) * I) * (1 - (YY m 1 : ℂ) * I) * ((q.coeff 0 : ℂ) - (q.coeff 2 : ℂ)) * I_sq
  have evQ1 : (K.Q 1).eval₂ ofRealHom I =
      S * lamI m (dA K) (dB K) (q.coeff 1) (q.coeff 0 - q.coeff 2) 1 := by
    have hom1 : (1 - (eta m : ℂ)) * om m 1 * PP m 1 = PP m 1 - th m := by
      have : gam m 1 = 1 - (1 - (eta m : ℂ)) * om m 1 := rfl
      linear_combination (-1 : ℂ) * hg1 + PP m 1 * this
    have hom0 : (1 - (eta m : ℂ)) * om m 0 * PP m 0 = PP m 0 + th m := by
      have : gam m 0 = 1 - (1 - (eta m : ℂ)) * om m 0 := rfl
      linear_combination (-1 : ℂ) * hg0 + PP m 0 * this
    have hQ1 : K.Q 1 = Fp m - K.Q 0 := by rw [← K.Q_sum]; ring
    rw [hQ1, eval₂_sub, evQ0]
    simp only [Fp, eval₂_add, ev0, ev1, ev2, lamI, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-S) * hom0 + (-S) * hom1
  obtain ⟨w, hw, heq⟩ := K.cx I
  refine ⟨w, hw, fun y j => ?_⟩
  have h := heq y j
  rw [Fin.sum_univ_three, ev2] at h
  simp only [zero_mul, Finset.sum_const_zero, add_zero, ev0, ev1] at h
  have hev : (K.Q y).eval₂ ofRealHom I =
      S * lamI m (dA K) (dB K) (q.coeff 1) (q.coeff 0 - q.coeff 2) y := by
    fin_cases y
    · exact evQ0
    · exact evQ1
  rw [hev] at h
  apply mul_left_cancel₀ hS0
  rw [Finset.mul_sum, ← mul_assoc, ← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Q0_real {m : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : ContinuingClass m Z) {q : ℝ[X]} (hqd : q.natDegree ≤ 2)
    (hq : Rem K = ell m 0 * ell m 1 * q) (t : ℝ) (hB : (Bp m).eval t ≠ 0) :
    (K.Q 0).eval t / (Bp m).eval t = dB K * AA m 1 t + (1 - dA K) * AA m 0 t + gg 0 t +
      q.coeff 2 + (q.coeff 1 * t + (q.coeff 0 - q.coeff 2)) / (1 + t ^ 2) := by
  have hB' := hB
  rw [Bp_eval] at hB'
  have h0 : 1 - YY m 0 * t ≠ 0 := fun h => hB' (by rw [h]; ring)
  have h1 : 1 - YY m 1 * t ≠ 0 := fun h => hB' (by rw [h]; ring)
  have ht : (1 + t ^ 2) ≠ 0 := by positivity
  have hQ0 : K.Q 0 = Rem K + (Pin m 0 + G0 m + C (dB K) * Pin m 1 - C (dA K) * Pin m 0) := by
    simp [Rem]
  have evq : q.eval t = q.coeff 0 + q.coeff 1 * t + q.coeff 2 * t ^ 2 := by
    rw [eval_eq_sum_range' (n := 3) (by omega)]
    simp [Finset.sum_range_succ]
  rw [hQ0, hq]
  simp only [eval_add, eval_sub, eval_mul, eval_C, ell_eval, evq, Pin_eval m t h0 h1, G0_eval]
  simp only [raw, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Bp_eval]
  have h0' : 1 - t * YY m 0 ≠ 0 := by rwa [mul_comm]
  have h1' : 1 - t * YY m 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

end Release010.TwoThirds
