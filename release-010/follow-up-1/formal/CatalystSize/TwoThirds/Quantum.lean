import CatalystSize.TwoThirds.Params
import Mathlib.Analysis.Matrix.Order

/-! # The faithful qubit witness of D2 (§3.1) at word length one

The rotation inputs use `Φ(X) = (1-η) W X Wᴴ + η tr(X) σ(γ x⁰/η)` with `W = diag(ω, 1)`; the
measuring input is a measure-and-prepare instrument `Σ tr(F X) σ(z)`.  The return identity
reduces to the rational key identity `key_abs`. -/

open Complex
open scoped ComplexOrder Matrix Kronecker

noncomputable section
namespace Release010.TwoThirds
namespace QuantumAux

/-- `X ↦ tr(F X) σ`. -/
def mp (F σ : Qubit) : Qubit →ₗ[ℂ] Qubit :=
  ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.mulLeft ℂ F)).smulRight σ

theorem mp_apply (F σ X : Qubit) : mp F σ X = (F * X).trace • σ := rfl

/-- `X ↦ W X Wᴴ`. -/
def cm (W : Qubit) : Qubit →ₗ[ℂ] Qubit :=
  (LinearMap.mulLeft ℂ W).comp (LinearMap.mulRight ℂ Wᴴ)

theorem cm_apply (W X : Qubit) : cm W X = W * X * Wᴴ := by
  simp [cm, Matrix.mul_assoc]

theorem choi_add (A B : Qubit →ₗ[ℂ] Qubit) : choi (A + B) = choi A + choi B := by
  ext ⟨a, j⟩ ⟨b, k⟩; simp [choi]

theorem choi_smul (c : ℂ) (A : Qubit →ₗ[ℂ] Qubit) : choi (c • A) = c • choi A := by
  ext ⟨a, j⟩ ⟨b, k⟩; simp [choi]

theorem choi_mp (F σ : Qubit) : choi (mp F σ) = Fᵀ ⊗ₖ σ := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;>
    simp [choi, mp_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.kroneckerMap]

theorem choi_cm (W : Qubit) :
    choi (cm W) = Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => W p.2 p.1)
      (star (fun p : Fin 2 × Fin 2 => W p.2 p.1)) := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;>
    simp [choi, cm_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply]

theorem mp_psd {F σ : Qubit} (hF : F.PosSemidef) (hσ : σ.PosSemidef) :
    (choi (mp F σ)).PosSemidef := by
  rw [choi_mp]; exact hF.transpose.kronecker hσ

theorem cm_psd (W : Qubit) : (choi (cm W)).PosSemidef := by
  rw [choi_cm]; exact Matrix.posSemidef_vecMulVec_self_star _

theorem psd2 (p q : ℝ) (z : ℂ) (hp : 0 < p) (hz : ‖z‖ ^ 2 ≤ p * q) :
    (!![(p : ℂ), z; (starRingEnd ℂ) z, (q : ℂ)]).PosSemidef := by
  let u : Fin 2 → ℂ := ![(p : ℂ), (starRingEnd ℂ) z]
  let d : Fin 2 → ℂ := ![0, ((q - ‖z‖ ^ 2 / p : ℝ) : ℂ)]
  have hd : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    have : 0 ≤ q - ‖z‖ ^ 2 / p := by
      rw [sub_nonneg, div_le_iff₀ hp]; linarith
    fin_cases i
    · exact le_rfl
    · show (0:ℂ) ≤ ((q - ‖z‖ ^ 2 / p : ℝ) : ℂ)
      exact_mod_cast this
  have h1 : ((1 / p : ℝ) • Matrix.vecMulVec u (star u)).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star u).smul (by positivity)
  have hzz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  convert h1.add hd using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, d, Complex.real_smul] <;> field_simp
  rw [hzz]; push_cast; ring

theorem step3 (t e : ℝ) (q x0 : ℂ) :
    let x : ℂ := (1/2) / (1 + I * t)
    let xb : ℂ := (1/2) / (1 - I * t)
    let β : ℂ := e * I / 8
    β * (1/2 - x) * (x - xb - x0) + q * β * x0 * (1/2 - xb) + ((1/2) * β / 2) * (1 + q) * (xb - x)
      + (x - x0) * e * t * ((1 + q) / 2 + t * (1 - q) / (2 * I)) / (8 * (1 + t ^ 2)) = 0 := by
  intro x xb β
  have h1 : (1 + I * t) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 - I * t) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (1 + (t:ℂ) ^ 2) = (1 + I * t) * (1 - I * t) := by ring_nf; rw [I_sq]; ring
  rw [h3]
  simp only [x, xb, β]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_four]
  ring_nf
  have : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h5 : I ^ 5 = I := by rw [pow_succ, I_pow_four]; ring
  simp only [this, h5]
  ring_nf

theorem fact1 (t h Y : ℝ) (γ : ℂ) (hh : h ≠ 0) (hY : 1 - Y * t ≠ 0) :
    γ * t * ((1/2) / (1 + I * t) - (1/2) * Y / (Y + I)) / (4 * h * (1 - Y * t)) =
      γ / (4 * h * (Y + I)) * (1/2 - (1/2) / (1 + I * t)) := by
  have h1 : (1 + I * t) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h4 : ((Y:ℂ) + I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hY' : (1 - (Y:ℂ) * t) ≠ 0 := by exact_mod_cast hY
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  have h1' : (1 + (t:ℂ) * I) ≠ 0 := by rwa [mul_comm]
  have hY'' : (1 - (t:ℂ) * Y) ≠ 0 := by rwa [mul_comm]
  field_simp
  ring_nf

theorem step2 (t : ℝ) (γ γb : ℂ) (hγ : γ ≠ 0) (hγb : γb ≠ 0) :
    γ * ((1/γ + 1/γb)/2 + t * ((1/γ - 1/γb)/(2*I))) = (1 + γ/γb)/2 + t * (1 - γ/γb)/(2*I) := by
  field_simp

theorem key_abs (t h Y e o η : ℝ) (ω γ γb : ℂ) (hγ : γ = 1 - (1 - η) * ω) (hγ0 : γ ≠ 0)
    (hγb : γb ≠ 0) (hh : h ≠ 0) (hY : 1 - Y * t ≠ 0) :
    let x : ℂ := (1/2) / (1 + I * t)
    let xb : ℂ := (1/2) / (1 - I * t)
    let x0 : ℂ := (1/2) * Y / (Y + I)
    let K : ℂ := γ / (4 * h * (Y + I))
    let β : ℂ := e * I / 8
    let q := γ / γb
    let g : ℂ := 1/2 + β * x - β * xb
    let AA : ℂ := o + t / (4 * h * (1 - Y * t)) -
      e * t * ((1/γ + 1/γb)/2 + t * ((1/γ - 1/γb)/(2*I))) / (8 * (1 + t^2))
    let b0 := (1/2) * (K - 1/2) + x0 * (-o * γ - β * (1/2) + q * β * (1/2))
    let c1 := (1/2 - K) + o * γ + β * x0 - ((1/2) * β / 2) * (1 + q)
    let c2 := ((1/2) * β / 2) * (1 + q) - q * β * x0
    AA * ((1 - η) * ω * x + γ * x0) + (1/2) * g + b0 + c1 * x + c2 * xb = (AA + g) * x := by
  intro x xb x0 K β q g AA b0 c1 c2
  have f1 := fact1 t h Y γ hh hY
  have s2 := step2 t γ γb hγ0 hγb
  have s3 := step3 t e q x0
  simp only at s3
  simp only [x, xb, x0, K, β, q, g, AA, b0, c1, c2] at *
  linear_combination (AA * x) * hγ - f1 + (e*t*(x-x0)/(8*(1+t^2))) * s2 + s3

def sig (z : ℂ) : Qubit := !![1 / 2, z / 2; (starRingEnd ℂ) z / 2, 1 / 2]
def bet (e : ℝ) : ℂ := e * I / 8
def Gm (e : ℝ) : Qubit := !![1 / 2, -(2 * bet e); 2 * bet e, 1 / 2]
def P1 : Qubit := !![0, 1; 1, 0]
def P2 : Qubit := !![0, I; -I, 0]
def F0 (e : ℝ) : Qubit := Gm e - (1 / 16 : ℂ) • 1
def Fp (P : Qubit) (s : ℝ) : Qubit := (1 / 64 : ℂ) • (1 + (s : ℂ) • P)

/-- The measure-and-prepare branch with free coefficients. -/
def Psi (e : ℝ) (b0 c1 c2 : ℂ) : Qubit →ₗ[ℂ] Qubit :=
  mp (F0 e) (sig (1 / 2)) +
  mp (Fp P1 1) (sig (1 / 2 + 16 * (b0 + 2 * (c1 + c2)))) +
  mp (Fp P1 (-1)) (sig (1 / 2 + 16 * (b0 - 2 * (c1 + c2)))) +
  mp (Fp P2 1) (sig (1 / 2 + 16 * (b0 + 2 * (I * (c1 - c2))))) +
  mp (Fp P2 (-1)) (sig (1 / 2 + 16 * (b0 - 2 * (I * (c1 - c2)))))

theorem Psi_trace (e : ℝ) (b0 c1 c2 : ℂ) (S : Qubit) :
    (Psi e b0 c1 c2 S).trace = (Gm e * S).trace := by
  simp [Psi, mp_apply, sig, F0, Fp, Gm, P1, P2, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

theorem Psi_00 (e : ℝ) (b0 c1 c2 x xb : ℂ) :
    Psi e b0 c1 c2 !![1 / 2, x / 2; xb / 2, 1 / 2] 0 0 = (1/2 + bet e * x - bet e * xb) / 2 := by
  simp [Psi, mp_apply, sig, F0, Fp, Gm, P1, P2, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem Psi_11 (e : ℝ) (b0 c1 c2 x xb : ℂ) :
    Psi e b0 c1 c2 !![1 / 2, x / 2; xb / 2, 1 / 2] 1 1 = (1/2 + bet e * x - bet e * xb) / 2 := by
  simp [Psi, mp_apply, sig, F0, Fp, Gm, P1, P2, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem Psi_01 (e : ℝ) (b0 c1 c2 x xb : ℂ) :
    Psi e b0 c1 c2 !![1 / 2, x / 2; xb / 2, 1 / 2] 0 1 =
      ((1/2) * (1/2 + bet e * x - bet e * xb) + b0 + c1 * x + c2 * xb) / 2 := by
  simp [Psi, mp_apply, sig, F0, Fp, Gm, P1, P2, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring_nf
  simp only [I_sq]
  ring

theorem mp_herm {F σ X : Qubit} (hF : F.IsHermitian) (hσ : σ.IsHermitian) (hX : X.IsHermitian) :
    (mp F σ X).IsHermitian := by
  rw [mp_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul, hσ.eq, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, hF.eq, hX.eq, Matrix.trace_mul_comm]

theorem cm_herm (W : Qubit) {X : Qubit} (hX : X.IsHermitian) : (cm W X).IsHermitian := by
  rw [cm_apply, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hX.eq, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem sig_herm (z : ℂ) : (sig z).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sig]

theorem herm2 (p q : ℝ) (z : ℂ) : (!![(p : ℂ), z; (starRingEnd ℂ) z, (q : ℂ)]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem F0_eq (e : ℝ) : F0 e = !![((7/16 : ℝ) : ℂ), -(e * I / 4); (starRingEnd ℂ) (-(e * I / 4)),
    ((7/16 : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F0, Gm, bet, map_ofNat] <;> ring

theorem Fp1_eq (s : ℝ) : Fp P1 s = !![((1/64 : ℝ) : ℂ), s / 64; (starRingEnd ℂ) (s / 64),
    ((1/64 : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fp, P1, map_ofNat] <;> ring

theorem Fp2_eq (s : ℝ) : Fp P2 s = !![((1/64 : ℝ) : ℂ), s * I / 64; (starRingEnd ℂ) (s * I / 64),
    ((1/64 : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fp, P2, map_ofNat] <;> ring

theorem F0_psd (e : ℝ) (he : e ^ 2 = 1) : (F0 e).PosSemidef := by
  rw [F0_eq]; apply psd2 _ _ _ (by norm_num)
  rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
  have : |e| = 1 := by
    have := sq_abs e; nlinarith [abs_nonneg e, sq_nonneg (|e| - 1), sq_nonneg (|e| + 1)]
  rw [this]; norm_num

theorem Fp1_psd (s : ℝ) (hs : s ^ 2 = 1) : (Fp P1 s).PosSemidef := by
  rw [Fp1_eq]; apply psd2 _ _ _ (by norm_num)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]; norm_num [hs]

theorem Fp2_psd (s : ℝ) (hs : s ^ 2 = 1) : (Fp P2 s).PosSemidef := by
  rw [Fp2_eq]; apply psd2 _ _ _ (by norm_num)
  rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one, div_pow,
    sq_abs]; norm_num [hs]

theorem sig_psd (z : ℂ) (hz : ‖z‖ ≤ 1) : (sig z).PosSemidef := by
  have := psd2 (1/2) (1/2) (z / 2) (by norm_num) (by
    rw [norm_div]; simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg z])
  convert this using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [sig, map_ofNat]

theorem Psi_herm (e : ℝ) (b0 c1 c2 : ℂ) {X : Qubit} (hX : X.IsHermitian) :
    (Psi e b0 c1 c2 X).IsHermitian := by
  have hF0 : (F0 e).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F0, Gm, bet] <;> ring
  have h1 (s : ℝ) : (Fp P1 s).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fp, P1]
  have h2 (s : ℝ) : (Fp P2 s).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fp, P2]
  simp only [Psi, LinearMap.add_apply]
  refine ((((mp_herm hF0 (sig_herm _) hX).add (mp_herm (h1 _) (sig_herm _) hX)).add
    (mp_herm (h1 _) (sig_herm _) hX)).add (mp_herm (h2 _) (sig_herm _) hX)).add
    (mp_herm (h2 _) (sig_herm _) hX)

theorem Psi_psd (e : ℝ) (he : e ^ 2 = 1) (b0 c1 c2 : ℂ)
    (hb1 : ‖b0‖ + 2 * ‖c1 + c2‖ ≤ 1 / 32) (hb2 : ‖b0‖ + 2 * ‖I * (c1 - c2)‖ ≤ 1 / 32) :
    (choi (Psi e b0 c1 c2)).PosSemidef := by
  have hz (b : ℂ) (s : ℝ) (hs : s ^ 2 = 1) (hb : ‖b0‖ + 2 * ‖b‖ ≤ 1 / 32) :
      ‖1 / 2 + 16 * (b0 + s * 2 * b)‖ ≤ 1 := by
    have hs' : ‖(s : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := sq_abs s; nlinarith [abs_nonneg s, sq_nonneg (|s| - 1), sq_nonneg (|s| + 1)]
    calc ‖1 / 2 + 16 * (b0 + s * 2 * b)‖ ≤ ‖(1 / 2 : ℂ)‖ + 16 * (‖b0‖ + 1 * 2 * ‖b‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; simp only [Complex.norm_ofNat]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hs']; simp
      _ ≤ 1 := by simp; linarith
  have e1 := hz _ 1 (by norm_num) hb1
  have e2 := hz _ (-1) (by norm_num) hb1
  have e3 := hz _ 1 (by norm_num) hb2
  have e4 := hz _ (-1) (by norm_num) hb2
  push_cast at e1 e2 e3 e4
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at e1 e2 e3 e4
  simp only [Psi, choi_add]
  refine ((((mp_psd (F0_psd e he) (sig_psd _ (by norm_num))).add
    (mp_psd (Fp1_psd _ (by norm_num)) (sig_psd _ e1))).add
    (mp_psd (Fp1_psd _ (by norm_num)) (sig_psd _ e2))).add
    (mp_psd (Fp2_psd _ (by norm_num)) (sig_psd _ e3))).add
    (mp_psd (Fp2_psd _ (by norm_num)) (sig_psd _ e4))

def omC (h : ℝ) : ℂ := (1 - I * h) / (1 + I * h)
def omB (h : ℝ) : ℂ := (1 + I * h) / (1 - I * h)
def gC (h η : ℝ) : ℂ := 1 - (1 - (η : ℂ)) * omC h
def gB (h η : ℝ) : ℂ := 1 - (1 - (η : ℂ)) * omB h
def x0C (Y : ℝ) : ℂ := (1 / 2) * Y / (Y + I)
def KC (h η Y : ℝ) : ℂ := gC h η / (4 * h * (Y + I))
def qC (h η : ℝ) : ℂ := gC h η / gB h η
def b0C (h η Y e o : ℝ) : ℂ :=
  (1 / 2) * (KC h η Y - 1 / 2) + x0C Y * (-o * gC h η - bet e * (1 / 2) + qC h η * bet e * (1 / 2))
def c1C (h η Y e o : ℝ) : ℂ :=
  (1 / 2 - KC h η Y) + o * gC h η + bet e * x0C Y - ((1 / 2) * bet e / 2) * (1 + qC h η)
def c2C (h η Y e : ℝ) : ℂ := ((1 / 2) * bet e / 2) * (1 + qC h η) - qC h η * bet e * x0C Y
def Wm (h : ℝ) : Qubit := !![omC h, 0; 0, 1]
def Phi (h η Y : ℝ) : Qubit →ₗ[ℂ] Qubit :=
  ((1 - η : ℝ) : ℂ) • cm (Wm h) + (η : ℂ) • mp 1 (sig (gC h η * x0C Y / η))

theorem one_add_I_mul (h : ℝ) : (1 + I * h) ≠ 0 := by
  intro H; have := congrArg Complex.re H; simp at this

theorem one_sub_I_mul (h : ℝ) : (1 - I * h) ≠ 0 := by
  intro H; have := congrArg Complex.re H; simp at this

theorem conj_omC (h : ℝ) : (starRingEnd ℂ) (omC h) = omB h := by
  simp [omC, omB, map_div₀, sub_eq_add_neg]

theorem omC_mul (h : ℝ) : omC h * omB h = 1 := by
  have := one_add_I_mul h; have := one_sub_I_mul h
  simp only [omC, omB]; field_simp

theorem conj_gC (h η : ℝ) : (starRingEnd ℂ) (gC h η) = gB h η := by
  simp [gC, gB, conj_omC]

theorem cm_Wm (h : ℝ) (X : Qubit) : cm (Wm h) X =
    !![omC h * X 0 0 * omB h, omC h * X 0 1; X 1 0 * omB h, X 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cm_apply, Wm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, conj_omC,
      Matrix.vecMul, dotProduct]

theorem herm_rsmul (r : ℝ) {M : Qubit} (hM : M.IsHermitian) : ((r : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]

theorem Phi_trace (h η Y : ℝ) (S : Qubit) : (Phi h η Y S).trace = S.trace := by
  have h1 := omC_mul h
  have h2 := conj_omC h
  simp [Phi, cm_Wm, mp_apply, sig, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  linear_combination ((1 - (η:ℂ)) * S 0 0) * h1

theorem Phi_herm (h η Y : ℝ) {X : Qubit} (hX : X.IsHermitian) : (Phi h η Y X).IsHermitian := by
  simp only [Phi, LinearMap.add_apply, LinearMap.smul_apply]
  refine Matrix.IsHermitian.add ?_ ?_
  · exact herm_rsmul _ (cm_herm _ hX)
  · exact herm_rsmul _ (mp_herm Matrix.isHermitian_one (sig_herm _) hX)

theorem Phi_psd (h η Y : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hz : ‖gC h η * x0C Y / η‖ ≤ 1) :
    (choi (Phi h η Y)).PosSemidef := by
  simp only [Phi, choi_add, choi_smul]
  refine ((cm_psd _).smul ?_).add ((mp_psd Matrix.PosSemidef.one (sig_psd _ hz)).smul ?_)
  · exact_mod_cast (sub_nonneg.mpr h1)
  · exact_mod_cast h0

theorem Phi_00 (h η Y : ℝ) (x xb : ℂ) :
    Phi h η Y !![1 / 2, x / 2; xb / 2, 1 / 2] 0 0 = 1 / 2 := by
  have h1 := omC_mul h
  simp [Phi, cm_Wm, mp_apply, sig, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  linear_combination ((1 - (η:ℂ)) / 2) * h1

theorem Phi_11 (h η Y : ℝ) (x xb : ℂ) :
    Phi h η Y !![1 / 2, x / 2; xb / 2, 1 / 2] 1 1 = 1 / 2 := by
  simp [Phi, cm_Wm, mp_apply, sig, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem Phi_01 (h η Y : ℝ) (hη : η ≠ 0) (x xb : ℂ) :
    Phi h η Y !![1 / 2, x / 2; xb / 2, 1 / 2] 0 1 =
      ((1 - η) * omC h * x + gC h η * x0C Y) / 2 := by
  have : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  simp [Phi, cm_Wm, mp_apply, sig, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  field_simp
  ring

theorem norm_one_add_I_mul (h : ℝ) : 1 ≤ ‖1 + I * h‖ := by
  have := Complex.abs_re_le_norm (1 + I * h); simpa using this

theorem norm_Y_add_I (Y : ℝ) : 1 ≤ ‖(Y : ℂ) + I‖ := by
  have := Complex.abs_im_le_norm ((Y : ℂ) + I); simpa using this

theorem gC_eq (h η : ℝ) : gC h η = (η + I * h * (2 - η)) / (1 + I * h) := by
  have := one_add_I_mul h
  simp only [gC, omC]; field_simp; ring

theorem gB_eq (h η : ℝ) : gB h η = (η - I * h * (2 - η)) / (1 - I * h) := by
  have := one_sub_I_mul h
  simp only [gB, omB]; field_simp; ring

section
variable {h η Y : ℝ} (hη : 0 < η) (hh0 : h ≠ 0) (hhs : |h| ≤ 1 / 2 ^ 60) (hηh : η ≤ h ^ 2)
  (hY : 4 * |h| * |Y| ≤ η)

include hη hhs hηh in
theorem gC_norm : ‖gC h η‖ ≤ η + 2 * |h| := by
  rw [gC_eq, norm_div]
  have h1 := norm_one_add_I_mul h
  have h2 : ‖(η : ℂ) + I * h * (2 - η)‖ ≤ η + 2 * |h| := by
    refine (norm_add_le _ _).trans ?_
    have : (2 : ℂ) - η = ((2 - η : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη]
    have : |h| ^ 2 = h ^ 2 := sq_abs h
    have hh1 : |h| ≤ 1 := hhs.trans (by norm_num)
    rw [abs_of_pos (a := 2 - η) (by nlinarith [abs_nonneg h])]
    nlinarith [abs_nonneg h]
  calc _ ≤ ‖(η : ℂ) + I * h * (2 - η)‖ / 1 := by gcongr
    _ ≤ _ := by rw [div_one]; exact h2

theorem x0C_norm : ‖x0C Y‖ ≤ |Y| / 2 := by
  rw [x0C, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := norm_Y_add_I Y
  calc _ ≤ ‖(1 / 2 : ℂ)‖ * |Y| / 1 := by gcongr
    _ = _ := by simp; ring

include hη hh0 hhs hηh hY in
theorem KC_norm : ‖KC h η Y - 1 / 2‖ ≤ 2 * |h| := by
  have e1 := one_add_I_mul h
  have e2 : (Y : ℂ) + I ≠ 0 := by
    intro H; have := congrArg Complex.im H; simp at this
  have e3 : (h : ℂ) ≠ 0 := by exact_mod_cast hh0
  have hK : KC h η Y - 1 / 2 = (((η - 2 * h * Y + 2 * h ^ 2 : ℝ) : ℂ) +
      I * ((-(h * η) - 2 * h ^ 2 * Y : ℝ) : ℂ)) / (4 * h * (1 + I * h) * (Y + I)) := by
    rw [KC, gC_eq]; field_simp; push_cast; ring_nf; rw [I_sq]; ring
  rw [hK, norm_div]
  have hd : 4 * |h| ≤ ‖4 * (h : ℂ) * (1 + I * h) * (Y + I)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have n1 := norm_one_add_I_mul h; have n2 := norm_Y_add_I Y
    simp only [Complex.norm_ofNat]
    have : 0 ≤ |h| := abs_nonneg h
    have : 1 ≤ ‖1 + I * (h : ℂ)‖ * ‖(Y : ℂ) + I‖ := by nlinarith
    nlinarith
  have hpos : 0 < |h| := abs_pos.mpr hh0
  have hh1 : |h| ≤ 1 := hhs.trans (by norm_num)
  have hhY : |h * Y| ≤ η / 4 := by rw [abs_mul]; linarith
  have hY2 := abs_le.mp hhY
  have hA : |η - 2 * h * Y + 2 * h ^ 2| ≤ 3 / 2 * η + 2 * h ^ 2 := by
    apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg h]
  have hB : |-(h * η) - 2 * h ^ 2 * Y| ≤ |h| * (3 / 2 * η) := by
    have : -(h * η) - 2 * h ^ 2 * Y = -(h * (η + 2 * (h * Y))) := by ring
    rw [this, abs_neg, abs_mul]
    gcongr
    apply abs_le.mpr; constructor <;> nlinarith
  have hnum : ‖((η - 2 * h * Y + 2 * h ^ 2 : ℝ) : ℂ) +
      I * ((-(h * η) - 2 * h ^ 2 * Y : ℝ) : ℂ)‖ ≤ 5 * h ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, one_mul]
    have : |h| * η ≤ η := by nlinarith
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have : h ^ 2 = |h| * |h| := by rw [← sq, sq_abs]
  nlinarith

include hη hh0 hhs hηh in
theorem qC_norm : ‖1 + qC h η‖ ≤ 6 * |h| := by
  have e1 := one_add_I_mul h
  have e2 := one_sub_I_mul h
  have hN : (η : ℂ) - I * h * (2 - η) ≠ 0 := by
    intro H; have := congrArg Complex.re H; simp at this; linarith
  have hN' : (η : ℂ) + I * h * (2 - η) ≠ 0 := by
    intro H; have := congrArg Complex.re H; simp at this; linarith
  have hq : 1 + qC h η = ((2 * (η + h ^ 2 * (2 - η)) : ℝ) : ℂ) /
      ((1 + I * h) * ((η : ℂ) - I * h * (2 - η))) := by
    rw [qC, gC_eq, gB_eq]; field_simp; push_cast; ring_nf; rw [I_sq]; ring
  rw [hq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |h| := abs_pos.mpr hh0
  have hh1 : |h| ≤ 1 := hhs.trans (by norm_num)
  have hη1 : η ≤ 1 := by nlinarith [sq_abs h]
  have hd : |h| ≤ ‖(η : ℂ) - I * h * (2 - η)‖ := by
    have := Complex.abs_im_le_norm ((η : ℂ) - I * h * (2 - η))
    have h3 : ((η : ℂ) - I * h * (2 - η)).im = -(h * (2 - η)) := by simp
    rw [h3, abs_neg, abs_mul, abs_of_pos (a := 2 - η) (by linarith)] at this
    nlinarith
  have n1 := norm_one_add_I_mul h
  rw [div_le_iff₀ (by nlinarith)]
  have : h ^ 2 = |h| * |h| := by rw [← sq, sq_abs]
  rw [abs_of_nonneg (by nlinarith)]
  have : |h| ≤ ‖1 + I * (h : ℂ)‖ * ‖(η : ℂ) - I * h * (2 - η)‖ := by nlinarith
  nlinarith

include hη hh0 hhs hηh hY in
theorem rot_norm : ‖gC h η * x0C Y / η‖ ≤ 1 := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
    div_le_one hη]
  have h1 := gC_norm hη hhs hηh
  have h2 := x0C_norm (Y := Y)
  have hpos : 0 < |h| := abs_pos.mpr hh0
  have hh1 : |h| ≤ 1 := hhs.trans (by norm_num)
  have hY1 : |Y| ≤ 1 := by nlinarith [sq_abs h, abs_nonneg Y]
  calc ‖gC h η‖ * ‖x0C Y‖ ≤ (η + 2 * |h|) * (|Y| / 2) := by gcongr
    _ ≤ η := by nlinarith [abs_nonneg Y]

end

theorem bnd_gen (K γ x0 q β : ℂ) (o ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2 ^ 60)
    (ho0 : 0 ≤ o) (ho1 : o ≤ 1) (hK : ‖K - 1 / 2‖ ≤ 2 * ε) (hγ : ‖γ‖ ≤ 3 * ε)
    (hx : ‖x0‖ ≤ ε) (hq : ‖1 + q‖ ≤ 6 * ε) (hβ : ‖β‖ = 1 / 8) :
    let b0 := (1 / 2) * (K - 1 / 2) + x0 * (-o * γ - β * (1 / 2) + q * β * (1 / 2))
    let c1 := (1 / 2 - K) + o * γ + β * x0 - ((1 / 2) * β / 2) * (1 + q)
    let c2 := ((1 / 2) * β / 2) * (1 + q) - q * β * x0
    ‖b0‖ + 2 * ‖c1 + c2‖ ≤ 1 / 32 ∧ ‖b0‖ + 2 * ‖I * (c1 - c2)‖ ≤ 1 / 32 := by
  intro b0 c1 c2
  have hq' : ‖q‖ ≤ 2 := by
    have : q = (1 + q) - 1 := by ring
    rw [this]; refine (norm_sub_le _ _).trans ?_; simp; nlinarith
  have no : ‖(o : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ho0]; exact ho1
  have hb0 : ‖b0‖ ≤ 2 * ε := by
    have i1 : ‖-o * γ - β * (1 / 2) + q * β * (1 / 2)‖ ≤ 1 * (3 * ε) + 1 / 16 + 2 * (1 / 8) / 2 := by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
      simp only [norm_mul, norm_neg, hβ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ho0]
      norm_num
      nlinarith [norm_nonneg γ, mul_le_mul ho1 hγ (norm_nonneg _) zero_le_one]
    calc ‖b0‖ ≤ ‖(1 / 2 : ℂ)‖ * ‖K - 1 / 2‖ + ‖x0‖ * ‖-o * γ - β * (1 / 2) + q * β * (1 / 2)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (1 / 2) * (2 * ε) + ε * (1 * (3 * ε) + 1 / 16 + 2 * (1 / 8) / 2) := by
          gcongr; simp
      _ ≤ 2 * ε := by nlinarith
  have hc1 : ‖c1‖ ≤ 6 * ε := by
    have : c1 = -(K - 1 / 2) + o * γ + β * x0 - (β / 4) * (1 + q) := by simp only [c1]; ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    simp only [norm_neg, norm_mul, norm_div, hβ, Complex.norm_ofNat]
    nlinarith [norm_nonneg γ, norm_nonneg x0, norm_nonneg (1 + q), mul_le_mul no hγ (norm_nonneg _) zero_le_one]
  have hc2 : ‖c2‖ ≤ ε := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_div, hβ, Complex.norm_ofNat]
    norm_num
    nlinarith [norm_nonneg x0, norm_nonneg q, norm_nonneg (1 + q), mul_le_mul hq' hx (norm_nonneg _) (by norm_num)]
  constructor
  · have := norm_add_le c1 c2; nlinarith
  · rw [norm_mul, Complex.norm_I, one_mul]
    have := norm_sub_le c1 c2; nlinarith

theorem conj_xx (t : ℝ) : (starRingEnd ℂ) (xx t) = (1 / 2) / (1 - I * t) := by
  simp [xx, map_div₀, sub_eq_add_neg, map_ofNat]

theorem gg_eq (y : Fin 2) (t : ℝ) :
    ((gg y t : ℝ) : ℂ) = 1 / 2 + bet (sg y) * xx t - bet (sg y) * (starRingEnd ℂ) (xx t) := by
  rw [conj_xx]
  have h1 : (1 + I * t) ≠ 0 := one_add_I_mul t
  have h2 : (1 - I * t) ≠ 0 := one_sub_I_mul t
  have h1' : (1 + (t:ℂ) * I) ≠ 0 := by rwa [mul_comm]
  have h2' : (1 - (t:ℂ) * I) ≠ 0 := by rwa [mul_comm]
  have h3 : (1 + (t:ℂ) ^ 2) = (1 + I * t) * (1 - I * t) := by ring_nf; rw [I_sq]; ring
  simp only [gg, bet, xx]
  push_cast
  rw [h3]
  field_simp
  ring_nf; rw [I_sq]; ring

theorem AA_eq (m : ℕ) (y : Fin 2) (t : ℝ) :
    ((AA m y t : ℝ) : ℂ) = off y + t / (4 * hh m y * (1 - YY m y * t)) -
      sg y * t * ((1 / gC (hh m y) (eta m) + 1 / gB (hh m y) (eta m)) / 2 +
        t * ((1 / gC (hh m y) (eta m) - 1 / gB (hh m y) (eta m)) / (2 * I))) / (8 * (1 + t ^ 2)) := by
  simp only [AA]
  push_cast
  rw [Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  have : rho m y = 1 / gC (hh m y) (eta m) := rfl
  rw [this, map_div₀, map_one, conj_gC]

theorem qstate_posDef' (t : ℝ) : (qstate t).PosDef := by
  have hz : ‖xx t / 2‖ ^ 2 ≤ 1 / 4 * (1 / 4) := by
    have : ‖xx t‖ ≤ 1 / 2 := by
      rw [xx, norm_div]
      have := norm_one_add_I_mul t
      calc _ ≤ ‖(1 / 2 : ℂ)‖ / 1 := by gcongr
        _ = 1 / 2 := by simp
    rw [norm_div]; simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg (xx t)]
  have h1 := psd2 (1 / 4) (1 / 4) (xx t / 2) (by norm_num) hz
  have hI : ((1 / 4 : ℂ) • (1 : Qubit)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num [Complex.lt_def])
  convert Matrix.PosDef.posSemidef_add h1 hI using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [qstate, map_ofNat] <;> norm_num

theorem choi_zero : choi (0 : Qubit →ₗ[ℂ] Qubit) = 0 := by
  ext ⟨a, j⟩ ⟨b, k⟩; simp [choi]

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

theorem par (y : Fin 2) : 0 < eta m ∧ hh m y ≠ 0 ∧ |hh m y| ≤ 1 / 2 ^ 60 ∧
    eta m ≤ hh m y ^ 2 ∧ 4 * |hh m y| * |YY m y| ≤ eta m ∧ uu m ≤ |hh m y| ∧
    sg y ^ 2 = 1 ∧ 0 ≤ off y ∧ off y ≤ 1 := by
  have hu := uu_pos hm
  have hus := uu_small hm
  have hv := vv_pos hm
  have hvs := vv_small hm
  have huv := uu_lt_vv hm
  have he := eta_pos hm
  have hee := eta_eq hm
  have hc := cst_eq
  have hu8 : uu m ^ 8 ≤ uu m ^ 2 := by
    have : uu m ≤ 1 := hus.trans (by norm_num)
    have : uu m ^ 6 ≤ 1 := pow_le_one₀ hu.le this
    nlinarith [pow_pos hu 2]
  have hη : eta m ≤ uu m ^ 2 := by
    rw [hee, hc]; exact (mul_le_of_le_one_left (pow_pos hu 8).le (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))).trans hu8
  fin_cases y
  · simp [hh, YY, sg, off]
    refine ⟨he, hv.ne', ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos hv]; linarith [show (1:ℝ) / 2 ^ 63 ≤ 1 / 2 ^ 60 by norm_num]
    · nlinarith
    · rw [abs_of_pos hv, abs_div, abs_of_pos he, abs_of_pos (by positivity : (0:ℝ) < 16 * vv m)]
      field_simp; nlinarith
    · rw [abs_of_pos hv]; linarith
  · simp [hh, YY, sg, off]
    refine ⟨he, hu.ne', ?_, ?_, ?_, ?_⟩
    · rw [abs_of_pos hu]; linarith [show (1:ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 60 by norm_num]
    · exact hη
    · rw [abs_of_pos hu, abs_div, abs_neg, abs_of_pos he, abs_of_pos (by positivity : (0:ℝ) < 4 * uu m)]
      field_simp; rfl
    · rw [abs_of_pos hu]

theorem ret (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ uu m / 2) (y : Fin 2) :
    ((AA m y t : ℝ) : ℂ) • Phi (hh m y) (eta m) (YY m y) (qstate t) +
      Psi (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        (qstate t) = ((rawOut m t y : ℝ) : ℂ) • qstate t := by
  obtain ⟨hη, hh0, hhs, hηh, hY, hu, he, ho0, ho1⟩ := par hm y
  have hγ0 : gC (hh m y) (eta m) ≠ 0 := by
    rw [gC_eq]; refine div_ne_zero ?_ (one_add_I_mul _)
    intro H; have := congrArg Complex.re H; simp at this; linarith
  have hγb : gB (hh m y) (eta m) ≠ 0 := by
    rw [gB_eq]; refine div_ne_zero ?_ (one_sub_I_mul _)
    intro H; have := congrArg Complex.re H; simp at this; linarith
  have hYt : 1 - YY m y * t ≠ 0 := by
    have hh1 : |hh m y| ≤ 1 := hhs.trans (by norm_num)
    have h2 : |YY m y * t| ≤ eta m / 4 := by
      rw [abs_mul, abs_of_nonneg ht0]
      have : t ≤ |hh m y| := by linarith [uu_pos hm]
      nlinarith [abs_nonneg (YY m y)]
    have h3 : eta m ≤ 1 := by nlinarith [sq_abs (hh m y), abs_nonneg (hh m y)]
    have := (abs_le.mp h2).2
    intro H; linarith
  have key := key_abs t (hh m y) (YY m y) (sg y) (off y) (eta m) (omC (hh m y))
    (gC (hh m y) (eta m)) (gB (hh m y) (eta m)) rfl hγ0 hγb hh0 hYt
  dsimp only at key
  have hq : qstate t = !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2] := rfl
  have hHq : (qstate t).IsHermitian := (qstate_posDef' t).isHermitian
  have hM := (herm_rsmul (AA m y t) (Phi_herm (hh m y) (eta m) (YY m y) hHq)).add
    (Psi_herm (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y)) hHq)
  have hR := herm_rsmul (rawOut m t y) hHq
  rw [hq] at hM hR ⊢
  have hη0 : eta m ≠ 0 := hη.ne'
  have h00 := Phi_00 (hh m y) (eta m) (YY m y) (xx t) ((starRingEnd ℂ) (xx t))
  have h11 := Phi_11 (hh m y) (eta m) (YY m y) (xx t) ((starRingEnd ℂ) (xx t))
  have h01 := Phi_01 (hh m y) (eta m) (YY m y) hη0 (xx t) ((starRingEnd ℂ) (xx t))
  have g00 := Psi_00 (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        (xx t) ((starRingEnd ℂ) (xx t))
  have g11 := Psi_11 (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        (xx t) ((starRingEnd ℂ) (xx t))
  have g01 := Psi_01 (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        (xx t) ((starRingEnd ℂ) (xx t))
  have hg := gg_eq y t
  have hA := AA_eq m y t
  have hcx := conj_xx t
  have E01 : (((AA m y t : ℝ) : ℂ) • Phi (hh m y) (eta m) (YY m y)
      !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2] +
      Psi (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]) 0 1 =
      (((rawOut m t y : ℝ) : ℂ) • !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]) 0 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h01, g01]
    simp only [rawOut, Complex.ofReal_add, hg]
    rw [hcx, hA]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    simp only [b0C, c1C, c2C, KC, qC, x0C, bet, xx] at key ⊢
    linear_combination (1 / 2 : ℂ) * key
  have E00 : (((AA m y t : ℝ) : ℂ) • Phi (hh m y) (eta m) (YY m y)
      !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2] +
      Psi (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]) 0 0 =
      (((rawOut m t y : ℝ) : ℂ) • !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]) 0 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h00, g00]
    simp only [rawOut, Complex.ofReal_add, hg]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    ring
  have E11 : (((AA m y t : ℝ) : ℂ) • Phi (hh m y) (eta m) (YY m y)
      !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2] +
      Psi (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
        (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
        !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]) 1 1 =
      (((rawOut m t y : ℝ) : ℂ) • !![1 / 2, xx t / 2; (starRingEnd ℂ) (xx t) / 2, 1 / 2]) 1 1 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h11, g11]
    simp only [rawOut, Complex.ofReal_add, hg]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact E00
  · exact E01
  · exact (hM.apply 1 0).symm.trans ((congrArg star E01).trans (hR.apply 1 0))
  · exact E11
end

/-- The instrument. -/
def Aq (m : ℕ) (y : Fin 2) (x : Fin 3) : Module.End ℂ Qubit :=
  if x = 2 then
    Psi (sg y) (b0C (hh m y) (eta m) (YY m y) (sg y) (off y))
      (c1C (hh m y) (eta m) (YY m y) (sg y) (off y)) (c2C (hh m y) (eta m) (YY m y) (sg y))
  else if x = Fin.castSucc y then Phi (hh m y) (eta m) (YY m y) else 0

theorem quantum_raw_aux {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    ∃ A : Fin 2 → Fin 3 → Module.End ℂ Qubit,
      (∀ y x, (choi (A y x)).PosSemidef) ∧
      (∀ x (S : Qubit), ∑ y, (A y x S).trace = S.trace) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ uu m / 2 → ∀ y : Fin 2,
        ∑ x, ((raw m t x : ℝ) : ℂ) • A y x (qstate t) = ((rawOut m t y : ℝ) : ℂ) • qstate t := by
  refine ⟨Aq m, ?_, ?_, ?_⟩
  · intro y x
    obtain ⟨hη, hh0, hhs, hηh, hY, hu, he, ho0, ho1⟩ := par hm y
    have hpos : 0 < |hh m y| := abs_pos.mpr hh0
    have hh1 : |hh m y| ≤ 1 := hhs.trans (by norm_num)
    have hsq : hh m y ^ 2 = |hh m y| * |hh m y| := by rw [← sq, sq_abs]
    have hη1 : eta m ≤ |hh m y| := by nlinarith
    unfold Aq
    split_ifs
    · have hγ : ‖gC (hh m y) (eta m)‖ ≤ 3 * |hh m y| := by
        have := gC_norm hη hhs hηh; linarith
      have hx : ‖x0C (YY m y)‖ ≤ |hh m y| := by
        have := x0C_norm (Y := YY m y)
        have : |YY m y| ≤ |hh m y| := by nlinarith [abs_nonneg (YY m y)]
        linarith
      have hβ : ‖bet (sg y)‖ = 1 / 8 := by
        rw [bet, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        have : |sg y| = 1 := by
          have := sq_abs (sg y)
          nlinarith [abs_nonneg (sg y), sq_nonneg (|sg y| - 1), sq_nonneg (|sg y| + 1)]
        rw [this]; norm_num
      have hb := bnd_gen (KC (hh m y) (eta m) (YY m y)) (gC (hh m y) (eta m)) (x0C (YY m y))
        (qC (hh m y) (eta m)) (bet (sg y)) (off y) |hh m y| (abs_nonneg _) hhs ho0 ho1
        (KC_norm hη hh0 hhs hηh hY) hγ hx (qC_norm hη hh0 hhs hηh) hβ
      dsimp only at hb
      exact Psi_psd _ he _ _ _ hb.1 hb.2
    · exact Phi_psd _ _ _ hη.le (by nlinarith) (rot_norm hη hh0 hhs hηh hY)
    · rw [choi_zero]; exact Matrix.PosSemidef.zero
  · intro x S
    fin_cases x
    · simp [Aq, Fin.sum_univ_two, Phi_trace]
    · simp [Aq, Fin.sum_univ_two, Phi_trace]
    · simp [Aq, Fin.sum_univ_two, Psi_trace]
      simp [Gm, bet, sg, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
  · intro t ht0 ht1 y
    rw [← ret hm t ht0 ht1 y]
    fin_cases y <;> simp [Aq, raw, Fin.sum_univ_three]

end QuantumAux

open QuantumAux

theorem qstate_posDef (t : ℝ) : (qstate t).PosDef := qstate_posDef' t

theorem qstate_trace (t : ℝ) : (qstate t).trace = 1 := by
  simp [qstate, Matrix.trace_fin_two]; norm_num

/-- The common instrument: CP branches, trace-preserving totals, and the raw (unnormalised)
exact product return on the whole interval `0 ≤ t ≤ u/2`. -/
theorem quantum_raw {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    ∃ A : Fin 2 → Fin 3 → Module.End ℂ Qubit,
      (∀ y x, (choi (A y x)).PosSemidef) ∧
      (∀ x (S : Qubit), ∑ y, (A y x S).trace = S.trace) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ uu m / 2 → ∀ y : Fin 2,
        ∑ x, ((raw m t x : ℝ) : ℂ) • A y x (qstate t) = ((rawOut m t y : ℝ) : ℂ) • qstate t :=
  quantum_raw_aux hm

end Release010.TwoThirds

#print axioms Release010.TwoThirds.qstate_posDef
#print axioms Release010.TwoThirds.qstate_trace
#print axioms Release010.TwoThirds.quantum_raw
