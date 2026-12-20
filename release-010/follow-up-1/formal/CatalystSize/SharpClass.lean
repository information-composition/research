import CatalystSize.SharpFamily
import CatalystSize.ApproximateClass

/-! # Classical product continuation and double-point conditions for the rare input -/

open Polynomial Matrix Finset
open scoped Matrix

noncomputable section
namespace Release010.Sharp

def Dp {K : Type*} [Ring K] : K[X] := X^2-C 2*X^4
def Up {K : Type*} [Ring K] : K[X] := C 2*X+C 2*X^3
def Vp {K : Type*} [Ring K] : K[X] := C 2-X^2
def Hp {K : Type*} [Ring K] : K[X] := C 2+C 4*X^2+C 2*X^4
def Ψp {K : Type*} [Ring K] : K[X] := C 2*X-C 2*X^3

def inputNumerator (δ : ℝ) (x : Fin 3) : ℝ[X] :=
  ![C (1/2)*Dp - C (δ^2)*Vp + C (δ/(2*μ))*Up,
    C (1/2)*Dp - C (δ^2)*Vp - C (δ/(2*μ))*Up,
    C (2*δ^2)*Vp] x

private theorem degree_bound (δ : ℝ) (x : Fin 3) :
    (inputNumerator δ x).natDegree ≤ 4 := by
  have hD : (Dp : ℝ[X]).natDegree ≤ 4 := by
    unfold Dp
    compute_degree!
  have hU : (Up : ℝ[X]).natDegree ≤ 4 := by
    unfold Up
    compute_degree!
  have hV : (Vp : ℝ[X]).natDegree ≤ 4 := by
    unfold Vp
    compute_degree!
  fin_cases x
  · exact natDegree_add_le_of_le (natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans hD) ((natDegree_C_mul_le _ _).trans hV))
      ((natDegree_C_mul_le _ _).trans hU)
  · exact natDegree_sub_le_of_le (natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans hD) ((natDegree_C_mul_le _ _).trans hV))
      ((natDegree_C_mul_le _ _).trans hU)
  · exact (natDegree_C_mul_le _ _).trans hV

private theorem eval_input (δ z : ℝ) (hz : D z ≠ 0) (x : Fin 3) :
    (inputNumerator δ x).eval z = D z * input δ z x := by
  fin_cases x <;> simp [inputNumerator, input, Dp, Up, Vp, u, v, μ] <;>
    field_simp <;> simp [D]

private theorem eval₂_input (δ : ℝ) (z : ℂ) (hz : D z ≠ 0) (x : Fin 3) :
    (inputNumerator δ x).eval₂ Complex.ofRealHom z = D z * input (δ : ℂ) z x := by
  fin_cases x <;>
    norm_num [inputNumerator, input, Dp, Up, Vp, u, v, μ, eval₂_pow,
      show (2 : ℝ[X]) = C (2 : ℝ) by norm_num [C_ofNat]] <;>
    field_simp <;> simp [D] <;> ring

/-- Every real polynomial of degree at most four has this decomposition. -/
private theorem quartic (P : ℝ[X]) (hP : P.natDegree ≤ 4) :
    ∃ a b c e f : ℝ, P = C a * Dp + C b * Up + C c * Vp + C e * Hp + C f * Ψp := by
  let p := P.coeff
  refine ⟨p 0/12+p 2/6-5*p 4/12, (p 1+p 3)/4, 5*p 0/12-p 2/6-p 4/12,
    p 0/12+p 2/6+p 4/12, (p 1-p 3)/4, ?_⟩
  ext n
  have h (k : ℕ) (hk : 4 < k) : P.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hk)
  simp only [Dp, Up, Vp, Hp, Ψp, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases lt_or_ge 4 n with hlt | hle
  · have hn (k : ℕ) (hk : k ≤ 4) : n ≠ k := by omega
    simp [h n hlt, hn 0 (by decide), Ne.symm (hn 1 (by decide)),
      hn 2 (by decide), hn 3 (by decide), hn 4 (by decide)]
  · interval_cases n <;> norm_num [p] <;> ring

private theorem quartic_eval (a b c e f : ℝ) (z : ℂ) (hz : D z ≠ 0) :
    (C a * Dp + C b * Up + C c * Vp + C e * Hp + C f * Ψp).eval₂
      Complex.ofRealHom z / D z =
        (a : ℂ) + (b : ℂ)*u z + (c : ℂ)*v z + (e : ℂ)*h z + (f : ℂ)*ψ z := by
  norm_num [Dp, Up, Vp, Hp, Ψp, eval₂_pow, u, v, h, ψ,
    show (2 : ℝ[X]) = C (2 : ℝ) by norm_num [C_ofNat],
    show (4 : ℝ[X]) = C (4 : ℝ) by norm_num [C_ofNat]]
  field_simp
  simp [D]
  ring

private def cross (r : ℝ) : ℂ := ((r : ℂ) + Complex.I)/2

private theorem cross_values (r : ℝ) (hr : r^2 = 3) :
    D (cross r) ≠ 0 ∧ u (cross r) = 2*Complex.I ∧ v (cross r) = 1 ∧
    h (cross r) = 2*(r : ℂ)*Complex.I ∧ ψ (cross r) = 2*(r : ℂ)/3 := by
  have hr' : (r : ℂ)^2 = 3 := by exact_mod_cast hr
  have hr₃ : (r : ℂ)^3 = 3*(r : ℂ) := by rw [pow_succ, hr']
  have hr₄ : (r : ℂ)^4 = 9 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hr']
    norm_num
  have hd : D (cross r) = (3 - (r : ℂ)*Complex.I)/2 := by
    simp only [D, cross]
    ring_nf
    simp only [Complex.I_sq, hr', hr₃, hr₄, show Complex.I ^ 3 = -Complex.I by
      rw [pow_succ, Complex.I_sq]; ring, show Complex.I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num]
    ring_nf

  have hn : D (cross r) ≠ 0 := by
    intro he
    rw [hd] at he
    have hre := congrArg Complex.re he
    norm_num [Complex.div_re, Complex.mul_re, Complex.sub_re] at hre
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [u, v, h, ψ]
    apply (div_eq_iff hn).mpr
    rw [hd]
    simp only [cross]
    ring_nf
    simp only [Complex.I_sq, hr', hr₃, hr₄, show Complex.I ^ 3 = -Complex.I by
      rw [pow_succ, Complex.I_sq]; ring, show Complex.I ^ 4 = 1 by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num]
    ring_nf

private theorem cross_input (δ r : ℝ) (hr : r^2 = 3) :
    input (δ : ℂ) (cross r) =
      (![1/2-(δ : ℂ)^2+64*(δ : ℂ)*Complex.I,
         1/2-(δ : ℂ)^2-64*(δ : ℂ)*Complex.I, 2*(δ : ℂ)^2] : Fin 3 → ℂ) := by
  obtain ⟨_, hu, hv, _, _⟩ := cross_values r hr
  funext x
  fin_cases x <;> simp [input, hu, hv, μ] <;> ring

private theorem affine_of_gluing (P : ℝ[X]) (hP : P.natDegree ≤ 4)
    (hglue : P.eval₂ Complex.ofRealHom (cross (Real.sqrt 3)) / D (cross (Real.sqrt 3)) =
      P.eval₂ Complex.ofRealHom (cross (-Real.sqrt 3)) / D (cross (-Real.sqrt 3))) :
    ∃ a b c : ℝ, P = C a * Dp + C b * Up + C c * Vp := by
  obtain ⟨a,b,c,e,f,hform⟩ := quartic P hP
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr' : (-r)^2 = 3 := by simpa using hr
  have hpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨hD, hu, hv, hh, hψ⟩ := cross_values r hr
  obtain ⟨hD', hu', hv', hh', hψ'⟩ := cross_values (-r) hr'
  change P.eval₂ Complex.ofRealHom (cross r) / D (cross r) =
    P.eval₂ Complex.ofRealHom (cross (-r)) / D (cross (-r)) at hglue
  rw [hform, quartic_eval _ _ _ _ _ _ hD, quartic_eval _ _ _ _ _ _ hD',
    hu, hv, hh, hψ, hu', hv', hh', hψ'] at hglue
  have hre := congrArg Complex.re hglue
  have him := congrArg Complex.im hglue
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im] at hre him
  have hf : f = 0 := by
    rcases hre with heq | hzero
    · exfalso
      linarith
    · exact hzero
  have he : e = 0 := by
    by_contra hne
    apply mul_ne_zero hne hpos.ne'
    linarith
  refine ⟨a,b,c,?_⟩
  simp [hform, he, hf]

#print axioms affine_of_gluing

open Approximate (treeCoefficient treeCoefficient_nonneg treeValue treeValue_cofactor
  treeValueComplex treeCoefficient_sum_pos eigen_quotient_polynomial)

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

private def U (A : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (r : Z) : ℝ[X] :=
  ∑ f : Z → Z × Fin 3, C (treeCoefficient A r f) *
    ∏ j ∈ Finset.univ.erase r, inputNumerator δ (f j).2

private def V (B : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) : Matrix Z Z ℝ[X] :=
  fun j k => ∑ x, C (B x j k) * inputNumerator δ x

omit [Nonempty Z] in
private theorem U_degree (A : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (r : Z) :
    (U A δ r).natDegree ≤ 4 * (Fintype.card Z - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro f _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have h := Finset.sum_le_sum (s := Finset.univ.erase r)
    (fun j _ => degree_bound δ (f j).2)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r), mul_comm] using h

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] in
private theorem V_degree (B : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (j k : Z) :
    (V B δ j k).natDegree ≤ 4 :=
  natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_C_mul_le _ _).trans (degree_bound δ x)

omit [Nonempty Z] in
private theorem U_eval (A : Fin 3 → Matrix Z Z ℝ) (δ z : ℝ) (hz : D z ≠ 0) (r : Z) :
    (U A δ r).eval z = D z ^ (Fintype.card Z - 1) * treeValue A (input δ z) r := by
  simp only [U, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_input δ z hz,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, treeValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ac_rfl

omit [Nonempty Z] in
private theorem U_eval₂ (A : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (z : ℂ) (hz : D z ≠ 0) (r : Z) :
    (U A δ r).eval₂ Complex.ofRealHom z =
      D z ^ (Fintype.card Z - 1) * treeValueComplex A (input (δ : ℂ) z) r := by
  simp only [U, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_finset_prod,
    eval₂_input δ z hz, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, treeValueComplex,
    Finset.mul_sum, Approximate.ofRealHom_eq_cast]
  apply Finset.sum_congr rfl
  intro f _
  ac_rfl

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] in
private theorem V_eval (B : Fin 3 → Matrix Z Z ℝ) (δ z : ℝ) (hz : D z ≠ 0) (j k : Z) :
    (V B δ j k).eval z = D z * inputAverage B (input δ z) j k := by
  simp only [V, eval_finset_sum, eval_mul, eval_C, eval_input δ z hz,
    inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

private def averageComplex (B : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℂ) (j k : Z) : ℂ :=
  ∑ x, p x * (B x j k : ℂ)

omit [Fintype Z] [DecidableEq Z] [Nonempty Z] in
private theorem V_eval₂ (B : Fin 3 → Matrix Z Z ℝ) (δ : ℝ) (z : ℂ) (hz : D z ≠ 0) (j k : Z) :
    (V B δ j k).eval₂ Complex.ofRealHom z = D z * averageComplex B (input (δ : ℂ) z) j k := by
  simp only [V, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_input δ z hz,
    averageComplex, Approximate.ofRealHom_eq_cast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

private theorem product_near_one {ι : Type*} (S : Finset ι) (z : ι → ℂ) {e : ℝ}
    (he : 0 ≤ e) (hz : ∀ j ∈ S, ‖z j - 1‖ ≤ e) (hS : 2 * (S.card : ℝ) * e ≤ 1) :
    ‖(∏ j ∈ S, z j) - 1‖ ≤ 2 * (S.card : ℝ) * e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hcard : ((insert j S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    rw [hcard] at hS ⊢
    have hS' : 2 * (S.card : ℝ) * e ≤ 1 := by linarith
    have hprod := ih (fun k hk => hz k (Finset.mem_insert_of_mem hk)) hS'
    have hnorm : ‖∏ k ∈ S, z k‖ ≤ 2 := by
      have h := norm_add_le ((∏ k ∈ S, z k) - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at h
      linarith
    rw [Finset.prod_insert hj, show z j * (∏ k ∈ S, z k) - 1 =
      (z j - 1) * (∏ k ∈ S, z k) + ((∏ k ∈ S, z k) - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hh := mul_le_mul (hz j (Finset.mem_insert_self j S)) hnorm (norm_nonneg _) he
    linarith

omit [Nonempty Z] in
private theorem tree_sum_pos (A : Fin 3 → Matrix Z Z ℝ)
    (hA : ∀ x j k, 0 ≤ A x j k)
    (hw : 0 < ∑ r : Z, ∑ f : Z → Z × Fin 3, treeCoefficient A r f)
    (p : Fin 3 → ℝ) (hp : ∀ x, 0 < p x) :
    0 < ∑ r, treeValue A p r := by
  have hex : ∃ r : Z, 0 < ∑ f : Z → Z × Fin 3, treeCoefficient A r f := by
    by_contra! hh
    exact (not_lt_of_ge (Finset.sum_nonpos fun r _ => hh r)) hw
  obtain ⟨r, hr⟩ := hex
  have hex' : ∃ f : Z → Z × Fin 3, 0 < treeCoefficient A r f := by
    by_contra! hh
    exact (not_lt_of_ge (Finset.sum_nonpos fun f _ => hh f)) hr
  obtain ⟨f, hf⟩ := hex'
  have hnon (r : Z) (f : Z → Z × Fin 3) :
      0 ≤ treeCoefficient A r f * ∏ j ∈ Finset.univ.erase r, p (f j).2 :=
    mul_nonneg (treeCoefficient_nonneg A hA r f) (Finset.prod_nonneg fun j _ => (hp _).le)
  have hv : 0 < treeValue A p r := by
    refine (mul_pos hf (Finset.prod_pos (s := Finset.univ.erase r) fun j _ => hp (f j).2)).trans_le ?_
    exact Finset.single_le_sum (fun f _ => hnon r f) (Finset.mem_univ f)
  exact hv.trans_le (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun f _ => hnon r f)
    (Finset.mem_univ r))

/-- Compare each complex tree monomial to the same monomial at a positive reference row. -/
private theorem tree_sum_ne_zero (A : Fin 3 → Matrix Z Z ℝ) (hA : ∀ x j k, 0 ≤ A x j k)
    (hw : 0 < ∑ r : Z, ∑ f : Z → Z × Fin 3, treeCoefficient A r f)
    (p : Fin 3 → ℂ) (p₀ : Fin 3 → ℝ) (hp₀ : ∀ x, 0 < p₀ x) {e : ℝ}
    (he : 0 ≤ e) (hp : ∀ x, ‖p x / (p₀ x : ℂ) - 1‖ ≤ e)
    (hsmall : 2 * ((Fintype.card Z - 1 : ℕ) : ℝ) * e < 1) :
    (∑ r, treeValueComplex A p r) ≠ 0 := by
  let n := Fintype.card Z - 1
  let c (r : Z) (f : Z → Z × Fin 3) :=
    treeCoefficient A r f * ∏ j ∈ Finset.univ.erase r, p₀ (f j).2
  let ratio (x : Fin 3) := p x / (p₀ x : ℂ)
  let T : ℝ := ∑ r : Z, ∑ f : Z → Z × Fin 3, c r f
  let S : ℂ := ∑ r : Z, treeValueComplex A p r
  have hT : 0 < T := tree_sum_pos A hA hw p₀ hp₀
  have hc (r f) : 0 ≤ c r f := mul_nonneg (treeCoefficient_nonneg A hA r f)
    (Finset.prod_nonneg fun j _ => (hp₀ _).le)
  have hS : S = ∑ r : Z, ∑ f : Z → Z × Fin 3, (c r f : ℂ) *
      ∏ j ∈ Finset.univ.erase r, ratio (f j).2 := by
    simp only [S, treeValueComplex, c, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc,
      ← Finset.prod_mul_distrib, ratio]
    congr 1
    funext r
    congr 1
    funext f
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    field_simp [show (p₀ (f j).2 : ℂ) ≠ 0 by exact_mod_cast (hp₀ _).ne']
  have hdiff : ‖S - (T : ℂ)‖ ≤ (2 * (n : ℝ) * e) * T := by
    simp only [hS, T, Complex.ofReal_sum, ← Finset.sum_sub_distrib, ← mul_sub_one, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc r f), mul_comm (2 * (n : ℝ) * e)]
    apply mul_le_mul_of_nonneg_left _ (hc r f)
    simpa only [n, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] using
      product_near_one (Finset.univ.erase r) (fun j => ratio (f j).2) he (fun j _ => hp (f j).2)
        (by simpa only [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] using hsmall.le)
  intro hzero
  change S = 0 at hzero
  rw [hzero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT] at hdiff
  exact (not_lt_of_ge hdiff) (by simpa using (mul_lt_mul_of_pos_right hsmall hT))

private theorem cross_tree_nonzero (A : Fin 3 → Matrix Z Z ℝ) (hA : ∀ x j k, 0 ≤ A x j k)
    (hw : 0 < ∑ r : Z, ∑ f : Z → Z × Fin 3, treeCoefficient A r f) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ d)
    (hs : 2 * ((Fintype.card Z - 1 : ℕ) : ℝ) * (192*δ) < 1)
    (r : ℝ) (hr : r^2 = 3) :
    (∑ j, treeValueComplex A (input (δ : ℂ) (cross r)) j) ≠ 0 := by
  let p₀ : Fin 3 → ℝ := ![1/2-δ^2, 1/2-δ^2, 2*δ^2]
  have hd' : δ ≤ 1/4 := hδ'.trans (by norm_num [d])
  have hd₂ : δ^2 ≤ (1/4)^2 := pow_le_pow_left₀ hδ.le hd' 2
  have hmain : 1/3 ≤ 1/2-δ^2 := by linarith
  have hp₀ (x : Fin 3) : 0 < p₀ x := by
    fin_cases x <;> simp [p₀] <;> first | positivity | linarith
  apply tree_sum_ne_zero A hA hw _ p₀ hp₀ (show 0 ≤ 192*δ by positivity) _ hs
  rw [cross_input δ r hr]
  intro x
  have hratio {a : ℝ} (ha : |a| = 1) :
      ‖(((1/2-δ^2 : ℝ) : ℂ) + (a : ℂ)*64*(δ : ℂ)*Complex.I) /
        ((1/2-δ^2 : ℝ) : ℂ) - 1‖ ≤ 192*δ := by
    have hn : (↑(1/2-δ^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1/2-δ^2 by linarith).ne'
    rw [show (((1/2-δ^2 : ℝ) : ℂ) + (a : ℂ)*64*(δ : ℂ)*Complex.I) /
        ((1/2-δ^2 : ℝ) : ℂ) - 1 =
          ((a : ℂ)*64*(δ : ℂ)*Complex.I)/((1/2-δ^2 : ℝ) : ℂ) by rw [add_div, div_self hn]; ring,
      norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      ha, abs_of_pos hδ, abs_of_pos (show 0 < 1/2-δ^2 by linarith)]
    norm_num
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hmain hδ.le]
  fin_cases x
  · simpa [p₀] using hratio (a := 1) (by norm_num)
  · simpa [p₀, sub_eq_add_neg] using hratio (a := -1) (by norm_num)
  · have hne : (2 : ℂ)*(δ : ℂ)^2 ≠ 0 := by exact_mod_cast (show 2*δ^2 ≠ 0 by positivity)
    simp [p₀, hne, hδ.le]

#print axioms cross_tree_nonzero

private theorem cofactor_product (A B : Fin 3 → Matrix Z Z ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ x, 0 < p x) (hA : ∀ x j k, 0 ≤ A x j k)
    (hc : ∀ k, ∑ j, inputAverage A p j k = 1)
    (hirred : ∀ j k, Relation.ReflTransGen (fun j k => 0 < inputAverage A p k j) j k)
    (r : Z → ℝ) (hr : ∀ j, 0 < r j) (hrstat : inputAverage A p *ᵥ r = r)
    (g : ℝ) (hprod : inputAverage B p *ᵥ r = g • r) :
    (∀ j, 0 < treeValue A p j) ∧ inputAverage B p *ᵥ treeValue A p = g • treeValue A p := by
  let v := treeValue A p
  have hT (j k : Z) : 0 ≤ inputAverage A p j k := by
    simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (hA x j k)
  obtain ⟨hstat, hne⟩ := stationary_diagonalCofactors (inputAverage A p) hT hc hirred
  simp_rw [← treeValue_cofactor A p (hp 0).ne' hc] at hstat hne
  have hv (j : Z) : 0 < v j := by
    refine lt_of_le_of_ne ?_ (hne j).symm
    apply Finset.sum_nonneg
    intro f _
    exact mul_nonneg (treeCoefficient_nonneg A hA j f)
      (Finset.prod_nonneg fun k _ => (hp _).le)
  refine ⟨hv, ?_⟩
  let D := ∑ j, v j
  let S := ∑ j, r j
  have hD : 0 < D := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hS : 0 < S := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have he : D⁻¹ • v = S⁻¹ • r := by
    apply stationary_probability_unique (inputAverage A p) hT hirred
    · exact fun j => mul_pos (inv_pos.mpr hS) (hr j)
    · rw [Matrix.mulVec_smul, show inputAverage A p *ᵥ v = v from hstat]
    · rw [Matrix.mulVec_smul, hrstat]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show D = ∑ j, v j from rfl,
        inv_mul_cancel₀ hD.ne']
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← show S = ∑ j, r j from rfl,
        inv_mul_cancel₀ hS.ne']
  apply smul_right_injective (Z → ℝ) (inv_ne_zero hD.ne')
  change D⁻¹ • (inputAverage B p *ᵥ v) = D⁻¹ • (g • v)
  rw [← Matrix.mulVec_smul, smul_comm (D⁻¹) g, he, Matrix.mulVec_smul, hprod, smul_comm]

omit [DecidableEq Z] in
/-- Clearing a common input denominator of degree at most `d` leaves a product
defect of degree at most `d(2b-1)` on a class of `b` labels. The tree column
has degree at most `d(b-1)` and the branch numerator has degree at most `d`. -/
theorem product_defect_degree (d : ℕ) (U : Z → ℝ[X]) (V : Matrix Z Z ℝ[X])
    (hU : ∀ j, (U j).natDegree ≤ d*(Fintype.card Z-1))
    (hV : ∀ j k, (V j k).natDegree ≤ d) (j : Z) :
    ((∑ k, U k) * (V *ᵥ U) j - (∑ k, (V *ᵥ U) k) * U j).natDegree ≤
      d*(2*Fintype.card Z-1) := by
  let n := Fintype.card Z-1
  have hsum : (∑ k, U k).natDegree ≤ d*n :=
    natDegree_sum_le_of_forall_le _ _ (fun k _ => hU k)
  have hmul (j : Z) : ((V *ᵥ U) j).natDegree ≤ d+d*n := by
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact natDegree_mul_le.trans (Nat.add_le_add (hV j k) (hU k))
  have hnum : (∑ j, (V *ᵥ U) j).natDegree ≤ d+d*n :=
    natDegree_sum_le_of_forall_le _ _ (fun j _ => hmul j)
  have hb : 0 < Fintype.card Z := Fintype.card_pos
  have hcard : 2*Fintype.card Z-1 = 1+n+n := by dsimp [n]; omega
  rw [hcard, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  refine (natDegree_sub_le_of_le (m := d+d*n+d*n) (n := d+d*n+d*n) ?_ ?_).trans
    (max_le le_rfl le_rfl)
  · exact natDegree_mul_le.trans ((Nat.add_le_add hsum (hmul j)).trans (by omega))
  · exact natDegree_mul_le.trans (Nat.add_le_add hnum (hU j))

/-- On a fixed irreducible class, either the sampled products have a nonzero
quartic-curve defect, or the class has a global affine response bounded at all
positive rows on the curve. -/
theorem irreducible_class_response {I : Type*} [DecidableEq I]
    (nodes : Finset I) (z : I → ℝ) (hArc : ∀ i ∈ nodes, z i ∈ J₀)
    (hinj : Set.InjOn z ↑nodes)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ d)
    (hsmall : 2 * ((Fintype.card Z - 1 : ℕ) : ℝ) * (192*δ) < 1)
    (A B : Fin 3 → Matrix Z Z ℝ) (hA : ∀ x j k, 0 ≤ A x j k)
    (hB : ∀ x j k, 0 ≤ B x j k) (hBA : ∀ x j k, B x j k ≤ A x j k)
    (hcol : ∀ x (k : Z), ∑ j, A x j k = 1)
    (g : I → ℝ)
    (hr : ∀ i ∈ nodes, ∃ r : Z → ℝ, (∀ j, 0 < r j) ∧
      inputAverage A (input δ (z i)) *ᵥ r = r ∧
      inputAverage B (input δ (z i)) *ᵥ r = g i • r)
    (hi : ∀ i ∈ nodes, ∀ j k, Relation.ReflTransGen
      (fun j k => 0 < inputAverage A (input δ (z i)) k j) j k) :
    nodes.card ≤ 8 * Fintype.card Z - 4 ∨
      ∃ a b c : ℝ, (∀ i ∈ nodes, g i = a+b*u (z i)+c*v (z i)) ∧
        ∀ w : ℝ, D w ≠ 0 → (∀ x, 0 < input δ w x) →
          a+b*u w+c*v w ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hU : nodes.Nonempty
  · let v := U A δ
    let M := V B δ
    let E := ∑ j, v j
    let N := ∑ j, (M *ᵥ v) j
    let defect (j : Z) := E * (M *ᵥ v) j - N * v j
    let n := Fintype.card Z - 1
    have hn : 0 < Fintype.card Z := Fintype.card_pos
    have hp (i) (hi : i ∈ nodes) (x : Fin 3) : 0 < input δ (z i) x :=
      input_pos hδ hδ' (hArc i hi) x
    have hD (i) (hi : i ∈ nodes) : D (z i) ≠ 0 := (D_pos (hArc i hi)).ne'
    have hcolumn (p : Fin 3 → ℝ) (hpsum : ∑ x, p x = 1) (k : Z) :
        ∑ j, inputAverage A p j k = 1 := by
      simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hcol, mul_one, hpsum]
    have hc (i) (_ : i ∈ nodes) (k : Z) : ∑ j, inputAverage A (input δ (z i)) j k = 1 :=
      hcolumn _ (input_sum δ (z i)) k
    have hP (i) (hi' : i ∈ nodes) :
        (∀ j, 0 < treeValue A (input δ (z i)) j) ∧
        inputAverage B (input δ (z i)) *ᵥ treeValue A (input δ (z i)) =
          g i • treeValue A (input δ (z i)) := by
      obtain ⟨r, hr₁, hr₂, hr₃⟩ := hr i hi'
      exact cofactor_product A B _ (hp i hi') hA (hc i hi') (hi i hi') r hr₁ hr₂ _ hr₃
    have hv (i) (hi : i ∈ nodes) (j : Z) : (v j).eval (z i) = D (z i) ^ n * treeValue A (input δ (z i)) j :=
      U_eval A δ _ (hD i hi) j
    have hvE (i) (hi : i ∈ nodes) : E.eval (z i) ≠ 0 := by
      simp only [E, eval_finset_sum, hv i hi, ← Finset.mul_sum]
      exact mul_ne_zero (pow_ne_zero _ (hD i hi))
        (Finset.sum_pos (fun j _ => (hP i hi).1 j) Finset.univ_nonempty).ne'
    have hMv (i) (hi : i ∈ nodes) (j : Z) :
        ((M *ᵥ v) j).eval (z i) = (D (z i) * g i) * (v j).eval (z i) := by
      have h := congrFun (hP i hi).2 j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      have hM (k : Z) : (M j k).eval (z i) = D (z i) * inputAverage B (input δ (z i)) j k :=
        V_eval B δ (z i) (hD i hi) j k
      simp only [Matrix.mulVec, dotProduct, eval_finset_sum, eval_mul, hM, hv i hi]
      simp_rw [show ∀ k : Z, D (z i) * inputAverage B (input δ (z i)) j k *
          (D (z i) ^ n * treeValue A (input δ (z i)) k) =
          (D (z i) ^ n * D (z i)) *
          (inputAverage B (input δ (z i)) j k * treeValue A (input δ (z i)) k) from fun _ => by ring,
        ← Finset.mul_sum, h]
      ring
    have hN (i) (hi : i ∈ nodes) : N.eval (z i) = (D (z i) * g i) * E.eval (z i) := by
      simp only [N, E, eval_finset_sum, hMv i hi, Finset.mul_sum]
    have hroot (i) (hi : i ∈ nodes) (j : Z) : (defect j).eval (z i) = 0 := by
      simp only [defect, eval_sub, eval_mul, hMv i hi, hN i hi]
      ring
    by_cases hdef : ∀ j, defect j = 0
    · right
      obtain ⟨i, hi'⟩ := hU
      have hE : E ≠ 0 := by intro hz; exact hvE i hi' (by simp [hz])
      have hv₀ : v ≠ 0 := by intro hz; exact hE (by simp [E, hz])
      have he : E • (M *ᵥ v) = N • v := by
        funext j
        exact sub_eq_zero.mp (hdef j)
      obtain ⟨P, hPdeg, hPE⟩ := eigen_quotient_polynomial M E N hE v hv₀ he 4
        (V_degree B δ)
      have hg (i) (hi : i ∈ nodes) : P.eval (z i) / D (z i) = g i := by
        apply (div_eq_iff (hD i hi)).mpr
        apply mul_right_cancel₀ (hvE i hi)
        rw [← eval_mul, hPE, hN i hi, mul_comm (g i)]
      let r := Real.sqrt 3
      have hr₃ : r^2 = 3 := Real.sq_sqrt (by norm_num)
      have hweight := treeCoefficient_sum_pos A hA _ (hp i hi') (hc i hi') (hi i hi')
      have hglue :
          P.eval₂ Complex.ofRealHom (cross r) / D (cross r) =
            P.eval₂ Complex.ofRealHom (cross (-r)) / D (cross (-r)) := by
        let value (p : Fin 3 → ℂ) :=
          (∑ j, ∑ k, averageComplex B p j k * treeValueComplex A p k) / ∑ j, treeValueComplex A p j
        have eval_at (s : ℝ) (hs : s^2 = 3) :
            P.eval₂ Complex.ofRealHom (cross s) / D (cross s) =
              value (input (δ : ℂ) (cross s)) := by
          let x := cross s
          let p := input (δ : ℂ) x
          let Dc := D x
          have hDc : Dc ≠ 0 := (cross_values s hs).1
          have hdenom := cross_tree_nonzero A hA hweight hδ hδ' hsmall s hs
          have hEv : E.eval₂ Complex.ofRealHom x = Dc ^ n * ∑ j, treeValueComplex A p j := by
            simp only [E, v, eval₂_finset_sum, U_eval₂ A δ x hDc, ← Finset.mul_sum, Dc, p, n]
          have hNv : N.eval₂ Complex.ofRealHom x =
              (Dc * Dc ^ n) * ∑ j, ∑ k, averageComplex B p j k * treeValueComplex A p k := by
            have hM (j k : Z) : (M j k).eval₂ Complex.ofRealHom x = Dc * averageComplex B p j k :=
              V_eval₂ B δ x hDc j k
            have hV (k : Z) : (v k).eval₂ Complex.ofRealHom x = Dc ^ n * treeValueComplex A p k :=
              U_eval₂ A δ x hDc k
            simp only [N, Matrix.mulVec, dotProduct, eval₂_finset_sum, eval₂_mul, hM, hV]
            simp_rw [mul_mul_mul_comm Dc, ← Finset.mul_sum]
          have heq := congrArg (Polynomial.eval₂ Complex.ofRealHom x) hPE
          rw [eval₂_mul, hEv, hNv] at heq
          change P.eval₂ Complex.ofRealHom x / Dc = value p
          apply (div_eq_div_iff hDc hdenom).mpr
          apply mul_right_cancel₀ (pow_ne_zero n hDc)
          simpa only [value, mul_assoc, mul_left_comm, mul_comm] using heq
        have hr' : (-r)^2 = 3 := by simpa using hr₃
        rw [eval_at r hr₃, eval_at (-r) hr', cross_input δ r hr₃, cross_input δ (-r) hr']
      obtain ⟨a,b,c,hform⟩ := affine_of_gluing P hPdeg hglue
      have hEval (w : ℝ) (hw : D w ≠ 0) :
          P.eval w / D w = a+b*u w+c*Sharp.v w := by
        rw [hform]
        simp [Dp, Up, Vp, u, Sharp.v]
        field_simp
        simp [D]
        ring
      refine ⟨a,b,c,fun i hi => (hg i hi).symm.trans (hEval _ (hD i hi)), ?_⟩
      intro w hw hpw
      let p := input δ w
      let T := ∑ j, treeValue A p j
      let R := ∑ j, ∑ k, inputAverage B p j k * treeValue A p k
      have hT : 0 < T := tree_sum_pos A hA hweight p hpw
      have hEv : E.eval w = D w ^ n * T := by
        simp only [E, v, eval_finset_sum, U_eval A δ w hw, ← Finset.mul_sum, T, p, n]
      have hNv : N.eval w = (D w * D w ^ n) * R := by
        have hM (j k : Z) : (M j k).eval w = D w * inputAverage B p j k := V_eval B δ w hw j k
        have hV (k : Z) : (v k).eval w = D w ^ n * treeValue A p k := U_eval A δ w hw k
        simp only [N, R, Matrix.mulVec, dotProduct, eval_finset_sum, eval_mul, hM, hV]
        simp_rw [mul_mul_mul_comm (D w), ← Finset.mul_sum]
      have heq := congrArg (Polynomial.eval w) hPE
      rw [eval_mul, hEv, hNv] at heq
      have hquot : P.eval w / D w = R / T := by
        apply (div_eq_div_iff hw hT.ne').mpr
        apply mul_right_cancel₀ (pow_ne_zero n hw)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using heq
      rw [← hEval w hw, hquot]
      have htree (k : Z) : 0 ≤ treeValue A p k :=
        Finset.sum_nonneg fun f _ => mul_nonneg (treeCoefficient_nonneg A hA k f)
          (Finset.prod_nonneg fun j _ => (hpw _).le)
      have havg (j k : Z) : 0 ≤ inputAverage B p j k := by
        simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hpw x).le (hB x j k)
      have hle (j k : Z) : inputAverage B p j k ≤ inputAverage A p j k := by
        simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hBA x j k) (hpw x).le
      refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (havg j k) (htree k)) hT.le, (div_le_one hT).mpr ?_⟩
      dsimp only [R]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_mul]
      calc
        _ ≤ (∑ j, inputAverage A p j k) * treeValue A p k :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => hle j k) (htree k)
        _ = _ := by rw [hcolumn _ (input_sum δ w), one_mul]
    · left
      obtain ⟨j, hj⟩ := not_forall.mp hdef
      have hdeg : (defect j).natDegree ≤ 8 * Fintype.card Z - 4 := by
        have hel := product_defect_degree 4 v M (U_degree A δ) (V_degree B δ) j
        change (defect j).natDegree ≤ _ at hel
        exact hel.trans (by omega)
      have hroots : (nodes.image z).val ⊆ (defect j).roots := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
        exact (mem_roots hj).mpr (hroot i hi j)
      rw [← Finset.card_image_of_injOn hinj]
      exact (card_le_degree_of_subset_roots hroots).trans hdeg
  · left
    simp [Finset.not_nonempty_iff_eq_empty.mp hU]


#print axioms product_defect_degree
#print axioms irreducible_class_response

end Release010.Sharp
