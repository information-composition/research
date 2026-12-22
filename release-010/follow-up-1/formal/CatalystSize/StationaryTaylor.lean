import CatalystSize.TernarySignal
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Data.Nat.Choose.Sum

/-! # Taylor estimates for the ternary construction

The estimates are conditional on derivative control of the positive numerator and
denominator. The representation of classical stationary laws by these functions is a
separate step.
-/

noncomputable section
open scoped Topology
namespace Release010.Ternary

private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem abs_sub_three_le (a b c d : ℝ) :
    |a - b - c - d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_sub_le_add (a - b - c) d, abs_sub_le_add (a - b) c, abs_sub_le_add a b]

/-- The quotient part of the derivative estimate in Release 010, Lemma 4.2.
The assumed numerator and denominator bounds use the same positive denominator value. -/
theorem quotient_derivative_bounds {g N D : ℝ → ℝ} {x B : ℝ}
    (hD : 0 < D x) (hg₀ : |g x| ≤ 1) (hg : ContDiffAt ℝ 3 g x) (hDc : ContDiffAt ℝ 3 D x)
    (hprod : N =ᶠ[𝓝 x] fun x => g x * D x)
    (hN : ∀ j : ℕ, j ≤ 3 → |iteratedDeriv j N x| ≤ B ^ j * D x)
    (hDb : ∀ j : ℕ, j ≤ 3 → |iteratedDeriv j D x| ≤ B ^ j * D x) :
    |iteratedDeriv 1 g x| ≤ 2 * B ∧ |iteratedDeriv 2 g x| ≤ 6 * B ^ 2 ∧
      |iteratedDeriv 3 g x| ≤ 26 * B ^ 3 := by
  let G (j : ℕ) := iteratedDeriv j g x
  let E (j : ℕ) := iteratedDeriv j D x
  let F (j : ℕ) := iteratedDeriv j N x
  have e₀ : E 0 = D x := by simp [E]
  have h₀ : |G 0| ≤ 1 := by simpa [G] using hg₀
  have hjet (j : ℕ) (hj : j ≤ 3) :
      F j = ∑ i ∈ Finset.range (j + 1), j.choose i * G i * E (j - i) := by
    dsimp [F, G, E]
    rw [hprod.iteratedDeriv_eq j]
    exact iteratedDeriv_fun_mul (hg.of_le (by exact_mod_cast hj)) (hDc.of_le (by exact_mod_cast hj))
  have e₁ : G 1 * D x = F 1 - G 0 * E 1 := by
    have h := hjet 1 (by decide)
    norm_num [Finset.sum_range_succ, e₀] at h
    linarith
  have e₂ : G 2 * D x = F 2 - 2 * G 1 * E 1 - G 0 * E 2 := by
    have h := hjet 2 (by decide)
    norm_num [Finset.sum_range_succ, e₀, Nat.choose] at h
    linarith
  have e₃ : G 3 * D x = F 3 - 3 * G 2 * E 1 - 3 * G 1 * E 2 - G 0 * E 3 := by
    have h := hjet 3 (by decide)
    norm_num [Finset.sum_range_succ, e₀, Nat.choose] at h
    linarith
  have cancel {j : ℕ} {M : ℝ} (hle : |G j * D x| ≤ M * D x) : |G j| ≤ M := by
    rwa [abs_mul, abs_of_pos hD, mul_le_mul_iff_left₀ hD] at hle
  have h₁ : |G 1| ≤ 2 * B := by
    apply cancel
    rw [e₁]
    refine (abs_sub_le_add _ _).trans ?_
    linarith [hN 1 (by decide), abs_mul_le h₀ (hDb 1 (by decide))]
  have h₂ : |G 2| ≤ 6 * B ^ 2 := by
    apply cancel
    rw [e₂]
    have hA := abs_mul_le h₁ (hDb 1 (by decide))
    have hB' := abs_mul_le h₀ (hDb 2 (by decide))
    have ha : |2 * G 1 * E 1| ≤ 2 * ((2 * B) * (B ^ 1 * D x)) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hA (by norm_num)
    have hb := abs_sub_three_le (F 2) (2 * G 1 * E 1) (G 0 * E 2) 0
    simp only [sub_zero, abs_zero, add_zero] at hb
    exact hb.trans (by linarith [hN 2 (by decide)])
  have h₃ : |G 3| ≤ 26 * B ^ 3 := by
    apply cancel
    rw [e₃]
    have hA := abs_mul_le h₂ (hDb 1 (by decide))
    have hB' := abs_mul_le h₁ (hDb 2 (by decide))
    have hC := abs_mul_le h₀ (hDb 3 (by decide))
    have ha : |3 * G 2 * E 1| ≤ 3 * ((6 * B ^ 2) * (B ^ 1 * D x)) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left hA (by norm_num)
    have hb : |3 * G 1 * E 2| ≤ 3 * ((2 * B) * (B ^ 2 * D x)) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left hB' (by norm_num)
    exact (abs_sub_three_le _ _ _ _).trans (by linarith [hN 3 (by decide)])
  exact ⟨h₁, h₂, h₃⟩

private theorem affine_derivative (a b x : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => a + b * t) x =
      if j = 0 then a + b * x else if j = 1 then b else 0 := by
  have h : deriv (fun t : ℝ => a + b * t) = fun _ => b := by
    funext t
    exact (((hasDerivAt_id t).const_mul b).const_add a).deriv.trans (by simp)
  cases j with
  | zero => simp
  | succ j =>
    rw [iteratedDeriv_succ', h]
    cases j <;> simp [iteratedDeriv_const]

/-- Derivatives of a product of positive affine factors. The hypothesis bounds each
slope relative to its corresponding factor at the evaluation point. -/
theorem affine_product_derivative_bound {ι : Type*} (u : Finset ι) (a b : ι → ℝ)
    (x B : ℝ) (hB : 0 ≤ B) (hval : ∀ i ∈ u, 0 ≤ a i + b i * x)
    (hrel : ∀ i ∈ u, |b i| ≤ B * (a i + b i * x)) (j : ℕ) :
    |iteratedDeriv j (fun t : ℝ => ∏ i ∈ u, (a i + b i * t)) x| ≤
      ((u.card : ℝ) * B) ^ j * ∏ i ∈ u, (a i + b i * x) := by
  classical
  induction u using Finset.induction generalizing j with
  | empty => cases j <;> simp [iteratedDeriv_const]
  | insert i u hi ih =>
    have ha : ContDiffAt ℝ j (fun t : ℝ => a i + b i * t) x := by fun_prop
    have hb : ContDiffAt ℝ j (fun t : ℝ => ∏ k ∈ u, (a k + b k * t)) x :=
      contDiffAt_prod (fun k _ => by fun_prop)
    simp_rw [Finset.prod_insert hi]
    rw [iteratedDeriv_fun_mul ha hb]
    let P := ∏ k ∈ u, (a k + b k * x)
    let v := a i + b i * x
    have hv : 0 ≤ v := hval i (Finset.mem_insert_self ..)
    have hza (k : ℕ) : |iteratedDeriv k (fun t : ℝ => a i + b i * t) x| ≤ B ^ k * v := by
      rw [affine_derivative]
      rcases k with _ | k
      · simpa [v, abs_of_nonneg hv]
      rcases k with _ | k
      · simpa [v] using hrel i (Finset.mem_insert_self ..)
      · simp only [Nat.succ_ne_zero, if_false, Nat.reduceEqDiff, abs_zero]
        exact mul_nonneg (pow_nonneg hB _) hv
    have hzb (k : ℕ) : |iteratedDeriv k (fun t : ℝ => ∏ j ∈ u, (a j + b j * t)) x| ≤
        ((u.card : ℝ) * B) ^ k * P :=
      ih (fun k hk => hval k (Finset.mem_insert_of_mem hk))
        (fun k hk => hrel k (Finset.mem_insert_of_mem hk)) k
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (j + 1),
        (B ^ k * ((u.card : ℝ) * B) ^ (j - k) * j.choose k) * (v * P) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [mul_assoc]
        refine (abs_mul_le (A := (j.choose k : ℝ)) (by simp) (abs_mul_le (hza k) (hzb _))).trans ?_
        ring_nf
        rfl
      _ = (B + (u.card : ℝ) * B) ^ j * (v * P) := by rw [← Finset.sum_mul, add_pow]
      _ = _ := by simp [Finset.card_insert_of_notMem hi, v, P]; ring_nf; simp

/-- Nonnegative linear combinations preserve a pointwise derivative bound relative to
the total value. This combines the affine-product bound over the tree terms. -/
theorem derivative_bound_of_positive_sum {ι : Type*} (u : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (x B : ℝ) (j : ℕ) (hw : ∀ i ∈ u, 0 ≤ w i)
    (hf : ∀ i ∈ u, ContDiffAt ℝ j (f i) x)
    (hb : ∀ i ∈ u, |iteratedDeriv j (f i) x| ≤ B ^ j * f i x) :
    |iteratedDeriv j (fun t => ∑ i ∈ u, w i * f i t) x| ≤ B ^ j * (∑ i ∈ u, w i * f i x) := by
  rw [iteratedDeriv_fun_sum (fun i hi => contDiffAt_const.mul (hf i hi))]
  simp only [iteratedDeriv_const_mul_field]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_of_nonneg (hw i hi), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)

/-- Scalar Taylor remainder for the line from the uniform row to a physical input row. -/
theorem scalar_taylor_remainder {f : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc 0 δ, ContDiffAt ℝ 3 f x)
    (hbound : ∀ x ∈ Set.Ioo 0 δ, |iteratedDeriv 3 f x| ≤ C) :
    |f δ - (f 0 + δ * iteratedDeriv 1 f 0 + δ ^ 2 / 2 * iteratedDeriv 2 f 0)| ≤
      C * δ ^ 3 / 6 := by
  have hf' : ContDiffOn ℝ (2 + 1) f (Set.Icc 0 δ) :=
    fun x hx => (hf x hx).contDiffWithinAt
  obtain ⟨x, hx, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hδ hf'
  have hf₀ := hf 0 ⟨le_rfl, hδ.le⟩
  have hwithin (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j f (Set.Icc 0 δ) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
      (hf₀.of_le (by exact_mod_cast hj)) ⟨le_rfl, hδ.le⟩
  norm_num [taylorWithinEval_succ, hwithin 1 (by decide), hwithin 2 (by decide), smul_eq_mul,
    Nat.factorial] at h
  have he : f δ - (f 0 + δ * iteratedDeriv 1 f 0 + δ ^ 2 / 2 * iteratedDeriv 2 f 0) =
      iteratedDeriv 3 f x * δ ^ 3 / 6 := by
    rw [iteratedDeriv_one]
    linarith
  rw [he, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hδ.le _)]
  norm_num
  gcongr
  exact hbound x hx

abbrev Row := Fin 3 → ℝ

def uniformRow : Row := fun _ => 1 / 3

private def bilinearValue (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Row) ℝ)
    (u v : Row) : ℝ := continuousMultilinearCurryFin1 ℝ Row ℝ (M.curryLeft u) v

private theorem bilinear_diag (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Row) ℝ)
    (u : Row) : bilinearValue M u u = M (fun _ => u) := by
  rw [bilinearValue, continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem bilinear_expand (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Row) ℝ)
    (u v : Row) (t c : ℝ) :
    bilinearValue M (t • u + c • v) (t • u + c • v) =
      t ^ 2 * bilinearValue M u u + (t * c) * (bilinearValue M u v + bilinearValue M v u) +
      c ^ 2 * bilinearValue M v v := by
  simp only [bilinearValue, ← ContinuousMultilinearMap.curryLeft_apply, map_add, map_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A bound on the third line derivatives yields one quadratic in the two physical
features for every node, even when the response itself depends on the instrument. -/
theorem common_quadratic_of_third_bound {S : Set ℝ} {g : Row → ℝ} {δ K : ℝ}
    (hδ : 0 < δ) (hg : ContDiffAt ℝ 3 g uniformRow)
    (hsmooth : ∀ t ∈ S, ∀ z ∈ Set.Icc 0 δ, ContDiffAt ℝ 3 g (input z t))
    (hbound : ∀ t ∈ S, ∀ z ∈ Set.Ioo 0 δ,
      |iteratedDeriv 3 (fun s : ℝ => g (input s t)) z| ≤ K) :
    ∃ a b c d e f : ℝ, ∀ t ∈ S,
      |g (input δ t) - quadratic a b c d e f t| ≤ K * δ ^ 3 / 6 := by
  let u : Row := ![32, -32, 0]
  let v : Row := ![1, 1, -2]
  let L := fderiv ℝ g uniformRow
  let M := iteratedFDeriv ℝ 2 g uniformRow
  have hv (t : ℝ) : direction t = t • u + control t • v := by
    funext i
    fin_cases i <;> simp [u, v, direction] <;> ring
  have hz (t : ℝ) : input 0 t = uniformRow := by funext i; simp [input, uniformRow]
  have hline (t : ℝ) : (fun z : ℝ => input z t) =
      fun z => uniformRow + z • direction t := rfl
  have hder (t z : ℝ) : HasDerivAt (fun s : ℝ => input s t) (direction t) z := by
    rw [hline]
    convert (hasDerivAt_const z uniformRow).add ((hasDerivAt_id z).smul_const (direction t)) using 1
    simp
  have hc (t z : ℝ) (j : ℕ) : ContDiffAt ℝ j (fun s : ℝ => input s t) z := by
    rw [hline]
    fun_prop
  have h₁ (t : ℝ) : iteratedDeriv 1 (fun s : ℝ => g (input s t)) 0 = L (direction t) := by
    have hp : DifferentiableAt ℝ g (input 0 t) := by
      rw [hz]
      exact hg.differentiableAt (by norm_num)
    simpa only [iteratedDeriv_one, hz, L] using
      (hp.hasFDerivAt.comp_hasDerivAt 0 (hder t 0)).deriv
  have h₂ (t : ℝ) : iteratedDeriv 2 (fun s : ℝ => g (input s t)) 0 =
      bilinearValue M (direction t) (direction t) := by
    have hd (z : ℝ) : deriv (fun s : ℝ => input s t) z = direction t := (hder t z).deriv
    have hdd : iteratedDeriv 2 (fun s : ℝ => input s t) 0 = 0 := by
      rw [iteratedDeriv_succ', show deriv (fun s : ℝ => input s t) = fun _ => direction t from funext hd]
      simp
    have hgg : ContDiffAt ℝ 2 g (input 0 t) := by rw [hz]; exact hg.of_le (by norm_num)
    have he := iteratedDeriv_vcomp_two (f := fun s : ℝ => input s t) (x := 0) hgg (hc t 0 2)
    simpa [Function.comp_def, hz, hd, hdd, M, bilinear_diag] using he
  refine ⟨g uniformRow, δ * L u, δ * L v, δ ^ 2 / 2 * bilinearValue M u u,
    δ ^ 2 / 2 * (bilinearValue M u v + bilinearValue M v u), δ ^ 2 / 2 * bilinearValue M v v, ?_⟩
  intro t ht
  have hreg (z : ℝ) (hz : z ∈ Set.Icc 0 δ) : ContDiffAt ℝ 3 (fun s : ℝ => g (input s t)) z :=
    (hsmooth t ht z hz).comp z (hc t z 3)
  have hrem := scalar_taylor_remainder hδ hreg (hbound t ht)
  rw [h₁, h₂, hv, hz, map_add, map_smul, map_smul, bilinear_expand] at hrem
  convert hrem using 3 <;> unfold quadratic <;> simp only [smul_eq_mul] <;> ring

#print axioms quotient_derivative_bounds
#print axioms affine_product_derivative_bound
#print axioms derivative_bound_of_positive_sum
#print axioms scalar_taylor_remainder
#print axioms common_quadratic_of_third_bound

end Release010.Ternary
