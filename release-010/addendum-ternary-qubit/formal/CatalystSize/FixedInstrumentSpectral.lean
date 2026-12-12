import CatalystSize.RawPhase
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed matrix obstruction for the fixed instrument -/

open scoped Matrix Topology
open Filter
open Function

noncomputable section
namespace Release010.FixedInstrument

/-- A real matrix with absolute row sums at most one cannot have the forbidden phase
as an eigenvalue. The maximum-modulus coordinates would contain a signed phase cycle. -/
theorem signed_phase_excluded {Z : Type*} [Fintype Z] (A : Matrix Z Z ℝ)
    (hA : ∀ i, ∑ j, |A i j| ≤ 1) {z : Z → ℂ} (hz : z ≠ 0)
    (he : A.map Complex.ofReal *ᵥ z = rawPhase • z) : False := by
  classical
  have hphase : ‖rawPhase‖ = 1 := by
    have h : ‖rawPhase‖ ^ 2 = 1 := by rw [Complex.sq_norm, rawPhase_normSq]
    nlinarith [norm_nonneg rawPhase]
  have hex : ∃ k, z k ≠ 0 := by
    simpa only [ne_eq, funext_iff, Pi.zero_apply, not_forall] using hz
  obtain ⟨k, hk⟩ := hex
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset Z)
    (fun i => ‖z i‖) ⟨k, Finset.mem_univ _⟩
  have hmax : ∀ i, ‖z i‖ ≤ ‖z r‖ := fun i => hr i (Finset.mem_univ _)
  have hrpos : 0 < ‖z r‖ := (norm_pos_iff.mpr hk).trans_le (hmax k)
  let S := {i : Z // ‖z i‖ = ‖z r‖}
  have step (i : S) : ∃ j : S, z j.val ^ 2 = rawPhase ^ 2 * z i.val ^ 2 := by
    have hzi : z i.val ≠ 0 := norm_pos_iff.mp (i.property.symm ▸ hrpos)
    let c := rawPhase * z i.val
    have hcn : ‖c‖ = ‖z i.val‖ := by rw [norm_mul, hphase, one_mul]
    have hc : c ≠ 0 := norm_pos_iff.mp (hcn.symm ▸ (i.property.symm ▸ hrpos))
    let b (j : Z) : ℂ := (A i.val j : ℂ) * z j / c
    have hsum : ∑ j, b j = 1 := by
      unfold b
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have h := congrFun he i.val
      change (∑ j, (A i.val j : ℂ) * z j) = c at h
      rw [h, mul_inv_cancel₀ hc]
    have hb (j : Z) : ‖b j‖ ≤ |A i.val j| := by
      dsimp only [b]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcn,
        div_le_iff₀ (norm_pos_iff.mpr hzi)]
      exact mul_le_mul_of_nonneg_left ((hmax j).trans_eq i.property.symm) (abs_nonneg _)
    have hre (j : Z) : (b j).re ≤ |A i.val j| :=
      (Complex.re_le_norm _).trans (hb j)
    have hgap : ∑ j, (|A i.val j| - (b j).re) = 0 := by
      rw [Finset.sum_sub_distrib, ← Complex.re_sum, hsum, Complex.one_re]
      exact le_antisymm (sub_nonpos.mpr (hA _)) (by
        rw [← Complex.one_re, ← hsum, Complex.re_sum]
        exact sub_nonneg.mpr (Finset.sum_le_sum fun j _ => hre j))
    have hreal (j : Z) : (b j).re = |A i.val j| :=
      (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sub_nonneg.mpr (hre j))).mp hgap j (Finset.mem_univ _))).symm
    obtain ⟨j, hj⟩ : ∃ j, A i.val j ≠ 0 := by
      by_contra! hn
      simp [b, hn] at hsum
    have hbEq : ‖b j‖ = |A i.val j| := le_antisymm (hb j)
      (hreal j ▸ Complex.re_le_norm (b j))
    have hjmax : ‖z j‖ = ‖z r‖ := by
      dsimp only [b] at hbEq
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcn] at hbEq
      have ht := (div_eq_iff (norm_pos_iff.mpr hzi).ne').mp hbEq
      exact ((mul_right_inj' (abs_pos.mpr hj).ne').mp ht).trans i.property
    have him : (b j).im = 0 := by
      have h := Complex.sq_norm_sub_sq_re (b j)
      rw [hbEq, hreal, sub_self] at h
      exact eq_zero_of_pow_eq_zero h.symm
    have hbj : b j = (|A i.val j| : ℝ) := Complex.ext (hreal j) him
    have hjprod : (A i.val j : ℂ) * z j = (|A i.val j| : ℝ) * c :=
      (div_eq_iff hc).mp hbj
    have hsq := congrArg (fun t : ℂ => t ^ 2) hjprod
    simp only [mul_pow, ← Complex.ofReal_pow, sq_abs, c] at hsq
    push_cast at hsq
    refine ⟨⟨j, hjmax⟩, ?_⟩
    exact (mul_right_inj' (pow_ne_zero 2 (by exact_mod_cast hj))).mp hsq
  choose f hf using step
  let i : S := ⟨r, rfl⟩
  have hil (l : ℕ) : z ((f^[l]) i).val ^ 2 = (rawPhase ^ 2) ^ l * z r ^ 2 := by
    induction l with
    | zero => simp [i]
    | succ l ih => rw [iterate_succ_apply', hf, ih, pow_succ]; ring
  obtain ⟨l, m, hlm, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun l => (f^[l]) i)
  wlog hlt : l < m generalizing l m
  · exact this m l hlm.symm heq.symm (by omega)
  have hp : (rawPhase ^ 2) ^ l = (rawPhase ^ 2) ^ m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_pos_iff.mp hrpos))
    rw [← hil, ← hil, heq]
  have hp' : (rawPhase ^ 2) ^ (m - l) = 1 := by
    have hn : rawPhase ≠ 0 := by intro h; simp [h] at hphase
    apply mul_left_cancel₀ (pow_ne_zero l (pow_ne_zero 2 hn))
    rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hp]
  apply rawPhase_pow_ne_one (n := 2 * (m - l)) (by omega)
  rw [pow_mul, hp']

#print axioms signed_phase_excluded

/-- An exact forbidden eigenvalue is incompatible with absolute row sums bounded by
a sequence converging to one. -/
theorem signed_phase_limit_excluded {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A : ℕ → Matrix Z Z ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1))
    (hrows : ∀ n i, ∑ j, |A n i j| ≤ s n)
    (hdet : ∀ n, ((rawPhase • (1 : Matrix Z Z ℂ)) - (A n).map Complex.ofReal).det = 0) :
    False := by
  let J : Set (Z → Z → ℝ) := Set.Icc (fun _ _ => -2) (fun _ _ => 2)
  have hbound : ∀ᶠ n in atTop, (A n : Z → Z → ℝ) ∈ J := by
    filter_upwards [hs.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n hn
    constructor
    all_goals
      intro i j
      have h := (Finset.single_le_sum (f := fun j => |A n i j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans ((hrows n i).trans hn.le)
      first | exact (abs_le.mp h).1 | exact (abs_le.mp h).2
  have hJ : IsCompact J := isCompact_Icc
  obtain ⟨B, _, φ, hφ, hAB⟩ := hJ.tendsto_subseq' hbound.frequently
  have hentry (i j : Z) :
      Tendsto (fun n => A (φ n) i j) atTop (𝓝 (B i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hAB i) j
  have hB (i : Z) : ∑ j, |B i j| ≤ 1 := by
    apply le_of_tendsto_of_tendsto ?_ (hs.comp hφ.tendsto_atTop) (Eventually.of_forall fun n =>
      hrows (φ n) i)
    exact tendsto_finset_sum _ fun j _ => (hentry i j).abs
  have hcont : Continuous (fun M : Matrix Z Z ℝ =>
      ((rawPhase • (1 : Matrix Z Z ℂ)) - M.map Complex.ofReal).det) := by
    fun_prop
  have hlim := hcont.continuousAt.tendsto.comp hAB
  have hzero : (fun n => ((rawPhase • (1 : Matrix Z Z ℂ)) -
      (A (φ n)).map Complex.ofReal).det) = fun _ => 0 := funext fun n => hdet (φ n)
  change Tendsto (fun n => ((rawPhase • (1 : Matrix Z Z ℂ)) -
      (A (φ n)).map Complex.ofReal).det) atTop _ at hlim
  rw [hzero] at hlim
  have hsing := tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨z, hz, hz'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz'
  exact signed_phase_excluded B hB hz hz'.symm

#print axioms signed_phase_limit_excluded

end Release010.FixedInstrument
