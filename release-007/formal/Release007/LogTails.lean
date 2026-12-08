import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # §5.1: absolute integrability on the full logarithmic orthant

With z=log r the paper's weight is exp(u⋅z) dz. A coordinatewise parallel-sum
upper bound suffices, without determinants, gamma functions, or asymptotic
Big-O constants. This proof works for arbitrary real positive weights of total
strictly less than one.
-/
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace Release007.Harmonic
variable {J : Type*} [Fintype J]

def logWeight (u z : J → ℝ) := Real.exp (∑ j, u j * z j)

def tailDensity (a p x : ℝ) := Real.exp (a*x-p*(max 0 x))

lemma one_tail_integrable {a p : ℝ} (ha : 0<a) (hp : a<p) : Integrable (tailDensity a p) := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a:=0),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [tailDensity,max_eq_left (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_mul_Ioi (a:=a-p) (by linarith) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [tailDensity,max_eq_right (show 0 < x from hx).le,sub_mul]

/-- Choose probability exponents p with each p_i STRICTLY greater than u_i. -/
lemma upper_weights [Nonempty J] (u : J → ℝ) (hu : ∀ j, 0 < u j) (hs : ∑ j,u j < 1) :
    ∃ p : J → ℝ, (∀ j, u j < p j) ∧ (∀ j, 0 ≤ p j) ∧ ∑ j,p j = 1 := by
  let δ := (1-∑ j,u j) / (Fintype.card J : ℝ)
  have hc : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hδ : 0 < δ := div_pos (by linarith) hc
  refine ⟨fun j => u j + δ,fun _ => lt_add_of_pos_right _ hδ,fun j => (add_pos (hu j) hδ).le,?_⟩
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp [δ]
  field_simp
  ring

/-- If a nonnegative function is at most C and at most C exp(-z_j) for
every coordinate, multiplying by the logarithmic Dirichlet density is L¹. -/
theorem log_envelope_integrable [Nonempty J] (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j < 1)
    (f : (J → ℝ) → ℝ) (hf : AEStronglyMeasurable f) (hn : ∀ z,0≤f z)
    (C : ℝ) (hC : 0 ≤ C) (h0 : ∀ z, f z ≤ C)
    (hcoord : ∀ z j, f z ≤ C * Real.exp (-(z j))) :
    Integrable (fun z => logWeight u z * f z) := by
  classical
  obtain ⟨p,hp,hp0,hp1⟩ := upper_weights u hu hs
  have hw : Continuous (logWeight u) :=
    Real.continuous_exp.comp (continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j)))
  have envI : Integrable (fun (z : J → ℝ) => ∏ j, tailDensity (u j) (p j) (z j)) :=
    Integrable.fintype_prod (μ:=fun _ : J => volume) (fun j => one_tail_integrable (hu j) (hp j))
  apply (envI.const_mul C).mono' (hw.aestronglyMeasurable.mul hf)
  filter_upwards with z
  obtain ⟨j0,_,hmax⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  let H := max 0 (z j0)
  have hbound : f z ≤ C * Real.exp (-H) := by
    by_cases h : 0 ≤ z j0
    · simpa [H,max_eq_right h] using hcoord z j0
    · simpa [H,max_eq_left (le_of_not_ge h)] using h0 z
  have hpbound : ∑ j, p j * max 0 (z j) ≤ H := by
    calc
      _ ≤ ∑ j,p j * H := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (max_le_max_left 0 (hmax j (Finset.mem_univ _))) (hp0 j))
      _ = H := by rw [← Finset.sum_mul,hp1,one_mul]
  change ‖logWeight u z * f z‖ ≤ C * ∏ j, tailDensity (u j) (p j) (z j)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0≤logWeight u z from Real.exp_nonneg _) (hn z))]
  calc
    logWeight u z * f z ≤ logWeight u z * (C * Real.exp (-H)) := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
    _ = C * Real.exp ((∑ j,u j*z j)-H) := by
      rw [logWeight,sub_eq_add_neg,Real.exp_add]; ring
    _ ≤ C * Real.exp (∑ j,(u j*z j-p j * max 0 (z j))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_sub_distrib]
      linarith
    _ = C * ∏ j, tailDensity (u j) (p j) (z j) := by rw [Real.exp_sum]; rfl

end Release007.Harmonic

