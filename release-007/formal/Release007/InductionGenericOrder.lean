import Release007.InductionAtoms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §6.2 generic binary moment order. Finite real exponential polynomials with
nonzero signed atomic coefficients do not vanish identically on any open interval.
The proof is elementary: d/dt − a annihilates a chosen exponential and preserves
the remaining exponents. This gives one common order strictly between 0 and 1
for every active signed atomic test in a finite family. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators Topology
open Set Filter

def expSum (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ S,w x*Real.exp (x*t)

private theorem deriv_expSum (S : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (expSum S w) (∑ x ∈ S,w x*(Real.exp (x*t)*x)) t := by
  apply HasDerivAt.fun_sum
  intro x _
  have hx : HasDerivAt (fun u : ℝ => x*u) x t := by simpa using (hasDerivAt_id t).const_mul x
  exact hx.exp.const_mul (w x)

theorem expSum_zero_on_interval (S : Finset ℝ) (w : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, expSum S w t=0) : ∀ x ∈ S, w x=0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simp
  | @insert k S hk ih =>
    have h' (t : ℝ) (ht : t ∈ Ioo a b) :
        (∑ x ∈ insert k S, w x*(Real.exp (x*t)*x)) = 0 := by
      have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] expSum (insert k S) w := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (h s hs).symm
      exact ((deriv_expSum _ _ t).congr_of_eventuallyEq he).unique (hasDerivAt_const t 0)
    have hkill (t : ℝ) (ht : t ∈ Ioo a b) : expSum S (fun x => (x-k)*w x) t=0 := by
      calc
        _ = ∑ x ∈ insert k S, (x-k)*w x*Real.exp (x*t) := by simp [expSum,hk]
        _ = (∑ x ∈ insert k S,w x*(Real.exp (x*t)*x)) - k*expSum (insert k S) w t := by
          simp only [expSum,Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = 0 := by rw [h' t ht,h t ht]; ring
    have hrem (x : ℝ) (hx : x∈S) : w x=0 :=
      (mul_eq_zero.mp (ih _ hkill x hx)).resolve_left (sub_ne_zero.mpr (fun he => hk (he ▸ hx)))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · let t := (a+b)/2
      have ht : t ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      have hh := h t ht
      rw [expSum,Finset.sum_insert hk,Finset.sum_eq_zero (fun y hy => by rw [hrem y hy,zero_mul]),add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right (Real.exp_ne_zero _)
    · exact hrem x hx

theorem expSum_nonzero_dense (S : Finset ℝ) (w : ℝ → ℝ) (h : ∃ x∈S,w x≠0) :
    Dense {t | expSum S w t≠0} := by
  rw [dense_iff_exists_between]
  intro a b hab
  by_contra! hh
  obtain ⟨x,hx,hv⟩ := h
  apply hv
  apply expSum_zero_on_interval S w hab _ x hx
  intro t ht
  by_contra hz
  exact (not_le_of_gt ht.2) (hh t hz ht.1)

/-- All signed supports are detected at one order. Includes zero polynomials
(and an empty family without introducing a spurious nonempty condition). -/
theorem generic_exp_order {J : Type*} [Fintype J] (S : J → Finset ℝ) (w : J → ℝ → ℝ)
    {a b : ℝ} (hab : a<b) :
    ∃ t ∈ Ioo a b, ∀ j, expSum (S j) (w j) t ≠ 0 ↔ ∃ x ∈ S j,w j x ≠ 0 := by
  classical
  let Active := {j // ∃ x ∈ S j, w j x ≠ 0}
  let O := fun j : Active => {t | expSum (S j) (w j) t ≠ 0}
  have hD (j : Active) : Dense (O j) := expSum_nonzero_dense (S j) (w j) j.property
  have hO (j : Active) : IsOpen (O j) := by
    apply isOpen_ne_fun _ continuous_const
    exact funext_to_continuous j
  have hd := dense_iInter_of_isOpen hO hD
  obtain ⟨t,ht,ha,hb⟩ := hd.exists_between hab
  refine ⟨t,⟨ha,hb⟩,fun j => ⟨fun hh => ?_,fun hj => Set.mem_iInter.mp ht ⟨j,hj⟩⟩⟩
  by_contra! hnone
  exact hh (Finset.sum_eq_zero (fun x hx => by rw [hnone x hx,zero_mul]))
where
  funext_to_continuous (j : {j // ∃ x∈S j,w j x≠0}) : Continuous (expSum (S j) (w j)) :=
    continuous_iff_continuousAt.mpr (fun t => (deriv_expSum (S j) (w j) t).continuousAt)

end Release007.Induction
#print axioms Release007.Induction.generic_exp_order