import AllCutsExact.RankOne
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-! Passage from a constructed one-parameter product dictionary to CP border and
ordinary ranks. The manuscript's construction of this curve from all cuts for
general r is separate; it is NOT an assumption hidden inside our headline definitions. -/
namespace ICLab.AllCuts
open scoped BigOperators Topology
noncomputable section

variable {N : ℕ} {d : Fin N → ℕ}
variable {K : Type} [Field K]

/-- Sum m CP decompositions of length b using an actual common physical index set. -/
theorem hasCP_weighted_sum {m b : ℕ} (T : Fin m → Tensor K d) (w : Fin m → K)
    (h : ∀ j, HasCP (T j) b) :
    HasCP (fun x => ∑ j, w j * T j x) (m*b) := by
  classical
  choose c f hc using h
  let e : Fin m × Fin b ≃ Fin (m*b) := finProdFinEquiv
  refine ⟨fun z => w (e.symm z).1 * c (e.symm z).1 (e.symm z).2,
          fun z => f (e.symm z).1 (e.symm z).2, ?_⟩
  intro x
  let v : Fin m × Fin b → K := fun j => (w j.1 * c j.1 j.2) * ∏ i, f j.1 j.2 i (x i)
  calc
    (∑ j, w j * T j x) = ∑ j, ∑ k, v (j,k) := by
      simp_rw [hc, Finset.mul_sum]
      simp [v, mul_assoc]
    _ = ∑ z, v z := (Fintype.sum_prod_type v).symm
    _ = ∑ z, v (e.symm z) := (e.symm.sum_comp v).symm

/-- Evaluate a coefficientwise polynomial family of genuine physical tensors. -/
def evalFamily (p : Index d → Polynomial K) (t : K) : Tensor K d :=
  fun x => (p x).eval t

/-- Any continuous punctured product family specializes to the Euclidean border locus. -/
theorem continuous_specialization {b : ℕ} (F : ℂ → Tensor ℂ d) (hc : Continuous F)
    (h : ∀ t : ℂ, t ≠ 0 → HasCP (F t) b) : HasBorderCP (F 0) b := by
  apply mem_closure_of_tendsto (b := nhdsWithin (0 : ℂ) {0}ᶜ)
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht

/-- Independent of the tensor's number of coordinates, the same interpolation
weights reconstruct all coefficients from the same nonzero nodes. -/
theorem polynomial_curve_cp {m b : ℕ} (p : Index d → Polynomial K)
    (v : Fin m → K) (hv : Function.Injective v)
    (deg : ∀ x, (p x).degree < (m : WithBot ℕ))
    (h : ∀ j, HasCP (evalFamily p (v j)) b) :
    HasCP (evalFamily p 0) (m*b) := by
  let w : Fin m → K := fun i => (Lagrange.basis Finset.univ v i).eval 0
  have eqn : evalFamily p 0 = (fun x => ∑ j, w j * evalFamily p (v j) x) := by
    funext x
    have hi := Lagrange.eq_interpolate (f := p x) (s := Finset.univ) hv.injOn
      (by simpa using deg x)
    have he := congrArg (Polynomial.eval 0) hi
    simpa [evalFamily, Lagrange.interpolate_apply, Polynomial.eval_finset_sum,
      Polynomial.eval_C_mul, w, mul_comm] using he
  rw [eqn]
  exact hasCP_weighted_sum (fun j => evalFamily p (v j)) w h

/-- The exact dictionary endpoint of manuscript §4: b generic-time product terms
and degree ≤q give border bound b and an exact ordinary (q+1)b-term decomposition. -/
theorem polynomial_dictionary_bounds {q b : ℕ} (p : Index d → Polynomial ℂ)
    (deg : ∀ x, (p x).degree < ((q+1 : ℕ) : WithBot ℕ))
    (h : ∀ t : ℂ, t ≠ 0 → HasCP (evalFamily p t) b) :
    HasBorderCP (evalFamily p 0) b ∧ HasCP (evalFamily p 0) ((q+1)*b) := by
  refine ⟨continuous_specialization (evalFamily p)
    (continuous_pi fun x => (p x).continuous) h, ?_⟩
  let v : Fin (q+1) → ℂ := fun j => (j.val : ℂ) + 1
  have hv : Function.Injective v := by
    intro i j eq
    apply Fin.ext
    have eq' : (i.val : ℂ) + 1 = (j.val : ℂ) + 1 := eq
    exact_mod_cast add_right_cancel eq'
  apply polynomial_curve_cp p v hv deg
  intro i
  apply h
  change (i.val : ℂ) + 1 ≠ 0
  exact_mod_cast (Nat.succ_ne_zero i.val)

/-- Definition of the manuscript's published numerical upper bound, not itself a proof. -/
def exactBudget (r : ℕ) := r^(3*(r-1)) * r * 4^(r-1)

/-- Exact machine-readable target. For r≥2 this proposition remains a formalization
goal: no theorem or axiom asserting it is declared in this project. -/
def ExactAllCutsTarget (r : ℕ) : Prop :=
  ∀ (N : ℕ) (d : Fin N → ℕ) (T : Tensor ℂ d), 2 ≤ N → T ≠ 0 → AllCutRankLE T r →
    HasBorderCP T (exactBudget r) ∧ HasCP T ((N*(r-1)+1)*exactBudget r)

/-- The declared full target, both ordinary and border bounds, is proved when r=1. -/
theorem exactAllCutsTarget_one : ExactAllCutsTarget 1 := by
  intro N d T _ _ h
  have hcp := rankOne_hasCP T (fun i => h {i})
  simpa [exactBudget] using And.intro hcp.toBorder hcp

end
end ICLab.AllCuts
