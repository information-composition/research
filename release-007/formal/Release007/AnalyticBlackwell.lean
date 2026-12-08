import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Release 007 §3: finite convex order gives an ACTUAL martingale/Blackwell kernel
This is the kernel-existence direction, not merely a test necessary for convertibility.
Compact convex separation is applied to the linear image of the product of row simplices.
-/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def spot (y : Y) (s : ℝ) : Y→Bool→ℝ :=
  fun j b => if j=y then (if b then s else 1) else 0

def trend (y : Y) : Y→Bool→ℝ :=
  fun j b => if j=y ∧ b=true then 1 else 0

omit [Fintype Y] in
theorem spot_affine (y : Y) (s : ℝ) : spot y s = spot y 0 + s • trend y := by
  funext j b
  by_cases h : j=y <;> cases b <;> simp [spot,trend,h]

/-- Linear image of a stochastic kernel records the target masses (false) and
unnormalized posterior first moments (true), separately at each target label. -/
def imageMap (μ z : X→ℝ) : (X→Y→ℝ) →ₗ[ℝ] (Y→Bool→ℝ) :=
  ∑ x, ∑ y : Y,
    ((LinearMap.proj y : (Y→ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.proj x : (X→Y→ℝ) →ₗ[ℝ] (Y→ℝ))).smulRight (μ x • spot y (z x))

theorem imageMap_apply (μ z : X→ℝ) (K : X→Y→ℝ) :
    imageMap μ z K = ∑ x, ∑ y : Y, K x y • (μ x • spot y (z x)) := by
  simp [imageMap, LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smulRight_apply]

theorem imageMap_mass (μ z : X→ℝ) (K : X→Y→ℝ) (j : Y) :
    imageMap μ z K j false = ∑ x, μ x * K x j := by
  rw [imageMap_apply]
  simp [Finset.sum_apply, spot, mul_comm, mul_ite]

theorem imageMap_mean (μ z : X→ℝ) (K : X→Y→ℝ) (j : Y) :
    imageMap μ z K j true = ∑ x, μ x * K x j * z x := by
  rw [imageMap_apply]
  simp [Finset.sum_apply, spot, mul_comm, mul_left_comm, mul_ite]

def payoff [Nonempty Y] (r s : Y→ℝ) (u : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => r j + s j*u

omit [DecidableEq Y] in
theorem payoff_le [Nonempty Y] (r s : Y→ℝ) (u : ℝ) (j : Y) :
    r j + s j*u ≤ payoff r s u := Finset.le_sup' (fun l => r l + s l*u) (Finset.mem_univ j)

omit [DecidableEq Y] in
theorem payoff_attains [Nonempty Y] (r s : Y→ℝ) (u : ℝ) :
    ∃ j, payoff r s u = r j + s j*u := by
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => r j + s j*u)
  exact ⟨j,h⟩

omit [DecidableEq Y] in
theorem payoff_convex [Nonempty Y] (r s : Y→ℝ) : ConvexOn ℝ univ (payoff r s) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  apply Finset.sup'_le
  intro j _
  simp only [smul_eq_mul]
  calc
    _ = a*(r j+s j*x)+b*(r j+s j*y) := by nlinarith [congrArg (fun w : ℝ => w*r j) hab]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (payoff_le r s x j) ha)
      (mul_le_mul_of_nonneg_left (payoff_le r s y j) hb)

/-- Finite convex order implies a row-stochastic posterior martingale kernel, without
assuming the existence of a converter or invoking an unformalized coupling theorem. -/
theorem kernel_of_convex_order [Nonempty Y] (μ z : X→ℝ) (ν w : Y→ℝ)
    (hν : ∀j, 0 ≤ ν j)
    (hc : ∀ f : ℝ→ℝ, ConvexOn ℝ univ f → ∑ j, ν j*f (w j) ≤ ∑ x, μ x*f (z x)) :
    ∃ K : X→Y→ℝ, (∀x y, 0 ≤ K x y) ∧ (∀x, ∑y, K x y = 1) ∧
      (∀y, ∑x, μ x*K x y = ν y) ∧ (∀y, ∑x, μ x*K x y*z x = ν y*w y) := by
  classical
  let S : Set (X→Y→ℝ) := univ.pi (fun _ => stdSimplex ℝ Y)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_stdSimplex Y)
  have hC : Convex ℝ S := convex_pi (fun _ _ => convex_stdSimplex ℝ Y)
  let goal : Y→Bool→ℝ := ∑ j, ν j • spot j (w j)
  have goalM : goal ∈ (imageMap μ z) '' S := by
    by_contra hno
    have hclos := (hS.image (imageMap μ z).continuous_of_finiteDimensional).isClosed
    obtain ⟨L,a,ha,ha'⟩ := geometric_hahn_banach_closed_point (hC.linear_image (imageMap μ z)) hclos hno
    let r (j : Y) := L (spot j 0)
    let s (j : Y) := L (trend j)
    have hlin (j : Y) (v : ℝ) : L (spot j v) = r j+s j*v := by
      rw [spot_affine,map_add,map_smul]
      simp [r,s,mul_comm]
    choose best hbest using fun x : X => payoff_attains r s (z x)
    let K (x : X) (y : Y) : ℝ := if best x = y then 1 else 0
    have hK : K ∈ S := fun x _ => ite_eq_mem_stdSimplex ℝ (best x)
    have hdet : imageMap μ z K = ∑ x, μ x • spot (best x) (z x) := by
      rw [imageMap_apply]
      simp [K,ite_smul]
    have upper := ha _ ⟨K,hK,rfl⟩
    have contra : L goal ≤ L (imageMap μ z K) := by
      dsimp only [goal]
      rw [hdet,map_sum,map_sum]
      simp_rw [map_smul, smul_eq_mul,hlin]
      calc
        _ ≤ ∑ j, ν j*payoff r s (w j) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (payoff_le r s _ j) (hν j))
        _ ≤ ∑ x, μ x*payoff r s (z x) := hc _ (payoff_convex r s)
        _ = _ := by simp_rw [hbest]
    linarith
  obtain ⟨K,hK,heK⟩ := goalM
  refine ⟨K,fun x y => (hK x (mem_univ _)).1 y,fun x => (hK x (mem_univ _)).2,?_,?_⟩
  · intro y
    rw [← imageMap_mass μ z K y,heK]
    simp [goal, Finset.sum_apply,spot,mul_ite]
  · intro y
    rw [← imageMap_mean μ z K y,heK]
    simp [goal, Finset.sum_apply,spot,mul_ite]

#print axioms kernel_of_convex_order
end Release007.Analytic.Binary
