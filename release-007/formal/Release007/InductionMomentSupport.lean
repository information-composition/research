import Release007.InductionGenericOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §6.2: actual binary physical moment coefficients have *exactly* the defect
support at one shared order 0<θ<1 across finitely many grade restrictions.
This connects the generic exponential result to the paper's precise signed
log-likelihood atoms and Rényi/Petz classical power products. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators
open Set

def logRatio {X : Type*} (A B : X → ℝ) (x : X) : ℝ := Real.log (A x / B x)

def powerMoment {X : Type*} [Fintype X] (A B : X → ℝ) (t : ℝ) : ℝ :=
  ∑ x,(A x)^t*(B x)^(1-t)

def signedBinaryAtom {X Y : Type*} [Fintype X] [Fintype Y] (A B : X → ℝ) (C D : Y → ℝ)
    (v : ℝ) : ℝ := fiberMass B (logRatio A B) v - fiberMass D (logRatio C D) v

def binaryLevels {X Y : Type*} [Fintype X] [Fintype Y] (A B : X → ℝ) (C D : Y → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.image (logRatio A B)) ∪ (Finset.univ.image (logRatio C D))

theorem power_pair_as_exp (a b t : ℝ) (ha : 0<a) (hb : 0<b) :
    a^t*b^(1-t) = Real.exp (Real.log (a/b)*t) * b := by
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb,←Real.exp_add,Real.log_div ha.ne' hb.ne']
  calc
    _=Real.exp ((Real.log a - Real.log b)*t + Real.log b) := by congr 1; ring
    _=_ := by rw [Real.exp_add,Real.exp_log hb]

private theorem moment_fibers {V : Type*} [Fintype V] (A B : V → ℝ) (hA : ∀z,0<A z)
    (hB : ∀z,0<B z) (S : Finset ℝ) (hS : ∀z,logRatio A B z∈S) (t : ℝ) :
    powerMoment A B t = ∑ v ∈ S,Real.exp (v*t)*fiberMass B (logRatio A B) v := by
  calc
    _ = ∑ z,Real.exp (logRatio A B z*t)*B z := Finset.sum_congr rfl fun z _ => power_pair_as_exp _ _ t (hA z) (hB z)
    _ = _ := sum_test_on_fibers B (logRatio A B) S hS (fun v => Real.exp (v*t))

theorem signed_power_expansion {X Y : Type*} [Fintype X] [Fintype Y]
    (A B : X → ℝ) (C D : Y → ℝ) (ha : ∀x,0<A x) (hb : ∀x,0<B x)
    (hc : ∀y,0<C y) (hd : ∀y,0<D y) (t : ℝ) :
    powerMoment A B t-powerMoment C D t = expSum (binaryLevels A B C D) (signedBinaryAtom A B C D) t := by
  classical
  let S := binaryLevels A B C D
  have h1 (x : X) : logRatio A B x ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have h2 (y : Y) : logRatio C D y ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
  rw [moment_fibers A B ha hb S h1 t,moment_fibers C D hc hd S h2 t,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [signedBinaryAtom]
  ring

theorem level_of_signedAtom_ne {X Y : Type*} [Fintype X] [Fintype Y] (A B : X → ℝ) (C D : Y → ℝ)
    {v : ℝ} (h : signedBinaryAtom A B C D v≠0) : v∈binaryLevels A B C D := by
  classical
  by_contra hn
  have h1 (x : X) : logRatio A B x≠v := fun he => hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he⟩))
  have h2 (y : Y) : logRatio C D y≠v := fun he => hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,he⟩))
  exact h (by simp [signedBinaryAtom,fiberMass,h1,h2])

/-- Each j can be an arbitrary grade restriction with different input/output
labels, either side possibly empty. Zero and nonzero coefficients are both exact. -/
theorem exists_common_binary_moment_order {J : Type*} [Fintype J] {X Y : J → Type*}
    [∀ j,Fintype (X j)] [∀ j,Fintype (Y j)]
    (A B : (j:J)→X j→ℝ) (C D : (j:J)→Y j→ℝ) (ha : ∀j z,0<A j z) (hb : ∀j z,0<B j z)
    (hc : ∀j z,0<C j z) (hd : ∀j z,0<D j z) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ j, powerMoment (A j) (B j) t ≠ powerMoment (C j) (D j) t ↔
      ∃ v, signedBinaryAtom (A j) (B j) (C j) (D j) v ≠ 0 := by
  obtain ⟨t,ht,hh⟩ := generic_exp_order (fun j=>binaryLevels (A j) (B j) (C j) (D j))
    (fun j=>signedBinaryAtom (A j) (B j) (C j) (D j)) (show (0:ℝ)<1 by norm_num)
  refine ⟨t,ht,fun j => ?_⟩
  rw [← sub_ne_zero,signed_power_expansion _ _ _ _ (ha j) (hb j) (hc j) (hd j),hh]
  exact ⟨fun ⟨v,_,h⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨v,level_of_signedAtom_ne _ _ _ _ h,h⟩⟩

end Release007.Induction
#print axioms Release007.Induction.exists_common_binary_moment_order