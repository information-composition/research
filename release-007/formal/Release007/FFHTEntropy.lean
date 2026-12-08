import Release007.FFHTSeparation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp

/-! Finite relative entropy and Gibbs identities, including distributions
with physical zero coordinates on the optimized simplex. The reference
laws used later remain strictly positive. -/
noncomputable section
open Set Finset
open scoped BigOperators

namespace Release007.StrictRaw.FFHT

variable {X I : Type*} [Fintype X] [Fintype I]

def expected (u f : X → ℝ) : ℝ := ∑ x, u x * f x

def relEntropy (u v : X → ℝ) : ℝ :=
  ∑ x, u x * (Real.log (u x) - Real.log (v x))

theorem relEntropy_self (u : X → ℝ) : relEntropy u u = 0 := by
  simp [relEntropy]

theorem relEntropy_term_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u-v ≤ u*(Real.log u-Real.log v) := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [←h]
    simp
    linarith
  · have hh := Real.log_le_sub_one_of_pos (div_pos hv h)
    rw [Real.log_div hv.ne' h.ne'] at hh
    have hm := mul_le_mul_of_nonneg_left hh hu
    have he : u * (v / u - 1) = v - u := by field_simp [h.ne']
    rw [he] at hm
    nlinarith

theorem relEntropy_term_gt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hne : u ≠ v) :
    u-v < u*(Real.log u-Real.log v) := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [←h]
    simp
    linarith
  · have hd : v/u ≠ 1 := by
      intro e
      apply hne
      exact ((div_eq_one_iff_eq h.ne').mp e).symm
    have hh := Real.log_lt_sub_one_of_pos (div_pos hv h) hd
    rw [Real.log_div hv.ne' h.ne'] at hh
    have hm := mul_lt_mul_of_pos_left hh h
    have he : u * (v / u - 1) = v - u := by field_simp [h.ne']
    rw [he] at hm
    nlinarith

theorem relEntropy_nonneg {u v : X → ℝ} (hu : u ∈ stdSimplex ℝ X)
    (hv : v ∈ stdSimplex ℝ X) (vp : ∀ x, 0 < v x) : 0 ≤ relEntropy u v := by
  have h := Finset.sum_le_sum (s := (univ : Finset X))
    (fun x _ => relEntropy_term_ge (hu.1 x) (vp x))
  rw [Finset.sum_sub_distrib,hu.2,hv.2,sub_self] at h
  exact h

theorem relEntropy_pos {u v : X → ℝ} (hu : u ∈ stdSimplex ℝ X)
    (hv : v ∈ stdSimplex ℝ X) (vp : ∀ x, 0 < v x) (hne : u ≠ v) :
    0 < relEntropy u v := by
  classical
  have hx : ∃ x, u x ≠ v x := by
    by_contra h
    apply hne
    funext x
    exact by simpa using not_exists.mp h x
  obtain ⟨x,hx⟩ := hx
  have h := Finset.sum_lt_sum (s := (univ : Finset X))
    (fun y _ => relEntropy_term_ge (hu.1 y) (vp y))
    ⟨x,Finset.mem_univ _,relEntropy_term_gt (hu.1 x) (vp x) hx⟩
  rw [Finset.sum_sub_distrib,hu.2,hv.2,sub_self] at h
  exact h

theorem relEntropy_convex (v : X → ℝ) :
    ConvexOn ℝ (stdSimplex ℝ X) (fun u => relEntropy u v) := by
  refine ⟨convex_stdSimplex ℝ X,?_⟩
  intro u hu w hw a b ha hb hab
  change relEntropy (a • u + b • w) v ≤
    a * relEntropy u v + b * relEntropy w v
  unfold relEntropy
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have H := Real.convexOn_mul_log.2
    (show u x ∈ Set.Ici (0:ℝ) from hu.1 x)
    (show w x ∈ Set.Ici (0:ℝ) from hw.1 x) ha hb hab
  change (a * u x + b * w x) * Real.log (a * u x + b * w x) ≤
    a * (u x * Real.log (u x)) + b * (w x * Real.log (w x)) at H
  change (a*u x+b*w x)*(Real.log (a*u x+b*w x)-Real.log (v x)) ≤
    a*(u x*(Real.log (u x)-Real.log (v x))) +
    b*(w x*(Real.log (w x)-Real.log (v x)))
  linarith [H]

theorem relEntropy_continuous (v : X → ℝ) :
    Continuous (fun u : X → ℝ => relEntropy u v) := by
  unfold relEntropy
  apply continuous_finset_sum
  intro x _
  have h1 : Continuous (fun u : X → ℝ => u x * Real.log (u x)) :=
    Real.continuous_mul_log.comp (continuous_apply x)
  have h2 : Continuous (fun u : X → ℝ => u x * Real.log (v x)) :=
    (continuous_apply x).mul continuous_const
  convert h1.sub h2 using 1
  funext u
  ring

theorem expected_continuous (f : X → ℝ) : Continuous (fun u : X → ℝ => expected u f) := by
  unfold expected
  exact continuous_finset_sum _ fun x _ => (continuous_apply x).mul continuous_const

theorem expected_combine (u v f : X → ℝ) (a b : ℝ) :
    expected (a • u+b • v) f = a*expected u f+b*expected v f := by
  simp only [expected,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change (a*u x+b*v x)*f x = _
  ring

theorem expected_sub (u f g : X → ℝ) :
    expected u (fun x => f x-g x)=expected u f-expected u g := by
  simp only [expected,mul_sub,Finset.sum_sub_distrib]

theorem expected_const {u : X → ℝ} (hu : u ∈ stdSimplex ℝ X) (c : ℝ) :
    expected u (fun _ => c) = c := by
  rw [expected,←Finset.sum_mul,hu.2,one_mul]

theorem relEntropy_diff (u p q : X → ℝ) :
    relEntropy u q-relEntropy u p =
      expected u (fun x => Real.log (p x)-Real.log (q x)) := by
  simp only [relEntropy,expected,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

def logScore (p : I → X → ℝ) (a : I → ℝ) (x : X) : ℝ :=
  ∑ i, a i * Real.log (p i x)

def partitionFunction (p : I → X → ℝ) (a : I → ℝ) : ℝ :=
  ∑ x, Real.exp (logScore p a x)

theorem partition_pos [Nonempty X] (p : I → X → ℝ) (a : I → ℝ) :
    0 < partitionFunction p a := by
  unfold partitionFunction
  exact Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty

def gibbs (p : I → X → ℝ) (a : I → ℝ) (x : X) : ℝ :=
  Real.exp (logScore p a x) / partitionFunction p a

theorem gibbs_pos [Nonempty X] (p : I → X → ℝ) (a : I → ℝ) (x : X) :
    0 < gibbs p a x := div_pos (Real.exp_pos _) (partition_pos p a)

theorem gibbs_simplex [Nonempty X] (p : I → X → ℝ) (a : I → ℝ) :
    gibbs p a ∈ stdSimplex ℝ X := by
  constructor
  · intro x
    exact (gibbs_pos p a x).le
  · change (∑ x, Real.exp (logScore p a x) / partitionFunction p a)=1
    have he : (∑ x, Real.exp (logScore p a x) / partitionFunction p a) =
        partitionFunction p a / partitionFunction p a := by
      simp only [div_eq_mul_inv,←Finset.sum_mul]; rfl
    rw [he]
    exact div_self (partition_pos p a).ne'

theorem log_gibbs [Nonempty X] (p : I → X → ℝ) (a : I → ℝ) (x : X) :
    Real.log (gibbs p a x)=logScore p a x - Real.log (partitionFunction p a) := by
  unfold gibbs
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos p a).ne',Real.log_exp]

/-- Gibbs identity valid for all real weights of sum one, not only
nonnegative weights. The candidate u can have zeros. -/
theorem weighted_relEntropy [Nonempty X] (p : I → X → ℝ) (a : I → ℝ)
    (ha : ∑ i,a i=1) (u : X → ℝ) (hu : u ∈ stdSimplex ℝ X) :
    (∑ i,a i*relEntropy u (p i)) =
      relEntropy u (gibbs p a)-Real.log (partitionFunction p a) := by
  have hx (x : X) :
      (∑ i,a i*(u x*(Real.log (u x)-Real.log (p i x)))) =
        u x*(Real.log (u x)-logScore p a x) := by
    unfold logScore
    have e (i : I) : a i*(u x*(Real.log (u x)-Real.log (p i x))) =
        u x * (a i*Real.log (u x) - a i*Real.log (p i x)) := by ring
    simp_rw [e,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_mul,ha,one_mul]
  calc
    (∑ i,a i*relEntropy u (p i)) =
      ∑ x,∑ i,a i*(u x*(Real.log (u x)-Real.log (p i x))) := by
        simp only [relEntropy,Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ x,u x*(Real.log (u x)-logScore p a x) :=
      Finset.sum_congr rfl fun x _ => hx x
    _ = relEntropy u (gibbs p a)-Real.log (partitionFunction p a) := by
      simp only [relEntropy,log_gibbs]
      have h (x : X) : u x*(Real.log (u x)-(logScore p a x-Real.log (partitionFunction p a))) =
          u x*(Real.log (u x)-logScore p a x)+u x*Real.log (partitionFunction p a) := by ring
      simp_rw [h,Finset.sum_add_distrib,←Finset.sum_mul,hu.2,one_mul]
      ring

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.relEntropy_pos
#print axioms Release007.StrictRaw.FFHT.relEntropy_convex
#print axioms Release007.StrictRaw.FFHT.weighted_relEntropy
