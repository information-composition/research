import Release007.AnalyticHinge
import Mathlib.Topology.UniformSpace.HeineCantor
/-! # Release 007 §§3.2–3.3: scale-synchronized secants and finite proportional guards
Common grids act linearly on the full signed test (not merely on each positive source term).
The widths can be chosen simultaneously without a discrete subgroup of shifts.
-/
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace Release007.Analytic.Binary

def theta (a b t : ℝ) : ℝ := (t-a)/(b-a)
def secant (f : ℝ→ℝ) (a b t : ℝ) : ℝ := (1-theta a b t)*f a+theta a b t*f b

theorem theta_scale {a b t s : ℝ} (hs : s≠0) :
    theta (a/s) (b/s) (t/s) = theta a b t := by
  unfold theta
  rw [←sub_div,←sub_div,div_div_div_cancel_right₀ hs]

theorem theta_in_interval {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b) :
    0≤theta a b t ∧ theta a b t≤1 := by
  exact ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hab).le,
   (div_le_one (sub_pos.2 hab)).2 (by linarith [ht.2])⟩

theorem weighted_time {a b : ℝ} (hab : a<b) (t : ℝ) :
    (1-theta a b t)*a+theta a b t*b=t := by
  unfold theta; field_simp [(sub_pos.2 hab).ne'];ring

theorem secant_nonnegative {f : ℝ→ℝ} {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b)
    (ha : 0≤f a) (hb : 0≤f b) : 0≤secant f a b t := by
  obtain ⟨hp,hq⟩ := theta_in_interval hab ht
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hq) ha) (mul_nonneg hp hb)

def signedTest {M : Type*} [Fintype M] (c r : M→ℝ) (G : M→ℝ→ℝ) (u v t : ℝ) :=
  (u+v*t)+∑m,c m*G m (t/r m)

/-- All differently scaled occurrences share the same barycentric coordinate.
A true signed identity for a class/scale pair thus survives on *every* grid cell,
including tests that subtract an arbitrary affine correction. -/
theorem signed_secant {M : Type*} [Fintype M] (c r : M→ℝ) (G : M→ℝ→ℝ)
    (hr : ∀m,r m≠0) {a b : ℝ} (hab : a<b) (u v t : ℝ) :
    signedTest c r (fun m z => secant (G m) (a/r m) (b/r m) z) u v t =
      secant (signedTest c r G u v) a b t := by
  unfold signedTest secant
  simp_rw [fun i => theta_scale (a:=a) (b:=b) (t:=t) (hr i)]
  let q := theta a b t
  have ht : (1-q)*a+q*b=t := weighted_time hab t
  change u+v*t+(∑m,c m*((1-q)*G m (a/r m)+q*G m (b/r m))) =
     (1-q)*(u+v*a+∑m,c m*G m (a/r m))+q*(u+v*b+∑m,c m*G m (b/r m))
  have hsum : (∑m,c m*((1-q)*G m (a/r m)+q*G m (b/r m))) =
        (1-q)*(∑m,c m*G m (a/r m))+q*(∑m,c m*G m (b/r m)) := by
    simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hsum]
  linear_combination v*ht.symm

theorem signed_guard_nonnegative {M : Type*} [Fintype M] (c r : M→ℝ) (G : M→ℝ→ℝ)
    (hr : ∀m,r m≠0) {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b) (u v : ℝ)
    (h₁ : 0≤signedTest c r G u v a) (h₂ : 0≤signedTest c r G u v b) :
    0≤signedTest c r (fun m z => secant (G m) (a/r m) (b/r m) z) u v t := by
  rw [signed_secant c r G hr hab]
  exact secant_nonnegative hab ht h₁ h₂

theorem signed_guard_identity {M : Type*} [Fintype M] (c r : M→ℝ) (G : M→ℝ→ℝ)
    (hr : ∀m,r m≠0) {a b : ℝ} (hab : a<b) (u v t : ℝ)
    (h₁ : signedTest c r G u v a=0) (h₂ : signedTest c r G u v b=0) :
    signedTest c r (fun m z => secant (G m) (a/r m) (b/r m) z) u v t=0 := by
  rw [signed_secant c r G hr hab,secant,h₁,h₂];ring

/-- Every pair of distinct positive centers is separated by one common nonzero
relative-guard width. Endpoints can be included as extra centers; coincidences are allowed. -/
theorem finite_guard_width {M : Type*} [Fintype M] (x : M→ℝ) :
    ∃ δ : ℝ, 0<δ ∧ δ<1/4 ∧ ∀i j, x i<x j → x i*(1+δ)<x j*(1-δ) := by
  have hpair (i j : M) : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), x i<x j→x i*(1+d)<x j*(1-d) := by
    by_cases hij : x i<x j
    · have h₁ : Tendsto (fun d : ℝ => x i*(1+d)) (𝓝 0) (𝓝 (x i)) := by
        simpa only [Pi.mul_apply,add_zero,mul_one] using
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id) :
            ContinuousAt (fun d : ℝ => x i*(1+d)) 0).tendsto
      have h₂ : Tendsto (fun d : ℝ => x j*(1-d)) (𝓝 0) (𝓝 (x j)) := by
        simpa only [Pi.mul_apply,sub_zero,mul_one] using
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id) :
            ContinuousAt (fun d : ℝ => x j*(1-d)) 0).tendsto
      exact (h₁.eventually_lt h₂ hij).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  have hAll : ∀ᶠ d : ℝ in 𝓝 (0:ℝ),∀i j,x i<x j→x i*(1+d)<x j*(1-d) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hpair i)
  have hp : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  have hq : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), d<1/4 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  exact (hp.and (hq.and (hAll.filter_mono nhdsWithin_le_nhds))).exists

theorem secant_oscillation {f : ℝ→ℝ} {a b t ε : ℝ} (hab : a<b) (ht : t∈Icc a b)
    (ha : |f a-f t|≤ε) (hb : |f b-f t|≤ε) : |secant f a b t-f t|≤ε := by
  obtain ⟨hp,hq⟩ := theta_in_interval hab ht
  let q := theta a b t
  have hq' : 0≤1-q := sub_nonneg.2 hq
  have hp' : 0≤q := hp
  calc
    _ = |(1-q)*(f a-f t)+q*(f b-f t)| := by congr 1;unfold secant;ring
    _ ≤ (1-q)*|f a-f t|+q*|f b-f t| := by
      simpa only [abs_mul,abs_of_nonneg hq',abs_of_nonneg hp'] using abs_add_le ((1-q)*(f a-f t)) (q*(f b-f t))
    _ ≤ (1-q)*ε+q*ε := add_le_add (mul_le_mul_of_nonneg_left ha hq') (mul_le_mul_of_nonneg_left hb hp)
    _ = ε := by ring

/-- Same modulus and tolerance for finitely many continuous component functions
on a compact interval, for ANY sufficiently fine secant cell, no derivative control required. -/
theorem common_secant_modulus {M : Type*} [Fintype M] (G : M→ℝ→ℝ) (L U ε : ℝ)
    (hG : ∀i,ContinuousOn (G i) (Icc L U)) (hε : 0<ε) :
    ∃δ>0,∀i a b t, a∈Icc L U→b∈Icc L U→a<b→t∈Icc a b→b-a<δ→
      |secant (G i) a b t-G i t|≤ε := by
  have each (i : M) : ∃ d>0,∀a∈Icc L U,∀b∈Icc L U, dist a b<d→dist (G i a) (G i b)<ε :=
    Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (hG i)) ε hε
  choose d hd hmod using each
  let S := insert (1:ℝ) (Finset.univ.image d)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  let δ := S.min' hS
  have hδ : 0<δ := by
    have H := S.min'_mem hS
    rcases Finset.mem_insert.1 H with h|h
    · change 0<S.min' hS;rw [h];norm_num
    · obtain ⟨i,_,hh⟩ := Finset.mem_image.1 h
      change 0 < S.min' hS
      rw [←hh]
      exact hd i
  refine ⟨δ,hδ,?_⟩
  intro i a b t ha hb hab ht hd'
  have hm : δ≤d i := S.min'_le (d i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have ht' : t∈Icc L U := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  apply secant_oscillation hab ht
  · exact (hmod i a ha t ht' (by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 ht.1)];linarith [ht.2])).le
  · exact (hmod i b hb t ht' (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 ht.2)];linarith [ht.1])).le

#print axioms signed_guard_nonnegative
#print axioms finite_guard_width
#print axioms common_secant_modulus
end Release007.Analytic.Binary
