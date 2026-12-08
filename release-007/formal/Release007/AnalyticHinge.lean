import Release007.AnalyticBlackwell
import Mathlib.Analysis.Convex.Slope

/-! # Release 007 §3: finite hinge tests imply convex order
The interpolation and the realizability theorem are proved, rather than assumed
under the name “binary Blackwell”. No rationality or positivity of slopes of
general convex test functions is assumed.
-/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary

def hinge (k t : ℝ) := max (t-k) 0

/-- The affine part is unrestricted; only the slope increments must be nonnegative. -/
inductive Generated : (ℝ→ℝ) → Prop
  | affine (a b : ℝ) : Generated (fun t => a+b*t)
  | step {g : ℝ→ℝ} (hg : Generated g) (k d : ℝ) (hd : 0≤d) :
      Generated (fun t => g t + d*hinge k t)

/-- A chord of a convex function is below the graph when extended to the right. -/
theorem chord_below {f : ℝ→ℝ} (hf : ConvexOn ℝ univ f) {a b u v t : ℝ}
    (huv : u<v) (hv : v≤t) (h1 : a+b*u=f u) (h2 : a+b*v=f v) : a+b*t≤f t := by
  rcases hv.eq_or_lt with rfl | hvt
  · exact h2.le
  have h := hf.slope_mono_adjacent (mem_univ u) (mem_univ t) huv hvt
  rw [←h1,←h2,show a+b*v-(a+b*u)=b*(v-u) by ring,mul_div_cancel_right₀ _ (sub_ne_zero.2 huv.ne')] at h
  have h' := (le_div_iff₀ (sub_pos.2 hvt)).1 h
  linarith

/-- Every convex test has an exact affine-plus-nonnegative-hinges representation
on a prescribed nonempty finite sample set. The constructed interpolant is
affine and remains below the original function on the whole right tail. -/
theorem finite_hinge_interpolant (f : ℝ→ℝ) (hf : ConvexOn ℝ univ f) (s : Finset ℝ) :
    s.Nonempty → ∃ g : ℝ→ℝ, ∃ a b : ℝ, Generated g ∧
       (∀ x∈s, g x=f x) ∧ ∀ t, (∀ x∈s, x≤t) → g t=a+b*t ∧ g t≤f t := by
  classical
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step u s hlt ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · let b := f u - f (u-1)
      let a := f u - b*u
      have h1 : a+b*(u-1)=f (u-1) := by dsimp [a,b]; ring
      have h2 : a+b*u=f u := by dsimp [a]; ring
      refine ⟨fun t => a+b*t,a,b,.affine a b,?_,?_⟩
      · simpa using h2
      · intro t ht
        exact ⟨rfl,chord_below hf (by linarith : u-1<u) (ht u (by simp)) h1 h2⟩
    · obtain ⟨g,a,b,hG,hm,hR⟩ := ih hne
      let m := s.max' hne
      have hmm : m ∈ s := s.max'_mem hne
      have hmax : ∀ x∈s, x ≤ m := fun x hx => s.le_max' x hx
      have hmu : m < u := hlt m hmm
      have hprev := hR m hmax
      have hu := hR u (fun x hx => (hlt x hx).le)
      let d := (f u-g u)/(u-m)
      have hd : 0≤d := div_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hmu).le
      have he : d*(u-m)=f u-g u := div_mul_cancel₀ _ (sub_ne_zero.2 hmu.ne')
      let g' (t : ℝ) := g t+d*hinge m t
      let a' := a-d*m
      let b' := b+d
      have right (t : ℝ) (ht : m≤t) : g' t = a'+b'*t := by
        dsimp only [g',a',b',hinge]
        rw [max_eq_left (sub_nonneg.2 ht), (hR t (fun x hx => (hmax x hx).trans ht)).1]
        ring
      have hu' : g' u=f u := by
        dsimp only [g',hinge]; rw [max_eq_left (sub_nonneg.2 hmu.le),he]; ring
      have hm' (x : ℝ) (hx : x∈s) : g' x=f x := by
        dsimp only [g',hinge]; rw [max_eq_right (sub_nonpos.2 (hmax x hx)),mul_zero,add_zero,hm x hx]
      refine ⟨g',a',b',.step hG m d hd,?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hu'
        · exact hm' _ hx
      · intro t ht
        have hut := ht u (Finset.mem_insert_self ..)
        have e := right t (hmu.le.trans hut)
        exact ⟨e,e.le.trans (chord_below hf hmu hut ((right m le_rfl).symm.trans (hm' m hmm))
          ((right u hmu.le).symm.trans hu'))⟩

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem weighted_affine (μ z : X→ℝ) (a b : ℝ) :
    (∑x, μ x*(a+b*z x)) = a*(∑x,μ x)+b*(∑x,μ x*z x) := by
  simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem weighted_step (μ z : X→ℝ) (g : ℝ→ℝ) (k d : ℝ) :
    (∑x, μ x*(g (z x)+d*hinge k (z x))) =
      (∑x,μ x*g (z x))+d*(∑x,μ x*hinge k (z x)) := by
  simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intros; ring

theorem generated_order (μ z : X→ℝ) (ν w : Y→ℝ)
    (hm : ∑y,ν y = ∑x,μ x) (hm' : ∑y,ν y*w y = ∑x,μ x*z x)
    (hh : ∀ k, ∑y,ν y*hinge k (w y) ≤ ∑x,μ x*hinge k (z x))
    {g : ℝ→ℝ} (hg : Generated g) : (∑y,ν y*g (w y)) ≤ ∑x,μ x*g (z x) := by
  induction hg with
  | affine a b => rw [weighted_affine,weighted_affine,hm,hm']
  | step hg k d hd ih =>
    rw [weighted_step,weighted_step]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (hh k) hd)

/-- A finite martingale kernel from only call-function inequalities and the two
conservation equations, for arbitrary real posterior coordinates. -/
theorem kernel_of_hinges [DecidableEq Y] [Nonempty Y]
    (μ z : X→ℝ) (ν w : Y→ℝ) (hν : ∀j,0≤ν j)
    (hm : ∑y,ν y = ∑x,μ x) (hm' : ∑y,ν y*w y = ∑x,μ x*z x)
    (hh : ∀ k, ∑y,ν y*hinge k (w y) ≤ ∑x,μ x*hinge k (z x)) :
    ∃ K : X→Y→ℝ, (∀x y,0≤K x y) ∧ (∀x, ∑y,K x y=1) ∧
      (∀y, ∑x,μ x*K x y=ν y) ∧ (∀y, ∑x,μ x*K x y*z x=ν y*w y) := by
  classical
  apply kernel_of_convex_order μ z ν w hν
  intro f hf
  let support := Finset.univ.image z ∪ Finset.univ.image w
  have hz (x : X) : z x ∈ support := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hw (y : Y) : w y ∈ support := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  let y₀ : Y := Classical.choice inferInstance
  obtain ⟨g,a,b,hG,he,-⟩ := finite_hinge_interpolant f hf support ⟨w y₀,hw y₀⟩
  have es := Finset.sum_congr rfl (fun x (_:x∈Finset.univ) => congrArg (μ x * ·) (he (z x) (hz x)))
  have et := Finset.sum_congr rfl (fun y (_:y∈Finset.univ) => congrArg (ν y * ·) (he (w y) (hw y)))
  simpa only [← es,← et] using generated_order μ z ν w hm hm' hh hG

#print axioms finite_hinge_interpolant
#print axioms kernel_of_hinges
end Release007.Analytic.Binary
