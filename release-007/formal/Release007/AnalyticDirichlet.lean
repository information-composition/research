import Release007.AnalyticBeta

/-! # All finite positive Dirichlet shapes: separate homogeneity
We use the independent beta stick-breaking definition of the Dirichlet functional:
split the first weight from the recursively normalized remaining weights. The proof
therefore applies at every finite support size and for arbitrary positive REAL
shape parameters. No unproved simplex substitution or probability axiom is added.
-/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def blend (x : ℝ) (A B : E) : E := x • A + (1-x) • B

theorem blend_tilt {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo 0 1) (A B : E) :
    blend x (a • A) (b • B) = mixMass a b x • blend (betaTilt a b x) A B := by
  have hn := (mixMass_pos ha hb hx).ne'
  simp only [blend, smul_add, smul_smul, betaTilt]
  congr 1 <;> (congr 1; field_simp)
  unfold mixMass
  ring

def HomNeg (F : E → ℝ) (t : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ V : E, F (c • V) = c^(-t) * F V

/-- This lifts the scalar beta substitution to arbitrary homogeneous matrix tests,
or to tests on any real module. -/
theorem beta_homogeneous {F : E → ℝ} {p q a b : ℝ} (hp : 0<p) (hq : 0<q)
    (ha : 0<a) (hb : 0<b) (hf : HomNeg F (p+q)) (A B : E) :
    betaAvg p q (fun x => F (blend x (a•A) (b•B))) =
    a^(-p) * b^(-q) * betaAvg p q (fun x => F (blend x A B)) := by
  calc
    _ = betaAvg p q (fun x => (mixMass a b x)^(-(p+q)) * F (blend (betaTilt a b x) A B)) :=
      betaAvg_congr fun x hx => by rw [blend_tilt ha hb hx, hf _ (mixMass_pos ha hb hx)]
    _ = _ := beta_tilt_identity ha hb hp hq (fun x => F (blend x A B))

/-- Dirichlet expectation in stick-breaking coordinates, represented as successive
normalized one-dimensional Lebesgue integrals. The index set has n+1 active entries. -/
def dirAvg : (n : ℕ) → (Fin (n+1) → ℝ) → (Fin (n+1) → E) → (E → ℝ) → ℝ
  | 0, _, v, F => F (v 0)
  | n+1, p, v, F =>
    dirAvg n (fun j => p j.succ) (fun j => v j.succ) (fun y =>
      betaAvg (p 0) (∑ j : Fin (n+1), p j.succ) (fun x => F (blend x (v 0) y)))

theorem dirAvg_const_mul (n : ℕ) (p : Fin (n+1)→ℝ) (v : Fin (n+1)→E)
    (c : ℝ) (F : E→ℝ) :
    dirAvg n p v (fun x => c * F x) = c * dirAvg n p v F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [dirAvg, betaAvg_const_mul]
    exact ih _ _ _

theorem dirAvg_single_point (n : ℕ) (p : Fin (n+1)→ℝ) (hp : ∀i,0<p i)
    (v : E) (F : E → ℝ) : dirAvg n p (fun _ => v) F = F v := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [dirAvg, ih (fun j => p j.succ) (fun j => hp j.succ)]
    have hb : 0 < ∑ j : Fin (n+1), p j.succ :=
      Finset.sum_pos (fun j _ => hp j.succ) Finset.univ_nonempty
    have hb' (x : ℝ) : blend x v v = v := by
      simp only [blend, ← add_smul, add_sub_cancel, one_smul]
    simp_rw [hb']
    simpa [betaAvg_one (hp 0) hb] using
      (betaAvg_const_mul (p 0) (∑ j : Fin (n+1), p j.succ) (F v) (fun _ => 1))

/-- The Dirichlet moment of an arbitrary homogeneous functional separately scales by
each atom's own exponent, even for a noncommuting family in a real vector space. -/
theorem dirichlet_homogeneous (n : ℕ) (p : Fin (n+1)→ℝ) (hp : ∀i,0<p i)
    (v : Fin (n+1)→E) (c : Fin (n+1)→ℝ) (hc : ∀i,0<c i)
    (F : E → ℝ) (hf : HomNeg F (∑i,p i)) :
    dirAvg n p (fun i => c i • v i) F = (∏i, c i^(-(p i))) * dirAvg n p v F := by
  induction n generalizing F with
  | zero =>
    simpa [dirAvg,Fin.sum_univ_one,Fin.prod_univ_one] using
      (hf (c 0) (hc 0) (v 0))
  | succ n ih =>
    let q : ℝ := ∑ j : Fin (n+1), p j.succ
    have hq : 0 < q := Finset.sum_pos (fun j _ => hp j.succ) Finset.univ_nonempty
    have H : HomNeg F (p 0 + q) := by
      rw [Fin.sum_univ_succ] at hf
      exact hf
    let G (y : E) := betaAvg (p 0) q (fun x => F (blend x (v 0) y))
    have hs (y : E) : betaAvg (p 0) q (fun x => F (blend x (c 0 • v 0) y)) =
        c 0^(-(p 0)) * G y := by
      simpa [G] using beta_homogeneous (hp 0) hq (hc 0) zero_lt_one H (v 0) y
    have hG : HomNeg G q := by
      intro d hd y
      simpa [G] using beta_homogeneous (hp 0) hq zero_lt_one hd H (v 0) y
    rw [dirAvg,dirAvg,Fin.prod_univ_succ]
    change dirAvg n (fun j => p j.succ) (fun j => c j.succ • v j.succ)
      (fun y => betaAvg (p 0) q (fun x => F (blend x (c 0 • v 0) y))) =
      (_ * _) * dirAvg n _ _ G
    simp_rw [hs]
    rw [dirAvg_const_mul,ih (fun j => p j.succ) (fun j => hp j.succ)
       (fun j => v j.succ) (fun j => c j.succ) (fun j => hc j.succ) G hG,mul_assoc]

/-- Congruence on just the convex support, not on unattainable module values. -/
theorem dirAvg_congr_on (S : Set E) (hs : ∀ x ∈ Ioo 0 1, ∀ a∈S, ∀ b∈S, blend x a b∈S)
    (n : ℕ) (p : Fin (n+1)→ℝ) (v : Fin (n+1)→E) (hv : ∀i, v i ∈ S)
    (F G : E→ℝ) (h : EqOn F G S) : dirAvg n p v F = dirAvg n p v G := by
  induction n generalizing F G with
  | zero => exact h (hv 0)
  | succ n ih =>
    apply ih _ _ (fun j => hv j.succ)
    intro y hy
    apply betaAvg_congr
    intro x hx
    exact h (hs x hx _ (hv 0) _ hy)

/-- Formula (9) on every positive finite support: the actual scalar Dirichlet integral
has the exact product of negative real powers, with t the sum of shape parameters. -/
theorem dirichlet_inverse_moment (n : ℕ) (p b : Fin (n+1)→ℝ) (hp : ∀i,0<p i)
    (hb : ∀i,0<b i) :
    dirAvg n p b (fun y => y^(-(∑i,p i))) = ∏ i, b i^(-(p i)) := by
  let t := ∑i,p i
  let F (y : ℝ) := |y|^(-t)
  have hf : HomNeg F t := by
    intro c hc v
    simp [F, smul_eq_mul, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg v)]
  have hh := dirichlet_homogeneous n p hp (fun _ => (1:ℝ)) b hb F hf
  simp only [smul_eq_mul, mul_one,dirAvg_single_point n p hp 1 F] at hh
  have h1 : F 1 = 1 := by simp [F]
  rw [h1,mul_one] at hh
  refine (dirAvg_congr_on (Ioi 0) ?_ n p b hb _ F ?_).trans hh
  · intro x hx a ha b hb
    exact mixMass_pos ha hb hx
  · intro y hy
    exact congrArg (fun z : ℝ => z^(-t)) (abs_of_pos hy).symm

#print axioms dirichlet_homogeneous
#print axioms dirichlet_inverse_moment
end Release007.Analytic
