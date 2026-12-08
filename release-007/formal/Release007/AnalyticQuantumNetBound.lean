import Release007.AnalyticRayControl
import Release007.AnalyticSandwichProfiles
/-! # Pointwise polynomial-grid upper comparison for the genuine quantum moment
The maximizing ray may vary wildly with the averaging point. A *single*
finite internal ray grid works for all faithful denominator matrices with a
common spectral floor and entry bound. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem exp_ratio_of_error {a b x m : ℝ} (hm : 0<m) (hb : m≤b) (hx : 0≤x)
    (h : |a-b|≤x) : a≤Real.exp (x/m)*b := by
  have h₀ : a-b≤x := (le_abs_self _).trans h
  have hg : x≤(x/m)*b := calc
    _ = (x/m)*m := (div_mul_cancel₀ _ hm.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (div_nonneg hx hm.le)
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/m)) (hm.le.trans hb)
  linarith

private theorem ratio_pair {a a' b b' c : ℝ} (ha : 0<a) (hb : 0<b) (hb' : 0<b')
    (h₁ : a≤Real.exp c*a') (h₂ : b'≤Real.exp c*b) :
    a/b≤Real.exp (2*c)*(a'/b') := by
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ hb hb').2
  have hr : 0≤Real.exp c*a' := ha.le.trans h₁
  have h := mul_le_mul h₁ h₂ hb'.le hr
  rw [show 2*c=c+c from by ring,Real.exp_add]
  linarith

/-- No assumption about an optimizing quantum measurement: this is a bound on
the original Q itself, with one finite set of actual unit test rays. -/
theorem net_upper_of_order [Nonempty I] (n : ℕ) (hn : 0<n) (V : RayGrid I n→UnitRay I)
    (hV : ∀v : UnitRay I,∃k,∀j : I,‖(v:I→ℂ) j-((V k):I→ℂ) j‖≤2/n)
    {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {t m M : ℝ}
    (ht : 0<t) (htn : t≤n) (hm : 0<m) (hM : 0≤M)
    (hA₀ : ∀v : UnitRay I,m≤rayValue A v) (hB₀ : ∀v : UnitRay I,m≤rayValue B v)
    (hMA : entryBudget A≤M) (hMB : entryBudget B≤M)
    (Q:ℝ) (ord:∀R>0,A≤R • B→Q≤A.trace.re*R^t) :
    Q ≤
      A.trace.re*Real.exp (8*M/m)* ∑k,(rayValue A (V k)/rayValue B (V k))^t := by
  classical
  let d : ℝ := 2/n
  let c := (2*M*d)/m
  let F (k : RayGrid I n) := rayValue A (V k)/rayValue B (V k)
  have hF (k) : 0<F k := div_pos (ray_pos hA _) (ray_pos hB _)
  obtain ⟨k,_,hk⟩:=Finset.univ.exists_max_image F Finset.univ_nonempty
  have hR : A≤(Real.exp (2*c)*F k) • B := by
    apply ray_order hA.1 hB.1
    intro v
    obtain ⟨j,hj⟩:=hV v
    have hdn : 0≤d := by unfold d;positivity
    have err (G : Mat I) (hG : entryBudget G≤M) :
        |rayValue G v-rayValue G (V j)|≤2*M*d :=
      (ray_error hdn hj G).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) hdn
    have h₁ := exp_ratio_of_error hm (hA₀ (V j)) (mul_nonneg (by positivity) hdn) (err A hMA)
    have hB' : |rayValue B (V j)-rayValue B v|≤2*M*d := by rw [abs_sub_comm];exact err B hMB
    have h₂ := exp_ratio_of_error hm (hB₀ v) (mul_nonneg (by positivity) hdn) hB'
    have hq := ratio_pair (ray_pos hA v) (ray_pos hB v) (ray_pos hB (V j)) h₁ h₂
    exact (div_le_iff₀ (ray_pos hB _)).1 (hq.trans (mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) (Real.exp_pos _).le))
  have htr : 0≤A.trace.re := by rw [hA.1.trace_eq_sum_eigenvalues];simp only [Complex.re_sum];exact Finset.sum_nonneg fun i _=>(hA.eigenvalues_pos _).le
  have H:=ord _ (mul_pos (Real.exp_pos _) (hF k)) hR
  rw [Real.mul_rpow (Real.exp_pos _).le (hF k).le,←Real.exp_mul] at H
  have he : 2*c*t≤8*M/m := by
    have nn : 0<(n:ℝ) := by exact_mod_cast hn
    have ht' := (div_le_one nn).2 htn
    calc
      _ = (8*M/m)*(t/n) := by dsimp [c,d];ring
      _ ≤ (8*M/m)*1 := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := mul_one _
  have hf : F k ^ t ≤ ∑j, F j ^ t := Finset.single_le_sum (fun j _=>Real.rpow_nonneg (hF j).le _) (Finset.mem_univ k)
  apply H.trans
  calc
    _ = A.trace.re*(Real.exp (2*c*t)*(F k)^t) := by ring
    _ ≤ A.trace.re*(Real.exp (8*M/m)*∑j,(F j)^t) := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.2 he) hf (Real.rpow_nonneg (hF k).le _) (Real.exp_pos _).le) htr
    _ = _ := by dsimp only [F];ring


theorem quantum_net_upper [Nonempty I] (n : ℕ) (hn : 0<n) (V : RayGrid I n→UnitRay I)
    (hV : ∀v : UnitRay I,∃k,∀j : I,‖(v:I→ℂ) j-((V k):I→ℂ) j‖≤2/n)
    {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {t m M : ℝ}
    (ht : 0<t) (htn : t≤n) (hm : 0<m) (hM : 0≤M)
    (hA₀ : ∀v : UnitRay I,m≤rayValue A v) (hB₀ : ∀v : UnitRay I,m≤rayValue B v)
    (hMA : entryBudget A≤M) (hMB : entryBudget B≤M) :
    sandwichedMoment (1+t) A B ≤
      A.trace.re*Real.exp (8*M/m)* ∑k,(rayValue A (V k)/rayValue B (V k))^t := by
  apply net_upper_of_order n hn V hV hA hB ht htn hm hM hA₀ hB₀ hMA hMB
  intro R hR h
  simpa only [show 1+t-1=t by ring,mul_comm _ A.trace.re] using sandwichedMoment_upper hA hB hR h (by linarith : 1<1+t)
#print axioms net_upper_of_order
#print axioms quantum_net_upper
end Release007.Analytic.QuantumHinge