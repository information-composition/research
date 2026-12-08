import Release007.AnalyticQuantumDirRay
/-! # Two-sided exterior rate (11) on the actual finite matrix/Dirichlet profile
Positivity constants, the grid, the polynomial exponent, and the two-parameter
uniformity are all exhibited. The upper exponential rate is EXACTLY the true
maximizing-ray score, with no additive rate loss. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped Release007.Analytic.QuantumHinge.MatrixMeasure MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def exteriorProfile {I : Type*} [Fintype I] [DecidableEq I] (A : Mat I) (n : ℕ)
    (B : Fin (n+1)→Mat I) (t : ℝ) (u : Fin (n+1)→ℝ) :=
  dirAvg n (fun i=>t*u i) B (qExtended (1+t) A)

omit [Nonempty I] in
private theorem scalar_lower {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0<t) (v : UnitRay I) :
    rayValue A v*(rayValue A v/rayValue B v)^t≤qExtended (1+t) A B := by
  classical
  have hh:=sandwichedMoment_lower hA hB (by linarith : 1<1+t) v
  rw [show 1+t-1=t from by ring,Real.rpow_add (ray_pos hA _) 1 t,Real.rpow_one] at hh
  rw [qExtended,if_pos hB,Real.div_rpow (ray_pos hA _).le (ray_pos hB _).le,←mul_div_assoc]
  exact hh

omit [Nonempty I] in
private theorem tr_nonneg {A : Mat I} (hA : A.PosDef) : 0≤A.trace.re := by
  rw [hA.1.trace_eq_sum_eigenvalues];simp only [Complex.re_sum];exact Finset.sum_nonneg fun i _=>(hA.eigenvalues_pos _).le

theorem exterior_fixed_grid {S : Set (Mat I)} [CompactSpace S] (hc : Convex ℝ S)
    (hS : ∀Y:S,(Y:Mat I).PosDef) {A : Mat I} (hA : A.PosDef) (n : ℕ) (B : Fin (n+1)→S)
    {t m M : ℝ} (ht : 0<t) (hm : 0<m) (hM : 0≤M)
    (ha : ∀v : UnitRay I,m≤rayValue A v) (hb : ∀Y : S,∀v : UnitRay I,m≤rayValue (Y:Mat I) v)
    (haM : entryBudget A≤M) (hbM : ∀Y : S,entryBudget (Y:Mat I)≤M)
    (u : Fin (n+1)→ℝ) (hu : ∀i,0<u i) (hu₁ : ∑i,u i=1) (k : ℕ) (hk : 0<k) (htk : t≤k) :
    let H := maxRayRate A (fun i=>(B i:Mat I)) u
    let E := exteriorProfile A n (fun i=>(B i:Mat I)) t u
    m*Real.exp (t*H)≤E ∧ E≤A.trace.re*Real.exp (8*M/m)*(Fintype.card (RayGrid I k):ℝ)*Real.exp (t*H) := by
  classical
  dsimp only
  let p (i : Fin (n+1)) := t*u i
  let μ := (dirLaw (X:=S) (affineMix (S:=S) (E:=Mat I) hc) n p B : Measure S)
  let R := rayRate A (fun i=>(B i:Mat I)) u
  let H := maxRayRate A (fun i=>(B i:Mat I)) u
  let Q : C(S,ℝ) := ⟨fun Y=>qExtended (1+t) A (Y:Mat I),ContinuousOn.comp_continuous
    (sandwich_continuousOn hA (1+t)) continuous_subtype_val (fun Y=>hS Y)⟩
  let T (v : UnitRay I) := rayTest hS hA t v
  have hreal : exteriorProfile A n (fun i=>(B i:Mat I)) t u=∫Y,Q Y ∂μ :=
    dirAvg_eq_integral (E:=Mat I) (S:=S) hc n p (fun i=>mul_pos ht (hu i)) B _ Q (fun _=>rfl)
  rw [hreal]
  have hT (v : UnitRay I) : ∫Y,T v Y ∂μ=Real.exp (t*R v) := integral_rayTest hc hS hA n t ht u hu hu₁ B v
  obtain ⟨v,hv,hmax⟩:=maxRayRate_attained hA (fun i=>(B i:Mat I)) (fun i=>hS (B i)) u
  have he (w : UnitRay I) : R w≤H := (hmax w).trans_eq hv
  have hve : R v=H := hv
  constructor
  · calc
      _ ≤ rayValue A v*Real.exp (t*H) := mul_le_mul_of_nonneg_right (ha _) (Real.exp_pos _).le
      _ = ∫Y, rayValue A v*T v Y ∂μ := by rw [integral_const_mul,hT,hve]
      _ ≤ _ := integral_mono ((compact_integrable _ _).const_mul _) (compact_integrable Q μ)
        (fun Y=>scalar_lower hA (hS Y) ht v)
  · obtain ⟨V,hV⟩:=unitRay_net (I:=I) k hk
    let C := A.trace.re*Real.exp (8*M/m)
    have hC : 0≤C := mul_nonneg (tr_nonneg hA) (Real.exp_pos _).le
    have hsum : ∫Y,∑j,T (V j) Y ∂μ = ∑j,Real.exp (t*R (V j)) := by
      rw [integral_finset_sum _ (fun j _=>compact_integrable (T (V j)) μ)];simp_rw [hT]
    have htop (Y : S) : Q Y≤C*∑j,T (V j) Y := by
      change qExtended (1+t) A (Y:Mat I)≤_
      rw [qExtended,if_pos (hS Y)]
      exact quantum_net_upper k hk V hV hA (hS Y) ht htk hm hM ha (hb Y) haM (hbM Y)
    calc
      _ ≤ ∫Y,C*∑j,T (V j) Y ∂μ := integral_mono (compact_integrable Q μ)
        ((integrable_finset_sum _ (fun j _=>compact_integrable (T (V j)) μ)).const_mul C) htop
      _ = C*∑j,Real.exp (t*R (V j)) := by rw [integral_const_mul,hsum]
      _ ≤ C*∑_j : RayGrid I k,Real.exp (t*H) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _=>Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (he _) ht.le)) hC
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

/-- Exactly Eq. (11), for every order at least 1 and every normalized positive
active direction, with constants depending only on the original faithful
matrices. The explicit polynomial exponent is twice the Hilbert dimension.
Any zero denominator weight is omitted by using its finite active set. -/
theorem exterior_rate_uniform {A : Mat I} (hA : A.PosDef) (n : ℕ) (B : Fin (n+1)→Mat I)
    (hB : ∀j,(B j).PosDef) :
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀t : ℝ,1≤t → ∀ u : Fin (n+1)→ℝ,(∀i,0<u i)→(∑i,u i=1)→
      c*Real.exp (t*maxRayRate A B u)≤exteriorProfile A n B t u ∧
      exteriorProfile A n B t u≤C*(1+t)^(2*Fintype.card I)*Real.exp (t*maxRayRate A B u) := by
  classical
  let S := convexHull ℝ (range B)
  have cS : Convex ℝ S := convex_convexHull _ _
  letI : CompactSpace S := isCompact_iff_compactSpace.mp ((finite_range B).isCompact_convexHull)
  let Bs (i) : S := ⟨B i,subset_convexHull ℝ _ (mem_range_self i)⟩
  letI : Nonempty S := ⟨Bs 0⟩
  have hinc : range B ⊆ {M : Mat I | M.PosDef} := by
    rintro T ⟨j,rfl⟩;exact hB j
  have hS : ∀Y:S,(Y:Mat I).PosDef := fun Y=>convexHull_min hinc (matrix_pd_convex (I:=I)) Y.2
  obtain ⟨m,M,hm,hM,h₁,h₂,h₃,h₄⟩:=faithful_compact_bounds hS hA
  let K := A.trace.re*Real.exp (8*M/m)
  let D := 2*Fintype.card I
  have hK : 0≤K := mul_nonneg (tr_nonneg hA) (Real.exp_pos _).le
  refine ⟨m,(K+1)*(3:ℝ)^D,hm,mul_pos (by linarith) (by positivity),?_⟩
  intro t ht u hu hu₁
  have ht₀ : 0<t := by linarith
  let k := ⌈t⌉₊
  have hk : 0<k := Nat.one_le_ceil_iff.2 ht₀
  have htk : t≤k := Nat.le_ceil _
  have hkt : (k:ℝ)<t+1 := Nat.ceil_lt_add_one ht₀.le
  have h := exterior_fixed_grid cS hS hA n Bs ht₀ hm hM h₁ h₂ h₃ h₄ u hu hu₁ k hk htk
  change m*Real.exp (t*maxRayRate A B u)≤exteriorProfile A n B t u ∧
    exteriorProfile A n B t u≤K*(Fintype.card (RayGrid I k):ℝ)*Real.exp (t*maxRayRate A B u) at h
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
  rw [rayGrid_card];push_cast
  calc
    K*(2*(k:ℝ)+1)^D ≤ (K+1)*(3*(1+t))^D := by
      apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by linarith)
    _ = _ := by rw [mul_pow];ring

#print axioms exterior_fixed_grid
#print axioms exterior_rate_uniform
end Release007.Analytic.QuantumHinge