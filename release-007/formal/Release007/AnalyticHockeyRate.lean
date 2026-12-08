import Release007.AnalyticHockeyContinuous
import Release007.AnalyticExteriorRate
/-! # Exact homogeneity and matching tropical rate for the alternative exterior profile.
The Dirichlet law and the quantum max-ray rate are unchanged. The binary
integrand is explicitly the integrated hockey-stick curve, not the sandwich. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped Release007.Analytic.QuantumHinge.MatrixMeasure MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
namespace Release007.Analytic.Hockey
open QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def extended (t:ℝ) (A B:Mat I) := by classical exact if B.PosDef then moment t A B else 0
def profile (A:Mat I) (n:ℕ) (B:Fin (n+1)→Mat I) (t:ℝ) (u:Fin (n+1)→ℝ) :=
  dirAvg n (fun i=>t*u i) B (extended t A)

theorem ext_hom {A:Mat I} (hA:A.PosDef) (t:ℝ) : HomNeg (extended t A) t := by
  intro c hc B
  have h:(c • B).PosDef↔B.PosDef:=by
    refine ⟨fun h=>?_,fun h=>h.smul hc⟩
    simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] using h.smul (inv_pos.2 hc)
  classical
  by_cases b:B.PosDef
  · rw [extended,if_pos (h.2 b),extended,if_pos b]
    simpa only [one_smul,one_div,one_mul,Real.inv_rpow hc.le,Real.rpow_neg hc.le]
      using moment_scale hA b t one_pos hc
  · simp [extended,b,h]

theorem profile_scale (n:ℕ) (p c:Fin (n+1)→ℝ) (hp:∀i,0<p i) (hc:∀i,0<c i)
    (B:Fin (n+1)→Mat I) {A:Mat I} (hA:A.PosDef) {a:ℝ} (ha:0<a) :
    dirAvg n p (fun i=>c i • B i) (extended (∑i,p i) (a • A))=
      a^(1+∑i,p i)*(∏i,c i^(-p i))*dirAvg n p B (extended (∑i,p i) A) := by
  classical
  let t:=∑i,p i
  have eq:extended t (a • A)=fun X=>a^(1+t)*extended t A X:=by
    funext X;by_cases hx:X.PosDef
    · simp only [extended,if_pos hx]
      simpa [Real.rpow_add ha,Real.rpow_one,div_one] using moment_scale hA hx t ha one_pos
    · simp [extended,hx]
  change dirAvg n p (fun i=>c i • B i) (extended t (a • A))=_
  rw [eq,dirAvg_const_mul,dirichlet_homogeneous n p hp B c hc _ (ext_hom hA t)];ring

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
    let E := profile A n (fun i=>(B i:Mat I)) t u
    m*Real.exp (t*H)≤E ∧ E≤A.trace.re*Real.exp (8*M/m)*(Fintype.card (RayGrid I k):ℝ)*Real.exp (t*H) := by
  classical
  dsimp only
  let p (i : Fin (n+1)) := t*u i
  let μ := (dirLaw (X:=S) (affineMix (S:=S) (E:=Mat I) hc) n p B : Measure S)
  let R := rayRate A (fun i=>(B i:Mat I)) u
  let H := maxRayRate A (fun i=>(B i:Mat I)) u
  let Q : C(S,ℝ) := ⟨fun Y=>extended t A (Y:Mat I),by
      haveI : Nonempty S := ⟨B 0⟩
      simpa only [extended,if_pos (hS _)] using moment_on_support hS hA ht⟩
  let T (v : UnitRay I) := rayTest hS hA t v
  have hreal : profile A n (fun i=>(B i:Mat I)) t u=∫Y,Q Y ∂μ :=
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
        (fun Y=>by
          change rayValue A v*(rayValue A v/rayValue (Y:Mat I) v)^t≤extended t A (Y:Mat I)
          simpa only [extended,if_pos (hS Y)] using moment_ray_lower hA (hS Y) ht v)
  · obtain ⟨V,hV⟩:=unitRay_net (I:=I) k hk
    let C := A.trace.re*Real.exp (8*M/m)
    have hC : 0≤C := mul_nonneg (tr_nonneg hA) (Real.exp_pos _).le
    have hsum : ∫Y,∑j,T (V j) Y ∂μ = ∑j,Real.exp (t*R (V j)) := by
      rw [integral_finset_sum _ (fun j _=>compact_integrable (T (V j)) μ)];simp_rw [hT]
    have htop (Y : S) : Q Y≤C*∑j,T (V j) Y := by
      change extended t A (Y:Mat I)≤_
      rw [extended,if_pos (hS Y)]
      exact net_upper_of_order k hk V hV hA (hS Y) ht htk hm hM ha (hb Y) haM (hbM Y) _
        (fun R hr le=>moment_order_upper hA (hS Y) ht hr le)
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
      c*Real.exp (t*maxRayRate A B u)≤profile A n B t u ∧
      profile A n B t u≤C*(1+t)^(2*Fintype.card I)*Real.exp (t*maxRayRate A B u) := by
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
  change m*Real.exp (t*maxRayRate A B u)≤profile A n B t u ∧
    profile A n B t u≤K*(Fintype.card (RayGrid I k):ℝ)*Real.exp (t*maxRayRate A B u) at h
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
  rw [rayGrid_card];push_cast
  calc
    K*(2*(k:ℝ)+1)^D ≤ (K+1)*(3*(1+t))^D := by
      apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by linarith)
    _ = _ := by rw [mul_pow];ring

#print axioms exterior_fixed_grid
#print axioms exterior_rate_uniform
end Release007.Analytic.Hockey