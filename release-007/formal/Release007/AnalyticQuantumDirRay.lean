import Release007.AnalyticQuantumCompact
import Release007.AnalyticDirichletLinear
/-! # Scalar ray-moment identity for the actual Dirichlet averaged matrix profile -/
noncomputable section
open Matrix Set MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
namespace Release007.Analytic.QuantumHinge
namespace MatrixMeasure
scoped instance (I : Type*) : MeasurableSpace (Mat I) := borel _
scoped instance (I : Type*) : BorelSpace (Mat I) := ⟨rfl⟩
end MatrixMeasure
open scoped MatrixMeasure

variable {I : Type*} [Fintype I] [DecidableEq I]

def rayLinear (v : I→ℂ) : Mat I→ₗ[ℝ]ℝ where
  toFun A := rayValue A v
  map_add' _ _ := ray_add .. 
  map_smul' _ _ := ray_smul .. 

def rayRate {J : Type*} [Fintype J] (A : Mat I) (B : J→Mat I) (u : J→ℝ) (v : UnitRay I) :=
  Real.log (rayValue A v)-∑j,u j*Real.log (rayValue (B j) v)

omit [DecidableEq I] in
theorem rayRate_cont {J : Type*} [Fintype J] {A : Mat I} (hA : A.PosDef) (B : J→Mat I)
    (hB : ∀j,(B j).PosDef) (u : J→ℝ) : Continuous (rayRate A B u) :=
  ((ray_cont_vec A).log (fun v=>(ray_pos hA v).ne')).sub
    (continuous_finset_sum _ (fun j _=>continuous_const.mul ((ray_cont_vec (B j)).log (fun v=>(ray_pos (hB j) v).ne'))))

/-- The maximum in Eq. (10) is attained by a true ray; its value is the
supremum, without making a discontinuous maximizing-vector selection. -/
def maxRayRate {J : Type*} [Fintype J] (A : Mat I) (B : J→Mat I) (u : J→ℝ) := sSup (range (rayRate A B u))

theorem maxRayRate_attained [Nonempty I] {J : Type*} [Fintype J] {A : Mat I} (hA : A.PosDef)
    (B : J→Mat I) (hB : ∀j,(B j).PosDef) (u : J→ℝ) :
    ∃v : UnitRay I,rayRate A B u v=maxRayRate A B u ∧ ∀w : UnitRay I,rayRate A B u w≤rayRate A B u v := by
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (rayRate_cont hA B hB u).continuousOn
  have hmax : IsGreatest (range (rayRate A B u)) (rayRate A B u v) :=
    ⟨mem_range_self _,fun _ ⟨w,hw⟩=> hw ▸ hv (mem_univ w)⟩
  exact ⟨v,hmax.csSup_eq.symm,fun w=>hv (mem_univ w)⟩

def rayTest {S : Set (Mat I)} (hS : ∀Y:S,(Y:Mat I).PosDef) {A : Mat I} (hA : A.PosDef)
    (t : ℝ) (v : UnitRay I) : C(S,ℝ) where
  toFun Y := (rayValue A v / rayValue (Y:Mat I) v)^t
  continuous_toFun := by
    have hy : Continuous (fun Y : S=>rayValue (Y:Mat I) (v:I→ℂ)) := (ray_cont_matrix (v:I→ℂ)).comp continuous_subtype_val
    have hh : Continuous (fun Y : S=>rayValue A v/rayValue (Y:Mat I) v) := continuous_const.div hy (fun Y=>(ray_pos (hS Y) v).ne')
    exact hh.rpow_const (fun Y=>Or.inl (div_pos (ray_pos hA v) (ray_pos (hS Y) v)).ne')

/-- The expectation for one fixed measured ray is exactly its scalar exponential
rate. The same law (same weights, matrices and order) is used on both sides. -/
theorem integral_rayTest {S : Set (Mat I)} [CompactSpace S] (hc : Convex ℝ S)
    (hS : ∀Y:S,(Y:Mat I).PosDef) {A : Mat I} (hA : A.PosDef) (n : ℕ) (t : ℝ) (ht : 0<t)
    (u : Fin (n+1)→ℝ) (hu : ∀i,0<u i) (hu₁ : ∑i,u i=1) (B : Fin (n+1)→S) (v : UnitRay I) :
    (∫Y,rayTest hS hA t v Y ∂(dirLaw (X:=S) (affineMix (E:=Mat I) (S:=S) hc) n (fun i=>t*u i) B : Measure S)) =
      Real.exp (t*rayRate A (fun i=>(B i:Mat I)) u v) := by
  let p (i : Fin (n+1)) := t*u i
  have hp (i) : 0<p i := mul_pos ht (hu i)
  have hs : ∑i,p i=t := by dsimp [p];rw [←Finset.mul_sum,hu₁,mul_one]
  let b (i : Fin (n+1)) := rayValue (B i:Mat I) v
  let a := rayValue A v
  have ha : 0<a := ray_pos hA v
  have hb (i) : 0<b i := ray_pos (hS _) _
  let f (Y : Mat I) := a^t*(rayValue Y v)^(-t)
  have H := dirAvg_eq_integral (E:=Mat I) (S:=S) hc n p hp B f (rayTest hS hA t v) (fun Y=>by
    change a^t*(rayValue (Y:Mat I) v)^(-t)=(a/rayValue (Y:Mat I) v)^t
    rw [Real.div_rpow ha.le (ray_pos (hS Y) v).le,Real.rpow_neg (ray_pos (hS Y) v).le,div_eq_mul_inv])
  rw [←H]
  dsimp only [f]
  rw [dirAvg_const_mul]
  have HH := dirAvg_map_linear (rayLinear v) n p (fun i=>(B i:Mat I)) (fun x : ℝ=>x^(-t))
  change dirAvg n p b (fun x : ℝ=>x^(-t))=dirAvg n p (fun i=>(B i:Mat I)) (fun Y=>(rayValue Y v)^(-t)) at HH
  rw [←HH,←hs,dirichlet_inverse_moment n p b hp hb,hs,Real.rpow_def_of_pos ha]
  simp_rw [fun i=>Real.rpow_def_of_pos (hb i) (-p i)]
  rw [←Real.exp_sum,←Real.exp_add]
  congr 1
  simp only [rayRate,p,b,a,mul_sub,Finset.mul_sum]
  rw [sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl;intro i _;ring

#print axioms integral_rayTest
#print axioms maxRayRate_attained
end Release007.Analytic.QuantumHinge