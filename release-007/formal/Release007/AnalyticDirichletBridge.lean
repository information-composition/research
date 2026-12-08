import Release007.AnalyticDirichletSupport
import Mathlib.Analysis.Convex.Basic
/-! # The weak Dirichlet law equals the actual affine expectation (8)--(9)
Work on any compact convex support of a real normed space, including the
convex hull of finitely many faithful matrices. We identify the previously
proved real beta-integral recursion with the probability law whose boundary
continuity and strict endpoint support are proved without a density axiom. -/
noncomputable section
set_option maxHeartbeats 1600000
open Filter Set MeasureTheory
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def affineMix {S : Set E} (hS : Convex ℝ S) (a : S) : C(unitInterval×S,S) where
  toFun p := ⟨blend (p.1:ℝ) (a:E) (p.2:E),
    hS a.2 p.2.2 p.1.2.1 (sub_nonneg.2 p.1.2.2) (by ring)⟩
  continuous_toFun := by apply Continuous.subtype_mk;unfold blend;fun_prop

@[simp] theorem affineMix_zero {S : Set E} (hS : Convex ℝ S) (a y : S) : affineMix hS a (0,y)=y := by
  ext1;simp [affineMix,blend]
@[simp] theorem affineMix_one {S : Set E} (hS : Convex ℝ S) (a y : S) : affineMix hS a (1,y)=a := by
  ext1;simp [affineMix,blend]

theorem continuous_integral_uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun F : C(X,ℝ)=>∫x,F x ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
  intro f g
  simpa [Real.dist_eq,dist_eq_norm] using integral_uniform_bound μ f g

variable [MeasurableSpace E] [BorelSpace E]
/-- Equality for every continuous test on the support, with arbitrary behavior
of the raw test outside the support. In particular it applies when the raw
matrix integrand is only continuous on the faithful compact convex hull. -/
theorem dirAvg_eq_integral {S : Set E} [CompactSpace S] (hS : Convex ℝ S) (n : ℕ)
    (p : Fin (n+1)→ℝ) (hp : ∀i,0<p i) (v : Fin (n+1)→S) (f : E→ℝ) (F : C(S,ℝ))
    (hf : ∀y : S,f y=F y) :
    dirAvg n p (fun i=>(v i:E)) f = ∫y,F y ∂(dirLaw (X:=S) (affineMix (E:=E) (S:=S) hS) n p v : Measure S) := by
  induction n generalizing f F with
  | zero =>
    change f ↑(v 0)=∫y,F y ∂Measure.dirac (v 0)
    rw [integral_dirac];exact hf _
  | succ n ih =>
    let q : ℝ := ∑i : Fin (n+1),p i.succ
    have hq : 0<q := Finset.sum_pos (fun j _ => hp j.succ) Finset.univ_nonempty
    let μ : ProbabilityMeasure unitInterval := probBeta (p 0) q
    let K : C(S×unitInterval,ℝ) := ⟨fun u=>F (affineMix hS (v 0) (u.2,u.1)),
      (F.comp (affineMix hS (v 0))).continuous.comp continuous_swap⟩
    let G : C(S,ℝ) := ⟨fun y=>∫x,K.curry y x ∂(μ:Measure unitInterval),
      (continuous_integral_uniform (μ:Measure unitInterval)).comp K.curry.continuous⟩
    rw [dirAvg,dirLaw,integral_mix_tail]
    apply ih (fun i=>p i.succ) (fun i=>hp i.succ) (fun i=>v i.succ) _ G
    intro y
    change betaAvg (p 0) q (fun x=>f (blend x ↑(v 0) ↑y))=∫x,K.curry y x ∂closedBeta (p 0) q
    rw [closedBeta_integral (hp 0) hq (K.curry y)]
    apply betaAvg_congr
    intro x hx
    have ht := hf (affineMix hS (v 0) (clipI x,y))
    change f (blend (clipI x:ℝ) ↑(v 0) ↑y)=K.curry y (clipI x) at ht
    rwa [clipI_of_mem x ⟨hx.1.le,hx.2.le⟩] at ht

/-- Exact active-vertex strictness for the SAME affine Dirichlet integral
already used for the separate homogeneity and scalar inverse moment. -/
theorem dirAvg_strict_of_atom {S : Set E} [CompactSpace S] (hS : Convex ℝ S) (n : ℕ)
    (p : Fin (n+1)→ℝ) (hp : ∀i,0<p i) (v : Fin (n+1)→S)
    (f g : E→ℝ) (F G : C(S,ℝ)) (hf : ∀y : S, f y=F y) (hg : ∀y : S,g y=G y)
    (h : ∀y,G y≤F y) (j : Fin (n+1)) (h₁ : G (v j)<F (v j)) :
    dirAvg n p (fun i=>(v i:E)) g < dirAvg n p (fun i=>(v i:E)) f := by
  rw [dirAvg_eq_integral hS n p hp v g G hg,dirAvg_eq_integral hS n p hp v f F hf]
  exact strict_average_of_vertex (dirLaw_charges _ (affineMix_zero hS) (affineMix_one hS) n p hp v j) F G h h₁

/-- Boundary limit of the original strictly-positive-shape integral for
possibly varying integrands, uniformly approaching the limiting test on
the compact faithful convex hull. The limit law omits each zero shape. -/
theorem dirAvg_tendsto_faces {S : Set E} [CompactSpace S] (hS : Convex ℝ S) (n : ℕ)
    {J : Type*} {l : Filter J} (P : J→Fin (n+1)→ℝ) (p : Fin (n+1)→ℝ)
    (hP : ∀j i,0<P j i) (hp : ∀i,0≤p i) (hs : 0<∑i,p i)
    (ht : ∀i,Tendsto (fun j=>P j i) l (𝓝 (p i))) (v : Fin (n+1)→S)
    (f : J→E→ℝ) (F : J→C(S,ℝ)) (G : C(S,ℝ)) (hf : ∀j (y:S),f j y=F j y)
    (hG : Tendsto F l (𝓝 G)) :
    Tendsto (fun j=>dirAvg n (P j) (fun i=>(v i:E)) (f j)) l
      (𝓝 (∫y,G y ∂(dirLaw (X:=S) (affineMix (E:=E) (S:=S) hS) n p v : Measure S))) := by
  let μ (j : J) := dirLaw (X:=S) (affineMix (S:=S) hS) n (P j) v
  let ν := dirLaw (X:=S) (affineMix (S:=S) hS) n p v
  have hμ : Tendsto μ l (𝓝 ν) := dirLaw_tendsto _ (affineMix_one hS) n P p
    (fun j i=>(hP j i).le) hp hs ht v
  have hfixed : Tendsto (fun j=>∫y,G y ∂(μ j : Measure S)) l (𝓝 (∫y,G y ∂(ν:Measure S))) :=
    (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp hμ
  rw [Metric.tendsto_nhds] at hG hfixed ⊢
  intro ε hε
  filter_upwards [hG (ε/2) (half_pos hε),hfixed (ε/2) (half_pos hε)] with j hj hg
  rw [dirAvg_eq_integral hS n (P j) (hP j) v (f j) (F j) (hf j),Real.dist_eq]
  rw [dist_eq_norm] at hj
  rw [Real.dist_eq] at hg
  exact (abs_sub_le (∫y,F j y ∂(μ j:Measure S)) (∫y,G y ∂(μ j:Measure S)) (∫y,G y ∂(ν:Measure S))).trans_lt
    (by linarith [integral_uniform_bound (μ j : Measure S) (F j) G])

#print axioms dirAvg_tendsto_faces
#print axioms dirAvg_eq_integral
#print axioms dirAvg_strict_of_atom
end Release007.Analytic