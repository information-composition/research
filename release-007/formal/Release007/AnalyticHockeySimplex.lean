import Release007.AnalyticHockeyRate
import Release007.AnalyticHockeyDPI
import Release007.AnalyticDirichletLinear
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
/-! # The physical all-orders exterior Dirichlet comparison, including strictness
All source/target blocks are integrated against the *same* probability law. 
The assumed binary gap in the strict implication is a gap only at one actual 
denominator row, not an assumption of strictness for the full profile. -/
noncomputable section
set_option maxHeartbeats 1200000
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge Graded
attribute [local irreducible] moment curve mellin profile
variable {I:Type*} [Fintype I] [DecidableEq I]
abbrev Simplex (n:ℕ):=stdSimplex ℝ (Fin (n+1))
def vert (n:ℕ) (i:Fin (n+1)) : Simplex n:=⟨Pi.single i 1,single_mem_stdSimplex _ _⟩
def mixLinear {k:Type*} [Fintype k] (B:k→Mat I) : (k→ℝ)→ₗ[ℝ] Mat I where
  toFun x:=∑i,x i • B i
  map_add' x y:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x:=by simp [Finset.smul_sum,smul_smul]

theorem mix_vert (n:ℕ) (B:Fin (n+1)→Mat I) (i:Fin (n+1)) :
    mixLinear B (vert n i).1=B i:=by
  classical
  change (∑j:Fin (n+1),((Pi.single i 1):Fin (n+1)→ℝ) j • B j)=_
  rw [Finset.sum_eq_single i] <;> simp_all [Pi.single_apply]

theorem mix_hull (n:ℕ) (B:Fin (n+1)→Mat I) (x:Simplex n) :
    mixLinear B x.1 ∈ convexHull ℝ (range B) :=
  (convex_convexHull ℝ (range B)).sum_mem (fun i _=>x.2.1 i) x.2.2
    (fun i _=>subset_convexHull ℝ _ (mem_range_self i))

theorem mix_pd (n:ℕ) {B:Fin (n+1)→Mat I} (hb:∀i,(B i).PosDef) (x:Simplex n) : (mixLinear B x.1).PosDef :=
  convexHull_min (show range B⊆{b:Mat I|b.PosDef} from by rintro _ ⟨i,rfl⟩;exact hb i)
    (matrix_pd_convex (I:=I)) (mix_hull n B x)

def simplexLaw (n:ℕ) (p:Fin (n+1)→ℝ) : ProbabilityMeasure (Simplex n) :=
  dirLaw (affineMix (convex_stdSimplex ℝ (Fin (n+1)))) n p (vert n)

abbrev hull {n:ℕ} (B:Fin (n+1)→Mat I):Set (Mat I):=convexHull ℝ (range B)
def pullHull (n:ℕ) (B:Fin (n+1)→Mat I) (x:Simplex n) : hull B:=⟨mixLinear B x.1,mix_hull n B x⟩

theorem pullHull_cont (n:ℕ) (B:Fin (n+1)→Mat I) : Continuous (pullHull n B) := by
  apply Continuous.subtype_mk
  change Continuous (fun x:Simplex n=>∑i, x.1 i • B i)
  exact continuous_finset_sum _ (fun i _=>((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

theorem curvedTest_cont [Nonempty I] (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I)
    (hb:∀i,(B i).PosDef) {t:ℝ} (ht:0<t) : Continuous (fun x:Simplex n=>moment t A (mixLinear B x.1)) := by
  letI:CompactSpace (hull B):=isCompact_iff_compactSpace.mp ((finite_range B).isCompact_convexHull)
  letI:Nonempty (hull B):=⟨⟨B 0,subset_convexHull ℝ _ (mem_range_self 0)⟩⟩
  have pos (b:hull B):(b:Mat I).PosDef:=convexHull_min (show range B⊆{b:Mat I|b.PosDef} from by
    rintro _ ⟨i,rfl⟩;exact hb i) (matrix_pd_convex (I:=I)) b.2
  have e:=(moment_on_support (S:=hull B) pos ha ht).comp (pullHull_cont n B)
  simpa only [Function.comp_def,pullHull] using e

def testMap [Nonempty I] (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I)
    (hb:∀i,(B i).PosDef) {t:ℝ} (ht:0<t) : C(Simplex n,ℝ) :=
  ⟨_,curvedTest_cont n ha B hb ht⟩

theorem profile_eq_law [Nonempty I] (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I)
    (hb:∀i,(B i).PosDef) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀i,0<u i) :
    profile A n B t u=∫x,testMap n ha B hb ht x ∂(simplexLaw n (fun i=>t*u i):Measure (Simplex n)) := by
  classical
  let p:=fun i=>t*u i
  have e:(fun i=>mixLinear B (vert n i).1)=B:=funext (mix_vert n B)
  have m:=dirAvg_map_linear (mixLinear B) n p (fun i=>(vert n i).1) (extended t A)
  rw [e] at m
  rw [profile]
  exact m.trans <| dirAvg_eq_integral (convex_stdSimplex ℝ (Fin (n+1))) n p (fun i=>mul_pos ht (hu i))
    (vert n) _ (testMap n ha B hb ht) (fun y=>by change extended t A (mixLinear B y.1)=_;simp [extended,mix_pd n hb y,testMap])

variable {S G Z W:Type*} [Fintype Z] [Fintype W]

theorem mixture_maps (H:Flags S G) (src:Z→Fin H.count) (dst:W→Fin H.count)
    {r:ℕ} (K:HKraus H src dst r) (n:ℕ)
    (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z)))) (D:Fin (n+1)→(w:W)→Operator (Fin (H.dim (dst w))))
    (hm:∀i,HMaps H src dst K (B i) (D i)) (x:Fin (n+1)→ℝ) :
    HMaps H src dst K (fun z=>mixLinear (fun i=>B i z) x) (fun w=>mixLinear (fun i=>D i w) x) := by
  intro w
  simp only [mixLinear,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_comm (f:=fun z j=>∑i,x i • (K z w j*B i z*(K z w j)ᴴ))]
  simp_rw [Finset.sum_comm (f:=fun z i=>x i • (K z w _*B i z*(K z w _)ᴴ))]
  rw [Finset.sum_comm]
  simp only [←Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _;congr 1
  rw [Finset.sum_comm];exact hm i w

def coll {Z:Type*} [Fintype Z] (H:Flags S G) (src:Z→Fin H.count) (n:ℕ) {t:ℝ} (ht:0<t)
    (A:(z:Z)→Operator (Fin (H.dim (src z)))) (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z))))
    (ha:∀z,(A z).PosDef) (hb:∀i z,(B i z).PosDef) : C(Simplex n,ℝ) :=
  ∑z, @testMap _ _ _ ⟨⟨0,H.dim_pos _⟩⟩ n _ (ha z) (fun i=>B i z) (fun i=>hb i z) t ht

theorem coll_eval {Z:Type*} [Fintype Z] (H:Flags S G) (src:Z→Fin H.count) (n:ℕ) {t:ℝ} (ht:0<t)
    (A:(z:Z)→Operator (Fin (H.dim (src z)))) (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z))))
    (ha:∀z,(A z).PosDef) (hb:∀i z,(B i z).PosDef) (x:Simplex n) :
    coll H src n ht A B ha hb x=∑z,moment t (A z) (mixLinear (fun i=>B i z) x.1):=by
  simp only [coll,ContinuousMap.coe_sum,Finset.sum_apply,testMap,ContinuousMap.coe_mk]

theorem coll_law {Z:Type*} [Fintype Z] (H:Flags S G) (src:Z→Fin H.count) (n:ℕ) {t:ℝ} (ht:0<t)
    (A:(z:Z)→Operator (Fin (H.dim (src z)))) (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z))))
    (ha:∀z,(A z).PosDef) (hb:∀i z,(B i z).PosDef) (u:Fin (n+1)→ℝ) (hu:∀i,0<u i) :
    (∑z,profile (A z) n (fun i=>B i z) t u)=
      ∫x,coll H src n ht A B ha hb x ∂(simplexLaw n (fun i=>t*u i):Measure (Simplex n)):=by
  letI (z:Z):Nonempty (Fin (H.dim (src z))):=⟨⟨0,H.dim_pos _⟩⟩
  let F (z:Z):=testMap n (ha z) (fun i=>B i z) (fun i=>hb i z) ht
  let μ:Measure (Simplex n):=simplexLaw n (fun i=>t*u i)
  have e (x:Simplex n):coll H src n ht A B ha hb x=∑z,F z x:=by rw [coll_eval];rfl
  simp only [e]
  change _=∫x,∑z,F z x ∂μ
  rw [integral_finset_sum Finset.univ (f:=fun z x=>F z x) (fun z _=>compact_integrable (F z) μ)]
  exact Finset.sum_congr rfl (fun z _=>profile_eq_law n (ha z) (fun i=>B i z) (fun i=>hb i z) ht u hu)

theorem simplexLaw_charges (n:ℕ) (p:Fin (n+1)→ℝ) (hp:∀i,0<p i) (i:Fin (n+1)) :
    ChargesAt (simplexLaw n p:Measure (Simplex n)) (vert n i) := by
  let C:Convex ℝ (stdSimplex ℝ (Fin (n+1))):=convex_stdSimplex ℝ (Fin (n+1))
  let M:=affineMix (E:=Fin (n+1)→ℝ) (S:=stdSimplex ℝ (Fin (n+1))) C
  have h0 (a y:Simplex n):M a (0,y)=y:=affineMix_zero C a y
  have h1 (a y:Simplex n):M a (1,y)=a:=affineMix_one C a y
  unfold simplexLaw
  exact dirLaw_charges (X:=Simplex n) M h0 h1 n p hp (vert n) i

theorem simplex_comparison (n:ℕ) (p:Fin (n+1)→ℝ) (hp:∀i,0<p i) (P Q:C(Simplex n,ℝ)) (le:∀x,Q x≤P x) :
    (∫x,Q x ∂(simplexLaw n p:Measure (Simplex n)))≤∫x,P x ∂(simplexLaw n p:Measure (Simplex n)) ∧
     ((∃i,Q (vert n i)<P (vert n i))→(∫x,Q x ∂(simplexLaw n p:Measure (Simplex n)))<∫x,P x ∂(simplexLaw n p:Measure (Simplex n))) := by
  let μ:Measure (Simplex n):=simplexLaw n p
  refine ⟨integral_mono (compact_integrable Q μ) (compact_integrable P μ) le,?_⟩
  rintro ⟨i,hi⟩
  exact strict_average_of_vertex (simplexLaw_charges n p hp i) P Q le hi

theorem dirichlet_dpi (H:Flags S G) (src:Z→Fin H.count) (dst:W→Fin H.count)
    {r:ℕ} (K:HKraus H src dst r) (hk:HTNI H src dst K) (n:ℕ)
    (A:(z:Z)→Operator (Fin (H.dim (src z)))) (B:Fin (n+1)→(z:Z)→Operator (Fin (H.dim (src z))))
    (C:(w:W)→Operator (Fin (H.dim (dst w)))) (D:Fin (n+1)→(w:W)→Operator (Fin (H.dim (dst w))))
    (hA:∀z,(A z).PosDef) (hB:∀i z,(B i z).PosDef) (hC:∀w,(C w).PosDef) (hD:∀i w,(D i w).PosDef)
    (mapA:HMaps H src dst K A C) (mapB:∀i,HMaps H src dst K (B i) (D i)) {t:ℝ} (ht:0<t)
    (u:Fin (n+1)→ℝ) (hu:∀i,0<u i) :
    (∑w,profile (C w) n (fun i=>D i w) t u)≤∑z,profile (A z) n (fun i=>B i z) t u ∧
    ((∃i,(∑w,moment t (C w) (D i w))<∑z,moment t (A z) (B i z)) →
      (∑w,profile (C w) n (fun i=>D i w) t u)<∑z,profile (A z) n (fun i=>B i z) t u) := by
  classical
  let P:=coll H src n ht A B hA hB
  let Q:=coll H dst n ht C D hC hD
  let μ:Measure (Simplex n):=simplexLaw n (fun i=>t*u i)
  have le (x:Simplex n):Q x≤P x:=by
    rw [show Q=coll H dst n ht C D hC hD from rfl,coll_eval,show P=coll H src n ht A B hA hB from rfl,coll_eval]
    exact (blocks_dpi H src dst K hk A _ C _ hA (fun z=>mix_pd n (fun i=>hB i z) x)
      hC (fun w=>mix_pd n (fun i=>hD i w) x) mapA (mixture_maps H src dst K n B D mapB x.1) ht).1
  have cmp:=simplex_comparison n (fun i=>t*u i) (fun i=>mul_pos ht (hu i)) P Q le
  have qo:=coll_law H dst n ht C D hC hD u hu
  have pi':=coll_law H src n ht A B hA hB u hu
  refine ⟨qo.le.trans (cmp.1.trans pi'.ge),?_⟩
  rintro ⟨i,hi⟩
  have hQ:=coll_eval H dst n ht C D hC hD (vert n i)
  have hP:=coll_eval H src n ht A B hA hB (vert n i)
  simp only [mix_vert] at hQ hP
  exact qo.trans_lt ((cmp.2 ⟨i,hQ.trans_lt (hi.trans_eq hP.symm)⟩).trans_eq pi'.symm)

#print axioms profile_eq_law
#print axioms dirichlet_dpi
end Release007.Analytic.Hockey