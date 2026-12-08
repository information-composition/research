import Release007.AnalyticMixedBounds
import Release007.AnalyticLogisticChart
/-! # Smooth positive samples for the genuine raw physical all-orders profile
One global log bound is linear in the cutoff B. The safeRegion compact set
includes the entire central simplex and a fixed subset of each exterior
vertex collar, independent of the requested smooth approximation tolerance. -/
noncomputable section
set_option maxHeartbeats 1200000
open Filter Set Matrix
open scoped Topology BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Chart
open QuantumHinge Hockey
variable {I D ι:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] [Nonempty ι]
def safeRegion (I:Type) [Fintype I] [DecidableEq I] (δ B:ℝ):Set (I→ℝ):=
  cutoff I B ∩ {x|∀i,x i≤1+δ/2}
theorem compact_protected (δ B:ℝ):IsCompact (safeRegion I δ B):=by
  let S:=⋂i:I,{x:I→ℝ|x i≤1+δ/2}
  have eq:{x:I→ℝ|∀i,x i≤1+δ/2}=S:=by ext x;simp [S]
  rw [safeRegion,eq]
  exact (compact_cutoff B).inter_right (isClosed_iInter (fun i=>isClosed_le (continuous_apply i) continuous_const))
theorem protected_vertex (i:I) {δ B:ℝ} (hd:0≤δ):Pi.single i (1:ℝ)∈safeRegion I δ B:=by
  refine ⟨Or.inl (single_mem_stdSimplex _ i),?_⟩
  intro k;by_cases hk:k=i <;> simp [hk,Pi.single_apply] <;> linarith

def centerNorm (H:I→Mat ι) (x:I→ℝ):=Center.moment H x/traceCol H x
theorem centerNorm_pos (H:I→Mat ι) (x:I→ℝ):0<centerNorm H x:=div_pos (center_pos _ _) (traceCol_pos _ _)
theorem centerNorm_smooth (H:I→Mat ι):ContDiff ℝ (⊤:ℕ∞) (centerNorm H):=by
  have HZ:ContDiff ℝ (⊤:ℕ∞) (Center.moment H):=contDiff_iff_contDiffAt.mpr (fun x=>(Center.moment_analytic H x).contDiffAt)
  have HR:ContDiff ℝ (⊤:ℕ∞) (traceCol H):=by unfold traceCol logMass;fun_prop
  exact HZ.div HR (fun x=>(traceCol_pos _ _).ne')

def germ (d:Option D≃I) (δ:ℝ):Set (D→ℝ):=boxOpen D ∩ {y|∀i,decode d y i<1+δ}
theorem open_germ (d:Option D≃I) (δ:ℝ):IsOpen (germ d δ):=by
  let V:=⋂i:I,{x:I→ℝ | x i<1+δ}
  have hv:IsOpen V:=isOpen_iInter_of_finite (fun i=>isOpen_lt (continuous_apply i) continuous_const)
  have eq:germ d δ=boxOpen D ∩ decode d ⁻¹' V:=by ext y;simp [germ,V]
  rw [eq]
  exact (show ContinuousOn (decode d) (boxOpen D) from fun y hy=>(decode_smooth d hy).continuousAt.continuousWithinAt).isOpen_inter_preimage box_open hv

theorem physical_smooth_profile {n:ℕ} (e:Fin (n+1)≃I) (d:Option D≃I) (H:I→Mat ι) (hp:∀i,(H i).PosDef):
    ∃J:ℝ,0<J ∧ ∀δ:ℝ,0<δ→δ≤1→∀B:ℝ,0≤B→∀η:ℝ,0<η→η≤1→
      ∃q:(D→ℝ)→ℝ,ContDiff ℝ (⊤:ℕ∞) q ∧ (∀y,0<q y) ∧ (∀y,|Real.log (q y)|≤J*(1+B)) ∧
        (∀x∈cutoff I B,|Real.log (q (encode d x))-Real.log (normalized e H δ x)|<η) ∧
        ∃N:Set (D→ℝ),IsOpen N ∧ encode d '' safeRegion I δ B⊆N ∧
          ∀y∈N,q y=centerNorm H (decode d y):=by
  obtain ⟨J,j0,budget⟩:=mixed_log_bound e H hp
  refine ⟨J+2,by linarith,?_⟩
  intro δ hd hδ B hB η he hη
  let Y:=encode d '' cutoff I B
  let V:=encode d '' safeRegion I δ B
  let U:=germ d δ
  let f(y:D→ℝ):=Real.log (normalized e H δ (decode d y))
  have ky:IsCompact Y:=(compact_cutoff B).image (encode_cont d)
  have kv:IsCompact V:=(compact_protected δ B).image (encode_cont d)
  have vy:V⊆Y:=image_mono inter_subset_left
  have vu:V⊆U:=by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨encode_inside _ _,?_⟩
    change ∀i,decode d (encode d x) i<1+δ
    rw [decode_encode d (cutoff_sum hx.1)]
    exact fun i=>lt_of_le_of_lt (hx.2 i) (by linarith)
  have fY:ContinuousOn f Y:=by
    rintro y ⟨x,hx,rfl⟩
    have hd':=decode_encode d (cutoff_sum hx)
    have cn:=normalized_contAt e H hp hd (cutoff_sum hx)
    have cd:ContinuousAt (decode d) (encode d x):=(decode_smooth d (encode_inside _ x)).continuousAt
    have cc:ContinuousAt (fun y=>normalized e H δ (decode d y)) (encode d x):=by
      apply ContinuousAt.comp' _ cd;simpa only [hd'] using cn
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuousAt_log (by simpa only [hd'] using (budget δ hd hδ B hB x hx).1.ne')).tendsto.comp cc.tendsto
  have fg (y:D→ℝ) (hy:y∈U):f y=Real.log (centerNorm H (decode d y)):=by
    unfold f normalized centerNorm
    rw [mixed_center e H hd _ (fun i=>(hy.2 i).le)]
  have fU:ContDiffOn ℝ (⊤:ℕ∞) f U:=by
    have C:ContDiffOn ℝ (⊤:ℕ∞) (fun y=>Real.log (centerNorm H (decode d y))) U:=by
      intro y hy
      exact (((centerNorm_smooth H).contDiffAt.comp y (decode_smooth d hy.1)).log (centerNorm_pos H (decode d y)).ne').contDiffWithinAt
    exact C.congr fg
  have X:∀y∈Y,|f y|≤J*(1+B):=by
    rintro _ ⟨x,hx,rfl⟩; dsimp [f];rw [decode_encode d (cutoff_sum hx)]
    exact (budget δ hd hδ B hB x hx).2
  obtain ⟨q,sm,p,cap,cl,N,op,vin,eq⟩:=smooth_positive_extension ky.isClosed kv vy (open_germ d δ) vu f fY fU (J*(1+B)) (by positivity) X η he
  refine ⟨q,sm,p,fun y=>(cap y).trans (by nlinarith),?_,N∩U,op.inter (open_germ d δ),subset_inter vin vu,?_⟩
  · intro x hx
    have v:=cl _ (mem_image_of_mem (encode d) hx)
    simpa only [f,decode_encode d (cutoff_sum hx)] using v
  · intro y hy
    have E:(Real.log (q y))=Real.log (centerNorm H (decode d y)):=(eq hy.1).trans (fg _ hy.2)
    exact Real.log_injOn_pos (p y) (centerNorm_pos _ _) E

#print axioms physical_smooth_profile
end Release007.Analytic.Chart