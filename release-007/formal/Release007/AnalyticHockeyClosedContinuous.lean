import Release007.AnalyticHockeyFaces
/-! # Physical positive-order profile continuous across every zero-weight face.
Joint continuity in order and simplex direction, including moving test
functions; no insistence that the set of active indices stays fixed. -/
noncomputable section
set_option maxHeartbeats 1050000
open Matrix Set Filter MeasureTheory
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Hockey
open QuantumHinge
attribute [local irreducible] moment curve mellin profile closedProfile
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
theorem joint_test (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I) (hb:∀i,(B i).PosDef) :
    Continuous (fun z:(Ioi (0:ℝ))×Simplex n=>moment z.1.1 A (mixLinear B z.2.1)):=by
  letI:CompactSpace (hull B):=isCompact_iff_compactSpace.mp ((finite_range B).isCompact_convexHull)
  letI:Nonempty (hull B):=⟨⟨B 0,subset_convexHull ℝ _ (mem_range_self 0)⟩⟩
  have pos (b:hull B):(b:Mat I).PosDef:=convexHull_min (show range B⊆{b:Mat I|b.PosDef} from by
    rintro _ ⟨i,rfl⟩;exact hb i) (matrix_pd_convex (I:=I)) b.2
  obtain ⟨R,hR,ord⟩:=uniform_sandwich_order pos ha
  apply continuous_iff_continuousAt.2
  intro z
  have T:Continuous (fun y:Ioi (0:ℝ)×Simplex n=>y.1.1):=continuous_subtype_val.comp continuous_fst
  have MB:Continuous (fun y:Ioi (0:ℝ)×Simplex n=>mixLinear B y.2.1):=
    continuous_subtype_val.comp ((pullHull_cont n B).comp continuous_snd)
  exact moment_tendsto_bounded (fun _=>ha) (fun y=>mix_pd n hb y.2) ha (mix_pd n hb z.2)
    tendsto_const_nhds MB.continuousAt.tendsto T.continuousAt.tendsto z.1.2 (by linarith : 0<R)
    ((Complex.pos_iff.mp ha.trace_pos).1.le) (fun y=>(ord (pullHull n B y.2)).1) (fun _=>le_rfl)

theorem integral_moving {X L:Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {l:Filter L} (f:L→C(X,ℝ)) (g:C(X,ℝ)) (μ:L→ProbabilityMeasure X) (ν:ProbabilityMeasure X)
    (hf:Tendsto f l (𝓝 g)) (hm:Tendsto μ l (𝓝 ν)) :
    Tendsto (fun j=>∫x,f j x ∂(μ j:Measure X)) l (𝓝 (∫x,g x ∂(ν:Measure X))) := by
  have hg:=(ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp hm
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε he
  filter_upwards [hf (ε/2) (half_pos he),hg (ε/2) (half_pos he)] with j hj hc
  rw [dist_eq_norm] at hj
  rw [Real.dist_eq] at hc ⊢
  simp only [Function.comp_apply] at hc
  exact (abs_sub_le _ (∫x,g x ∂(μ j:Measure X)) _).trans_lt (by linarith [integral_uniform_bound (μ j:Measure X) (f j) g])

theorem closed_tendsto {J:Type*} {l:Filter J} (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I)
    (hb:∀i,(B i).PosDef) (r:J→ℝ) {t:ℝ} (hr:∀z,0<r z) (ht:0<t) (Tr:Tendsto r l (𝓝 t))
    (v:J→Fin (n+1)→ℝ) (u:Fin (n+1)→ℝ) (hv:∀z i,0≤v z i) (hu:∀i,0≤u i)
    (hs:0<∑i,u i) (Tv:∀i,Tendsto (fun j=>v j i) l (𝓝 (u i))) :
    Tendsto (fun j=>closedProfile A n B (r j) (v j)) l (𝓝 (closedProfile A n B t u)) :=by
  let C:Convex ℝ (stdSimplex ℝ (Fin (n+1))):=convex_stdSimplex ℝ (Fin (n+1))
  let M:=affineMix (E:=Fin (n+1)→ℝ) (S:=stdSimplex ℝ (Fin (n+1))) C
  have h1 (a y:Simplex n):M a (1,y)=a:=affineMix_one C a y
  have hmu:=dirLaw_tendsto M h1 n (fun j i=>r j*v j i) (fun i=>t*u i)
    (fun j i=>mul_nonneg (hr j).le (hv j i)) (fun i=>mul_nonneg ht.le (hu i))
    (by rw [←Finset.mul_sum];exact mul_pos ht hs) (fun i=>Tr.mul (Tv i)) (vert n)
  let F:C((Ioi (0:ℝ))×Simplex n,ℝ):=⟨_,joint_test n ha B hb⟩
  let rr (j:J):Ioi (0:ℝ):=⟨r j,hr j⟩
  let t₀:Ioi (0:ℝ):=⟨t,ht⟩
  have Trr:Tendsto rr l (𝓝 t₀):=tendsto_subtype_rng.2 Tr
  unfold closedProfile
  exact integral_moving (fun j=>F.curry (rr j)) (F.curry t₀) _ _ (F.curry.continuous.continuousAt.tendsto.comp Trr) hmu

/-- One normalized simplex, permitting any set of vanishing competitors. -/
theorem closed_continuous (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I) (hb:∀i,(B i).PosDef) :
    Continuous (fun z:Ioi (0:ℝ)×Simplex n=>closedProfile A n B z.1.1 z.2.1) := by
  apply continuous_iff_continuousAt.2;intro z
  exact closed_tendsto n ha B hb (fun j:Ioi (0:ℝ)×Simplex n=>j.1.1) (fun j=>j.1.2) z.1.2
    ((continuous_subtype_val.comp continuous_fst).continuousAt.tendsto) (fun j=>j.2.1) z.2.1
    (fun j i=>j.2.2.1 i) z.2.2.1 (by rw [z.2.2.2];norm_num)
    (fun i=>((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto)

#print axioms joint_test
#print axioms closed_continuous
end Release007.Analytic.Hockey