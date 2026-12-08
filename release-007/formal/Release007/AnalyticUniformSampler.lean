import Release007.AnalyticBankTransfer
/-! # The uniform finite positive sampler for the true heterogeneous quantum family
EVERY original flag uses the SAME finite grid and exactly normalized denominator.
Both the global sample budget and the cutoff parameter have the correct order
of quantifiers. The derivative guarantee is restricted only to physical tangents. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Chart
open Graded QuantumHinge
variable {I D G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D]
theorem sigmoid_vertex (d:Option D≃I) (j:Option D):
    (fun k=>logistic (vertex j (some k)))=encode d (Pi.single (d j) 1):=by
  funext k;unfold vertex encode
  by_cases eq:some k=j
  · rw [if_pos eq,eq,Pi.single_eq_same]
  · rw [if_neg eq,Pi.single_eq_of_ne (d.injective.ne eq)]

theorem exact_center_vertex {ι:Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (H:I→Mat ι)
    (hp:∀i,(H i).PosDef) (a:I):centerNorm H (Pi.single a 1)=1:=by
  have trp:0<(H a).trace.re:=(Complex.pos_iff.mp (hp a).trace_pos).1
  have E:logMass H (Pi.single a 1)=Real.log (H a).trace.re:=by
    unfold logMass;rw [Finset.sum_eq_single a]<;>simp_all [Pi.single_apply]
  rw [centerNorm,Center.moment,Center.optimizer_at_vertex H hp,traceCol,E,Real.exp_log trp,div_self trp.ne']

theorem uniform_exp {ε:ℝ} (h:0<ε) (M:ℝ):∃d:ℝ,0<d ∧ ∀a b:ℝ,|a|≤M→|b|≤M→|a-b|<d→|Real.exp a-Real.exp b|<ε:=by
  have c:UniformContinuousOn Real.exp (Icc (-M) M):=isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  obtain ⟨d,hd,hD⟩:=Metric.uniformContinuousOn_iff.1 c ε h
  exact ⟨d,hd,fun a b ha hb hg=>by simpa only [Real.dist_eq] using hD a (abs_le.1 ha) b (abs_le.1 hb) (by simpa only [Real.dist_eq] using hg)⟩

/-- True normalized quantum moment and its central analytic germ pulled back to the actual flags. -/
def flagRatio {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G) (δ:ℝ) (c:Fin H.count) :=
  normalized e (fun i=>H.block i c) δ
def flagGerm (H:Flags I G) (c:Fin H.count):=centerNorm (fun i=>H.block i c)

def Approximates {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G) (δ B tol:ℝ) (Z:SampleBank I (Fin H.count)):Prop:=
  (∀α∈cutoff I B,∀c,|Z.ratio c α-flagRatio e H δ c α|<tol) ∧
  (∀α∈safeRegion I δ B,∀c,∀v:I→ℝ,(∑i,v i)=0 →
    |fderiv ℝ (Z.ratio c) α v-fderiv ℝ (flagGerm H c) α v|≤tol*(∑i,|v i|))

theorem uniform_physical_sampler {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G):
    ∃J:ℝ,0<J ∧ ∀δ:ℝ,0<δ→δ≤1→∀B:ℝ,0≤B→∀tol:ℝ,0<tol→
      ∃Z:SampleBank I (Fin H.count),Z.small ∧ (∀c f,Z.sample c f≤Real.exp (J*(1+B))) ∧ Approximates e H δ B tol Z :=by
  classical
  let D:Type:={j:I//j≠e 0}
  let d:Option D≃I:=Equiv.optionSubtypeNe (e 0)
  let A(c:Fin H.count) (i:I):=H.block i c
  letI (c:Fin H.count):Nonempty (Fin (H.dim c)):=⟨⟨0,H.dim_pos c⟩⟩
  choose J j0 Jprop using fun c:Fin H.count=>physical_smooth_profile e d (A c) (fun i=>H.faithful i c)
  let M:=1+∑c,J c
  have mpos:0<M:=by dsimp [M];linarith [Finset.sum_nonneg (s:=Finset.univ) (f:=J) (fun c _=>(j0 c).le)]
  have mmax c:J c≤M:=by
    have z:=Finset.single_le_sum (f:=J) (fun i _=>(j0 i).le) (Finset.mem_univ c);dsimp [M];linarith
  refine ⟨M,mpos,?_⟩
  intro δ hd hδ B hB tol htol
  obtain ⟨r,hr,rp⟩:=uniform_exp (half_pos htol) (M*(1+B)+1)
  let η:=min (r/2) (1/2:ℝ)
  have hη:0<η:=lt_min (half_pos hr) (by norm_num)
  have hη1:η≤1:= (min_le_right _ _).trans (by norm_num)
  have hηr:η<r:= (min_le_left _ _).trans_lt (half_lt_self hr)
  choose q sm pos cap appr N op near exactN using fun c=>Jprop c δ hd hδ B hB η hη hη1
  let F c:=restriction (q c) (sm c).continuous
  have hp c (x:Cube D):0<F c x:=pos c _
  have hv c (j:Option D):q c (fun k=>logistic (vertex j (some k)))=1:=by
    rw [sigmoid_vertex d j]
    have hs:(∑i,(Pi.single (d j) 1:I→ℝ) i)=1:=by simp
    have hn:encode d (Pi.single (d j) 1)∈N c:=near c (mem_image_of_mem _ (protected_vertex _ hd.le))
    rw [exactN c _ hn,decode_encode d hs,exact_center_vertex (A c) (fun i=>H.faithful i c)]
  have hv':∀c (j:Option D),F c (fun k=>logisticUnit (vertex j (some k)))=1:=hv
  have hq c (x:Cube D):0<q c (realCube x):=pos c _
  let W:=1+2*B
  have hw:0≤W:=by dsimp [W];linarith
  have L1:∀ᶠ n:ℕ in atTop,(physicalBank d (n+1) F hp).small:=(tendsto_add_atTop_nat 1).eventually (bank_small d F hp hv')
  have L2:=(tendsto_add_atTop_nat 1).eventually (bank_value d F hp hv' hw (half_pos htol))
  have L3:=axes_to_tangents q sm hq hv W tol hw htol
  obtain ⟨k,k1,k2,k3⟩:=(L1.and (L2.and L3)).exists
  let Z:=physicalBank d (k+1) F hp
  have cmax c y:|Real.log (q c y)|≤M*(1+B):=(cap c y).trans (mul_le_mul_of_nonneg_right (mmax c) (by linarith))
  have close c α (hα:α∈cutoff I B):|q c (encode d α)-flagRatio e H δ c α|<tol/2:=by
    have pa:=appr c α hα
    have pg:0<flagRatio e H δ c α:=by
      obtain ⟨J,_,cap⟩:=mixed_log_bound e (A c) (fun i=>H.faithful i c)
      exact (cap δ hd hδ B hB α hα).1
    have b:|Real.log (flagRatio e H δ c α)|≤M*(1+B)+1:=by
      have w:=abs_sub_le (Real.log (flagRatio e H δ c α)) (Real.log (q c (encode d α))) 0
      simp only [sub_zero] at w
      change |Real.log (q c (encode d α))-Real.log (flagRatio e H δ c α)|<η at pa
      rw [abs_sub_comm] at pa;linarith [cmax c (encode d α)]
    have R:=rp (Real.log (q c (encode d α))) (Real.log (flagRatio e H δ c α))
      (by linarith [cmax c (encode d α)]) b (pa.trans hηr)
    simpa only [Real.exp_log (pos c _),Real.exp_log pg] using R
  refine ⟨Z,k1,?_,?_,?_⟩
  · intro c f
    change q c (realCube (nodes (k+1) f))≤_
    rw [←Real.exp_log (pos c (realCube (nodes (k+1) f)))]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (cmax c _))
  · intro α hα c
    have hb:=k2 c α (cutoff_sum hα) (cutoff_size hB hα)
    change |Z.ratio c α-q c (encode d α)|<tol/2 at hb
    exact (abs_sub_le _ (q c (encode d α)) _).trans_lt (by linarith [close c α hα])
  · intro α hα c v hz
    have hs:=cutoff_sum hα.1
    have b:(∑i,|affine (free d α) i|)≤W:=by rw [affine_free d hs];exact (d.sum_comp (fun i=>|α i|)).le.trans (cutoff_size hB hα.1)
    have ht:=k3 c (free d α) b (free d v)
    rw [show fderiv ℝ (Z.ratio c) α v=_ from grid_ratio_tangent d _ F hp c hs hz,
      show fderiv ℝ (flagGerm H c) α v=_ from center_goal_tangent d (A c) (q c) (sm c) (op c) (exactN c) hs hz (near c (mem_image_of_mem _ hα))]
    exact ht.trans (by rw [mul_comm tol];exact mul_le_mul_of_nonneg_right (free_sumabs d v) htol.le)

#print axioms uniform_physical_sampler
end Release007.Analytic.Chart