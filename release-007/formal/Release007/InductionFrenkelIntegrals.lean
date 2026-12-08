import Release007.InductionFrenkelBorel
import Release007.InductionFrenkelMixture

/-! The two orders of scalar layer integration: fixed shift yields the
noncommuting relative spectrum; fixed physical threshold yields exactly
the positive trace of the *original* Hermitian pencil. -/
noncomputable section
namespace Release007.Induction.Frenkel
open Set MeasureTheory Relative Analytic.QuantumHinge
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 900000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def wf (t:ℝ):ℝ:=if 1<t then forwardWeight t else 0
def wr (t:ℝ):ℝ:=if 1<t then reverseWeight t else 0
theorem wf_nn (t:ℝ):0≤wf t:=by
  unfold wf;split_ifs with ht;exact sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le);exact le_rfl
theorem wr_nn (t:ℝ):0≤wr t:=by
  unfold wr;split_ifs with ht;exact div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le)) (le_trans zero_le_one ht.le);exact le_rfl

theorem w_measurable:Measurable wf ∧ Measurable wr:=by
  have f:Measurable forwardWeight:=measurable_const.sub measurable_id.inv
  have g:Measurable reverseWeight:=f.div measurable_id
  exact ⟨f.ite (measurableSet_lt measurable_const measurable_id) measurable_const,
    g.ite (measurableSet_lt measurable_const measurable_id) measurable_const⟩

def sig (w:ℝ→ℝ) (ha:A.IsHermitian) (hb:B.IsHermitian) (x:ℝ×ℝ):ℝ:=
  w x.2*cutLevel (fun t=>(pencil_hermitian ha hb t).eigenvalues) x

def density (ha:A.IsHermitian) (hb:B.IsHermitian) (x:ℝ×ℝ):ℝ:=sig wf ha hb x+sig wr hb ha x

theorem density_nn (ha:A.IsHermitian) (hb:B.IsHermitian) (x:ℝ×ℝ):0≤density ha hb x:=
  add_nonneg (mul_nonneg (wf_nn _) (cut_nn _ _)) (mul_nonneg (wr_nn _) (cut_nn _ _))
theorem density_measurable (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian):Measurable (density ha hb):=by
  have h:=cuts_measurable a b ha hb
  exact ((w_measurable.1.comp measurable_snd).mul h.1).add ((w_measurable.2.comp measurable_snd).mul h.2)

theorem atom_expansion (v:D→ℝ) (t:ℝ):wf t*angles v t+wr t*angles (fun i=>(v i)⁻¹) t=∑i,atomKernel (v i) t:=by
  classical
  simp only [angles,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  by_cases ht:1<t
  · by_cases hv:t<v i <;> by_cases hh:t<(v i)⁻¹ <;> simp [wf,wr,atomKernel,cutoff,Set.mem_Ioo,ht,hv,hh]
  · simp [wf,wr,atomKernel,cutoff,Set.mem_Ioo,ht]

theorem density_shift (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) {r:ℝ} (hr:0<r)
    (d:Spec (delta A b r)) (t:ℝ):density ha hb (r,t)=∑i,atomKernel (d.val i) t:=by
  rw [←atom_expansion]
  by_cases ht:1<t
  · simp only [density,sig,cutLevel,if_pos (show 0<r∧1<t from ⟨hr,ht⟩),
      fwd_read a b ha hb hr.le d,rev_read a b ha hb hr.le d]
  · simp [density,sig,wf,wr,ht]

theorem shift_marginal (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) (r:ℝ):
    Integrable (fun t=>density ha hb (r,t)) ∧ (∫t,density ha hb (r,t))=(Ioi 0).indicator (shiftMix a b) r:=by
  classical
  by_cases hr:0<r
  · let d:=Relative.canonical _ (delta_pos a b hr.le)
    have e:=funext (density_shift a b ha hb hr d)
    rw [e,Set.indicator_of_mem (show r∈Ioi 0 from hr)]
    have hin(i:D):Integrable (atomKernel (d.val i)):=(atom_integral (d.pos i)).1
    refine ⟨integrable_finset_sum _ (fun i _=>hin i),?_⟩
    rw [integral_finset_sum _ (fun i _=>hin i)]
    simpa only [(atom_integral (d.pos _)).2] using kernel_mixture a b hr.le d
  · have zz:(fun t=>density ha hb (r,t))=0:=by funext t;simp [density,sig,cutLevel,hr]
    rw [zz,Set.indicator_of_notMem (show r∉Ioi 0 from hr)];exact ⟨integrable_zero _ _ _,by simp⟩

theorem scalar_layer (p t:ℝ) (ht:1<t):
    Integrable (fun r=>if 0<r∧(t-1)*r<p then (1:ℝ) else 0) ∧
    (∫r:ℝ,if 0<r∧(t-1)*r<p then (1:ℝ) else 0)=max p 0/(t-1):=by
  let f:ℝ→ℝ:=(Ioo 0 (p/(t-1))).indicator (fun _=>1)
  have e:(fun r:ℝ=>if 0<r∧(t-1)*r<p then (1:ℝ) else 0)=f:=by
    funext r;have h:(t-1)*r<p↔r<p/(t-1):=by rw [lt_div_iff₀ (sub_pos.mpr ht),mul_comm]
    by_cases a:0<r <;> by_cases b:r<p/(t-1) <;> simp [f,h,a,b,Set.mem_Ioo]
  rw [e]
  have hI:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioo (0:ℝ) (p/(t-1))):=by
    exact integrableOn_const (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).2 hI,?_⟩
  dsimp only [f];rw [integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo]
  simp only [sub_zero,smul_eq_mul,mul_one];rw [←max_div_div_right (sub_nonneg.mpr ht.le),zero_div]

theorem phy_marginal (w:ℝ→ℝ) (ha:A.IsHermitian) (hb:B.IsHermitian) (t:ℝ):
    Integrable (fun r=>sig w ha hb (r,t)) ∧
    (∫r,sig w ha hb (r,t))=(Ioi 1).indicator (fun t=> w t*hingeProfile ha hb t/(t-1)) t:=by
  classical
  by_cases ht:1<t
  · let p: D→ℝ:=(pencil_hermitian ha hb t).eigenvalues
    have e:(fun r=>sig w ha hb (r,t))=(fun r=>w t*∑i,if 0<r∧(t-1)*r<p i then (1:ℝ) else 0):=by
      funext r;by_cases hr:0<r <;> simp [sig,cutLevel,ht,hr,level,p]
    rw [e,Set.indicator_of_mem (show t∈Ioi 1 from ht)]
    have hin(i:D):= (scalar_layer (p i) t ht).1
    refine ⟨(integrable_finset_sum _ (fun i _=>hin i)).const_mul _,?_⟩
    rw [integral_const_mul,integral_finset_sum _ (fun i _=>hin i)]
    simp only [(scalar_layer (p _) t ht).2,←Finset.sum_div,hingeProfile,positiveTrace,p]
    ring
  · have zz:(fun r=>sig w ha hb (r,t))=0:=by funext r;simp [sig,cutLevel,ht]
    rw [zz,Set.indicator_of_notMem (show t∉Ioi 1 from ht)];exact ⟨integrable_zero _ _ _,by simp⟩

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.shift_marginal
#print axioms Release007.Induction.Frenkel.phy_marginal