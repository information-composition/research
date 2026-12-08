import Release007.AnalyticHockeyClosedScale
import Release007.HarmonicExteriorCharts
/-! # An explicit common ambient profile on the union of all comparison cones.
No ordering of active coordinates is chosen. Affine simplex and exterior rays
meet in a true analytic Gibbs collar; between collars one scalar cutoff is
shared by every flag and physical sector. -/
noncomputable section
set_option maxHeartbeats 800000
open Filter Set Matrix
open scoped Topology BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Chart
open Hockey QuantumHinge Harmonic
variable {I ι:Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
def negSum (x:I→ℝ):=∑j,max 0 (-x j)
def negDir (x:I→ℝ) (j:I):=max 0 (-x j)/negSum x
def blendGate (δ t:ℝ):=max 0 (min 1 ((t-δ)/δ))
theorem gate_range (δ t:ℝ):0≤blendGate δ t ∧ blendGate δ t≤1:=⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem gate_zero {δ t:ℝ} (hδ:0<δ) (h:t≤δ):blendGate δ t=0:=by
  apply max_eq_left;exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ.le)
theorem gate_one {δ t:ℝ} (hδ:0<δ) (h:2*δ≤t):blendGate δ t=1:=by
  unfold blendGate;rw [min_eq_left ((le_div_iff₀ hδ).2 (by linarith))];norm_num
theorem negSum_nonneg (x:I→ℝ):0≤negSum x:=Finset.sum_nonneg (fun j _=>le_max_left _ _)
theorem negDir_nonneg (x:I→ℝ) (i:I):0≤negDir x i:=div_nonneg (le_max_left _ _) (negSum_nonneg _)
theorem negDir_sum {x:I→ℝ} (h:0<negSum x):∑j,negDir x j=1:=by
  simp only [negDir,←Finset.sum_div];exact div_self h.ne'
theorem negSum_cont:Continuous (negSum (I:=I)):=by unfold negSum;fun_prop
theorem negDir_contAt {x:I→ℝ} (h:0<negSum x) (i:I):ContinuousAt (fun y=>negDir y i) x:=by
  exact (continuous_const.max (continuous_apply i).neg).continuousAt.div negSum_cont.continuousAt h.ne'
theorem negSum_of_one_lt {x:I→ℝ} (hs:∑j,x j=1) (i:I) (h:1<x i):0<negSum x:=by
  by_contra! hn
  have H (j:I):max 0 (-x j)≤0:=(Finset.single_le_sum (f:=fun k=>max 0 (-x k)) (fun k _=>le_max_left _ _) (Finset.mem_univ j)).trans hn
  have X (j:I):0≤x j:=by linarith [(le_max_right (0:ℝ) (-x j)).trans (H j)]
  have q: x i≤∑j,x j:=Finset.single_le_sum (fun j _=>X j) (Finset.mem_univ i)
  linarith

def mixed {n:ℕ} (e:Fin (n+1)≃I) (H:I→QuantumHinge.Mat ι) (δ:ℝ) (x:I→ℝ):=
  let Z:=Center.moment H x
  Z+∑i,blendGate δ (x i-1)*(closedProfile (H i) n (H ∘ e) (max (δ/2) (x i-1)) (negDir x ∘ e)-Z)

theorem mixed_center {n:ℕ} (e:Fin (n+1)≃I) (H:I→QuantumHinge.Mat ι) {δ:ℝ} (hδ:0<δ) (x:I→ℝ)
    (hx:∀j,x j≤1+δ):mixed e H δ x=Center.moment H x:=by
  have g (j:I):blendGate δ (x j-1)=0:=gate_zero hδ (by linarith [hx j])
  simp only [mixed,g,zero_mul,Finset.sum_const_zero,add_zero]

theorem mixed_center_germ {n:ℕ} (e:Fin (n+1)≃I) (H:I→QuantumHinge.Mat ι) {δ:ℝ} (hδ:0<δ) (x:I→ℝ)
    (hx:∀j,x j<1+δ): mixed e H δ =ᶠ[𝓝 x] Center.moment H:=by
  have hn:∀ᶠ y in 𝓝 x,∀j:I,y j<1+δ:=Filter.eventually_all.2 (fun j=>(continuous_apply j).continuousAt.eventually_lt continuousAt_const (hx j))
  filter_upwards [hn] with y hy
  exact mixed_center e H hδ y (fun j=>(hy j).le)

def out (D:ExteriorData I) (t:ℝ) (j:I):=(1+t)*(Pi.single D.apex 1:I→ℝ) j-t*D.w j
theorem out_apex (D:ExteriorData I) (t:ℝ):out D t D.apex=1+t:=by simp [out,D.zero_apex]
theorem out_other (D:ExteriorData I) (t:ℝ) {j:I} (hj:j≠D.apex):out D t j= -(t*D.w j):=by simp [out,Pi.single_eq_of_ne hj]
theorem out_neg_part (D:ExteriorData I) {t:ℝ} (ht:0≤t) (j:I):max 0 (-out D t j)=t*D.w j:=by
  by_cases h:j=D.apex
  · subst j;rw [out_apex,D.zero_apex,mul_zero,max_eq_left (by linarith)]
  · rw [out_other D t h,neg_neg,max_eq_right (mul_nonneg ht (D.nonneg _))]
theorem out_negSum (D:ExteriorData I) {t:ℝ} (ht:0≤t):negSum (out D t)=t:=by
  simp only [negSum,out_neg_part D ht,←Finset.mul_sum,D.sum_one,mul_one]
theorem out_negDir (D:ExteriorData I) {t:ℝ} (ht:0<t):negDir (out D t)=D.w:=by
  funext j;rw [negDir,out_neg_part D ht.le,out_negSum D ht.le,mul_div_cancel_left₀ _ ht.ne']

theorem mixed_out {n:ℕ} (e:Fin (n+1)≃I) (H:I→QuantumHinge.Mat ι) {δ:ℝ} (hδ:0<δ)
    (D:ExteriorData I) {t:ℝ} (ht:0<t):
    mixed e H δ (out D t)=(1-blendGate δ t)*Center.moment H (out D t)+
      blendGate δ t*closedProfile (H D.apex) n (H ∘ e) t (D.w ∘ e):=by
  classical
  simp only [mixed,out_negDir D ht]
  rw [Finset.sum_eq_single D.apex]
  · rw [out_apex];simp only [add_sub_cancel_left]
    by_cases h:t≤δ
    · rw [gate_zero hδ h];ring
    · rw [max_eq_right (by linarith : δ/2≤t)];ring
  · intro j _ hj
    rw [out_other D t hj,gate_zero hδ (by linarith [mul_nonneg ht.le (D.nonneg j)]),zero_mul]
  · simp

theorem mixed_contAt [Nonempty ι] {n:ℕ} (e:Fin (n+1)≃I) (H:I→QuantumHinge.Mat ι) (hp:∀i,(H i).PosDef)
    {δ:ℝ} (hδ:0<δ) {x:I→ℝ} (hs:∑j,x j=1):ContinuousAt (mixed e H δ) x:=by
  have Z:ContinuousAt (Center.moment H) x:=(Center.moment_analytic H x).continuousAt
  have dirA (i:I) (h:1<x i):ContinuousAt (fun y=>closedProfile (H i) n (H ∘ e) (max (δ/2) (y i-1)) (negDir y ∘ e)) x:=by
    have sp:=negSum_of_one_lt hs i h
    have T:Continuous (fun y:I→ℝ=>max (δ/2) (y i-1)):=by fun_prop
    exact closed_tendsto n (hp i) (H ∘ e) (fun k=>hp (e k)) _
      (fun y=>(half_pos hδ).trans_le (le_max_left _ _)) ((half_pos hδ).trans_le (le_max_left _ _))
      T.continuousAt.tendsto (fun y=>negDir y ∘ e) (negDir x ∘ e) (fun y k=>negDir_nonneg _ _)
      (fun k=>negDir_nonneg _ _) (by simp only [Function.comp_apply];rw [e.sum_comp,negDir_sum sp];norm_num)
      (fun k=>(negDir_contAt sp (e k)).tendsto)
  apply Z.add
  apply tendsto_finset_sum
  intro i _
  have gc:Continuous (fun y:I→ℝ=>blendGate δ (y i-1)):=by unfold blendGate;fun_prop
  by_cases hi:1<x i
  · exact gc.continuousAt.mul ((dirA i hi).sub Z)
  · apply (continuousAt_const (y:= (0:ℝ))).congr_of_eventuallyEq
    have hz:∀ᶠ y in 𝓝 x,y i-1<δ:=((continuous_apply i).sub continuous_const).continuousAt.eventually_lt continuousAt_const (by linarith [le_of_not_gt hi] : x i-1<δ)
    filter_upwards [hz] with y hy
    simp [gate_zero hδ hy.le]

#print axioms mixed_center_germ
#print axioms mixed_out
#print axioms mixed_contAt
end Release007.Analytic.Chart