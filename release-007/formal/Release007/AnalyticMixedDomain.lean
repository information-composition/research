import Release007.AnalyticMixedChart
/-! # Compact truncated comparison cones and scalar ratio envelopes -/
noncomputable section
set_option maxHeartbeats 900000
open Set Filter
open scoped Topology BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Chart
open QuantumHinge Hockey Harmonic
variable {I ι:Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
def cutoff (I:Type) [Fintype I] [DecidableEq I] (B:ℝ):Set (I→ℝ):=
  stdSimplex ℝ I ∪ {x|∃D:ExteriorData I,∃t∈Icc 0 B,out D t=x}
def Xmap (a:I) (z:ℝ×(I→ℝ)) (j:I):=(1+z.1)*(Pi.single a 1:I→ℝ) j-z.1*z.2 j
theorem compact_cutoff (B:ℝ):IsCompact (cutoff I B):=by
  have h (a:I):IsCompact (Xmap a '' (Icc 0 B ×ˢ (stdSimplex ℝ I ∩ {w|w a=0}))):=by
    apply IsCompact.image
    · exact isCompact_Icc.prod ((isCompact_stdSimplex I).inter_right (isClosed_eq (continuous_apply a) continuous_const))
    · unfold Xmap;fun_prop
  have eq:{x:I→ℝ|∃D:ExteriorData I,∃t∈Icc 0 B,out D t=x}=
      ⋃a:I,Xmap a '' (Icc 0 B ×ˢ (stdSimplex ℝ I ∩ {w|w a=0})):=by
    ext x;constructor
    · rintro ⟨D,t,ht,rfl⟩
      exact mem_iUnion.2 ⟨D.apex,⟨(t,D.w),⟨ht,⟨D.nonneg,D.sum_one⟩,D.zero_apex⟩,rfl⟩⟩
    · intro hx
      obtain ⟨a,tw,htw,rfl⟩:=mem_iUnion.1 hx
      exact ⟨⟨a,tw.2,htw.2.1.1,htw.2.1.2,htw.2.2⟩,tw.1,htw.1,rfl⟩
  rw [cutoff,eq]
  exact (isCompact_stdSimplex I).union (isCompact_iUnion h)

theorem out_sum (D:ExteriorData I) (t:ℝ):∑j,out D t j=1:=by
  simp only [out,Finset.sum_sub_distrib,←Finset.mul_sum,D.sum_one];simp
theorem cutoff_sum {B:ℝ} {x:I→ℝ} (hx:x∈cutoff I B):∑j,x j=1:=by
  rcases hx with h|⟨D,t,_,rfl⟩;exact h.2;exact out_sum D t
theorem cutoff_size {B:ℝ} (hB:0≤B) {x:I→ℝ} (hx:x∈cutoff I B):∑j,|x j|≤1+2*B:=by
  rcases hx with h|⟨D,t,ht,rfl⟩
  · simpa only [abs_of_nonneg (h.1 _),h.2] using (show ∑j,|x j|≤1+2*B from by
      simp only [abs_of_nonneg (h.1 _),h.2];linarith)
  · have e (j:I):|out D t j|=(1+t)*(Pi.single D.apex 1:I→ℝ) j+t*D.w j:=by
      by_cases hj:j=D.apex
      · subst j;simp [out_apex,D.zero_apex,abs_of_nonneg (by linarith [ht.1]:0≤1+t)]
      · simp only [out_other D t hj,abs_neg,abs_of_nonneg (mul_nonneg ht.1 (D.nonneg _)),Pi.single_eq_of_ne hj, mul_zero,zero_add]
    simp only [e,Finset.sum_add_distrib,←Finset.mul_sum,D.sum_one];simp;linarith [ht.2]

def logMass (H:I→Mat ι) (x:I→ℝ):=∑i,x i*Real.log (H i).trace.re
def traceCol (H:I→Mat ι) (x:I→ℝ):=Real.exp (logMass H x)
theorem traceCol_pos (H:I→Mat ι) (x:I→ℝ):0<traceCol H x:=Real.exp_pos _
theorem traceCol_cont (H:I→Mat ι):Continuous (traceCol H):=by unfold traceCol logMass;fun_prop
theorem traceCol_out {n:ℕ} (e:Fin (n+1)≃I) (H:I→Mat ι) (D:ExteriorData I) (t:ℝ):
    traceCol H (out D t)=oneColumn (H D.apex) (H ∘ e) t (D.w ∘ e):=by
  unfold traceCol logMass oneColumn
  congr 1
  have pick:(∑j,(Pi.single D.apex 1:I→ℝ) j*Real.log (H j).trace.re)=Real.log (H D.apex).trace.re:=by
    rw [Finset.sum_eq_single D.apex] <;> simp_all [Pi.single_apply]
  simp only [out,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,pick,Function.comp_apply]
  rw [e.sum_comp (fun j=>D.w j*Real.log (H j).trace.re)]

theorem center_pos [Nonempty ι] (H:I→Mat ι) (x:I→ℝ):0<Center.moment H x:=
  (Complex.pos_iff.mp (Center.optimizer_pos H x).trace_pos).1

theorem log_center_cont [Nonempty ι] (H:I→Mat ι): Continuous (fun x=>Real.log (Center.moment H x /traceCol H x)):=by
  apply continuous_iff_continuousAt.2;intro x
  have hh:ContinuousAt (fun y=>Center.moment H y/traceCol H y) x:=((Center.moment_analytic H x).continuousAt).div (traceCol_cont H).continuousAt (traceCol_pos H x).ne'
  exact (Real.continuousAt_log (div_pos (center_pos H x) (traceCol_pos H x)).ne').tendsto.comp hh.tendsto

theorem center_box [Nonempty ι] (H:I→Mat ι):∃C:ℝ,0<C ∧ ∀x:I→ℝ,(∀i,x i∈Icc (-2:ℝ) 3)→
    |Real.log (Center.moment H x /traceCol H x)| ≤ C:=by
  let K:=Set.univ.pi (fun _:I=>Icc (-2:ℝ) 3)
  have k:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_Icc)
  have p:(0:I→ℝ)∈K:=fun i _=>by change (0:ℝ)∈Icc _ _;constructor<;>norm_num
  let f (x:I→ℝ):=|Real.log (Center.moment H x /traceCol H x)|
  obtain ⟨u,_,max⟩:=k.exists_isMaxOn ⟨_,p⟩ (log_center_cont H).abs.continuousOn
  exact ⟨f u+1,by dsimp [f];positivity,fun x hx=>(max (fun i _=>hx i)).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem combo_log {a b g L:ℝ} (ha:0<a) (hb:0<b) (hg:0≤g) (hG:g≤1)
    (A:|Real.log a|≤L) (B:|Real.log b|≤L):0<(1-g)*a+g*b ∧ |Real.log ((1-g)*a+g*b)|≤L:=by
  have range {r:ℝ} (p:0<r) (h:|Real.log r|≤L):Real.exp (-L)≤r ∧ r≤Real.exp L:=by
    exact ⟨(Real.exp_le_exp.2 (abs_le.1 h).1).trans_eq (Real.exp_log p),(Real.exp_log p).symm.trans_le (Real.exp_le_exp.2 (abs_le.1 h).2)⟩
  obtain ⟨a0,a1⟩:=range ha A;obtain ⟨b0,b1⟩:=range hb B
  have lo:Real.exp (-L)≤(1-g)*a+g*b:=by nlinarith [mul_nonneg (sub_nonneg.2 hG) (sub_nonneg.2 a0),mul_nonneg hg (sub_nonneg.2 b0)]
  have up:(1-g)*a+g*b≤Real.exp L:=by nlinarith [mul_nonneg (sub_nonneg.2 hG) (sub_nonneg.2 a1),mul_nonneg hg (sub_nonneg.2 b1)]
  have pos:0<(1-g)*a+g*b:=(Real.exp_pos _).trans_le lo
  exact ⟨pos,abs_le.2 ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) lo,by simpa only [Real.log_exp] using Real.log_le_log pos up⟩⟩

#print axioms compact_cutoff
#print axioms center_box
end Release007.Analytic.Chart