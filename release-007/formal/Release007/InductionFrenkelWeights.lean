import Release007.InductionFrenkelScalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The two signed-inertia tails in the layer-cake argument have explicit
primitive x−1−log x for every strictly positive eigenvalue x. -/
noncomputable section
namespace Release007.Induction.Frenkel
open MeasureTheory Filter Set
open scoped BigOperators Topology
set_option maxHeartbeats 780000

def forwardWeight (t:ℝ):ℝ:=1-t⁻¹
def reverseWeight (t:ℝ):ℝ:=(1-t⁻¹)/t
def cutoff (w:ℝ→ℝ) (v:ℝ):ℝ→ℝ:=(Ioo 1 v).indicator w
def atomKernel (v t:ℝ):ℝ:=cutoff forwardWeight v t+cutoff reverseWeight v⁻¹ t

theorem cutoff_zero (w:ℝ→ℝ) {v:ℝ} (h:v≤1):cutoff w v=0:=by funext t;simp [cutoff,Set.Ioo_eq_empty_of_le h]

theorem cutoff_formula (w F:ℝ→ℝ) {v:ℝ} (h:1≤v) (hc:ContinuousOn w (Icc 1 v))
    (hd:∀t∈Icc 1 v,HasDerivAt F (w t) t) :
    Integrable (cutoff w v) ∧ (∫t,cutoff w v t)=F v-F 1 := by
  have hi:IntervalIntegrable w volume 1 v:=(intervalIntegrable_iff_integrableOn_Icc_of_le h).2 hc.integrableOn_Icc
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioo).2 (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  · rw [cutoff,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le h]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>hd t (by simpa only [uIcc_of_le h] using ht)) hi

theorem cut_forward {v:ℝ} (hv:1≤v):Integrable (cutoff forwardWeight v) ∧
    (∫t,cutoff forwardWeight v t)=φ v := by
  let F:=fun t:ℝ=>t-Real.log t
  have hw:ContinuousOn forwardWeight (Icc 1 v):=by
    apply continuousOn_const.sub;exact continuousOn_id.inv₀ (fun t ht=>ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hd(t:ℝ)(ht:t∈Icc 1 v):HasDerivAt F (forwardWeight t) t:=(hasDerivAt_id t).sub (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))
  obtain ⟨hi,hh⟩:=cutoff_formula forwardWeight F hv hw hd
  refine ⟨hi,hh.trans ?_⟩;simp [F,φ];ring

theorem cut_reverse {v:ℝ} (hv:1≤v):Integrable (cutoff reverseWeight v) ∧
    (∫t,cutoff reverseWeight v t)=Real.log v+v⁻¹-1 := by
  let F:=fun t:ℝ=>Real.log t+t⁻¹
  have hn(t:ℝ)(ht:t∈Icc 1 v):t≠0:=ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have hw:ContinuousOn reverseWeight (Icc 1 v):=(continuousOn_const.sub (continuousOn_id.inv₀ hn)).div continuousOn_id hn
  have hd(t:ℝ)(ht:t∈Icc 1 v):HasDerivAt F (reverseWeight t) t:=by
    convert (Real.hasDerivAt_log (hn t ht)).add ((hasDerivAt_id t).inv (hn t ht)) using 1
    simp only [reverseWeight,id_eq];field_simp [hn t ht];ring
  obtain ⟨hi,hh⟩:=cutoff_formula reverseWeight F hv hw hd
  exact ⟨hi,by simpa [F] using hh⟩

theorem atom_integral {v:ℝ} (hv:0<v):Integrable (atomKernel v) ∧ (∫t,atomKernel v t)=φ v := by
  by_cases h:1≤v
  · have hh:v⁻¹≤1:=inv_le_one_of_one_le₀ h
    have H:=cut_forward h
    have hz:atomKernel v=cutoff forwardWeight v:=by funext t;simp only [atomKernel,cutoff_zero reverseWeight hh,Pi.zero_apply,add_zero]
    rw [hz];exact H
  · have hh:1≤v⁻¹:=(one_le_inv₀ hv).2 (le_of_not_ge h)
    have H:=cut_reverse hh
    have hz:atomKernel v=cutoff reverseWeight v⁻¹:=by funext t;simp only [atomKernel,cutoff_zero forwardWeight (le_of_not_ge h),Pi.zero_apply,zero_add]
    rw [hz];refine ⟨H.1,H.2.trans ?_⟩
    rw [Real.log_inv,inv_inv,φ];ring

theorem atom_nonneg {v t:ℝ} (hv:0<v):0≤atomKernel v t := by
  classical
  have h(t:ℝ)(ht:1<t):0≤forwardWeight t:=sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le)
  unfold atomKernel cutoff
  apply add_nonneg
  · by_cases ht:t∈Ioo 1 v
    · rw [Set.indicator_of_mem ht];exact h t ht.1
    · rw [Set.indicator_of_notMem ht]
  · by_cases ht:t∈Ioo 1 v⁻¹
    · rw [Set.indicator_of_mem ht];exact div_nonneg (h t ht.1) (le_trans zero_le_one ht.1.le)
    · rw [Set.indicator_of_notMem ht]

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.atom_integral