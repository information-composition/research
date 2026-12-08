import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar common-shift integral used for every pair of (not necessarily
aligned) eigenbasis vectors in Frenkel's relative-entropy testing formula. -/
noncomputable section
namespace Release007.Induction.Frenkel
open MeasureTheory Filter Set
open scoped BigOperators Topology
set_option maxHeartbeats 750000

def φ (t:ℝ):ℝ:= t-1-Real.log t
theorem φ_nonneg {t:ℝ} (h:0<t):0≤φ t:=sub_nonneg.mpr (Real.log_le_sub_one_of_pos h)

def commonShift (a b r:ℝ):ℝ:=(a+r)*(Real.log (a+r)-Real.log (b+r))
def commonIntegrand (a b r:ℝ):ℝ:=φ ((a+r)/(b+r))

theorem shift_deriv {a b r:ℝ} (ha:0<a) (hb:0<b) (hr:0≤r):
    HasDerivAt (fun r=>-commonShift a b r) (commonIntegrand a b r) r := by
  have h₁:0<a+r:=add_pos_of_pos_of_nonneg ha hr
  have h₂:0<b+r:=add_pos_of_pos_of_nonneg hb hr
  have a':HasDerivAt (fun r:ℝ=>a+r) 1 r:=(hasDerivAt_id r).const_add a
  have b':HasDerivAt (fun r:ℝ=>b+r) 1 r:=(hasDerivAt_id r).const_add b
  convert (a'.mul ((a'.log h₁.ne').sub (b'.log h₂.ne'))).neg using 1
  simp only [commonIntegrand,φ,Real.log_div h₁.ne' h₂.ne',Pi.sub_apply]
  field_simp [h₁.ne',h₂.ne'] <;> ring

theorem shift_bounds {a b r:ℝ} (ha:0<a) (hb:0<b) (hr:0≤r):
    a-b≤commonShift a b r ∧ commonShift a b r≤(a-b)+(a-b)^2/(b+r) := by
  have h₁:0<a+r:=add_pos_of_pos_of_nonneg ha hr
  have h₂:0<b+r:=add_pos_of_pos_of_nonneg hb hr
  have u:=Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  have v:=Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₁.ne' h₂.ne'] at u
  rw [Real.log_div h₂.ne' h₁.ne'] at v
  constructor
  · unfold commonShift
    have hh:=mul_le_mul_of_nonneg_left v h₁.le
    have he:(a+r)*((b+r)/(a+r)-1)=b-a:=by field_simp [h₁.ne'];ring
    linarith only [hh,he]
  · unfold commonShift
    have hh:=mul_le_mul_of_nonneg_left u h₁.le
    have he:(a+r)*((a+r)/(b+r)-1)=(a-b)+(a-b)^2/(b+r):=by field_simp [h₂.ne'];ring
    linarith only [hh,he]

theorem shift_limit {a b:ℝ} (ha:0<a) (hb:0<b):Tendsto (commonShift a b) atTop (𝓝 (a-b)) := by
  have hb':Tendsto (fun r:ℝ=>b+r) atTop atTop:=tendsto_atTop_add_const_left atTop b tendsto_id
  have dd:Tendsto (fun r:ℝ=>(a-b)^2/(b+r)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hb'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [add_zero] using tendsto_const_nhds.add dd)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr using (shift_bounds ha hb hr).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr using (shift_bounds ha hb hr).2

theorem common_integral {a b:ℝ} (ha:0<a) (hb:0<b):
    IntegrableOn (commonIntegrand a b) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),commonIntegrand a b r)=a*Real.log (a/b)-(a-b) := by
  have hd:=fun (r:ℝ) (hr:r∈Ici 0)=>shift_deriv ha hb hr
  have hn:=fun (r:ℝ) (hr:r∈Ioi 0)=>φ_nonneg (div_pos (add_pos ha hr) (add_pos hb hr))
  have hl: Tendsto (fun r=>-commonShift a b r) atTop (𝓝 (-(a-b))):=(shift_limit ha hb).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl,commonShift,add_zero,add_zero,Real.log_div ha.ne' hb.ne'];ring

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.common_integral