import Release007.HarmonicRawTensor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
/-! # One explicit positive signal with uniform central, exterior, tropical, and KL amplification -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.StrictRaw
open Harmonic
variable {I:Type} [Fintype I] [DecidableEq I]
def cost (I:Type) [Fintype I]:ℝ:=Fintype.card I+3
theorem cost_pos : 0<cost I:=by unfold cost;positivity
def tiltLen:ℝ:=Real.log 4
theorem tiltLen_pos:0<tiltLen:=Real.log_pos (by norm_num)
def signalWeight (i z:I):ℝ:=if i=z then 4 else 1
def signal:Table I I:=scale (fun _=>(cost I)⁻¹) signalWeight

theorem weight_pos:Positive (signalWeight (I:=I)):=by intro i z;unfold signalWeight;split <;> norm_num
theorem weight_form (i z:I):signalWeight i z=1+(if i=z then 3 else 0):=by by_cases h:i=z <;> norm_num [signalWeight,h]
theorem weight_mass (i:I):mass signalWeight i=cost I:=by
  simp [mass,weight_form,Finset.sum_add_distrib,cost]
theorem signal_pos:Positive (signal (I:=I)):=pos_scale _ _ (fun _=>inv_pos.mpr cost_pos) weight_pos
theorem signal_norm:Normalized (signal (I:=I)):=by
  intro i
  change mass (scale _ _) i=1
  rw [mass_scale,weight_mass,inv_mul_cancel₀ cost_pos.ne']
theorem weight_score (β:I→ℝ) (z:I):Graded.score β signalWeight z=β z*tiltLen:=by
  simp only [Graded.score,signalWeight,apply_ite Real.log,Real.log_one,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,tiltLen]
theorem signal_score (β:I→ℝ) (z:I):
    Graded.score β signal z=β z*tiltLen-(∑i,β i)*Real.log (cost I):=by
  rw [signal,score_scale _ _ (fun _=>inv_pos.mpr cost_pos) weight_pos,weight_score]
  simp only [dot,Real.log_inv,mul_neg,Finset.sum_neg_distrib,←Finset.sum_mul];ring

def dir (D:ExteriorData I):I→ℝ:=ExteriorLayout.spike D.apex 1-D.w
theorem dir_sum (D:ExteriorData I):∑i,dir D i=0:=by
  simp [dir,ExteriorLayout.spike,Finset.sum_sub_distrib,D.sum_one]
theorem dir_apex (D:ExteriorData I):dir D D.apex=1:=by simp [dir,ExteriorLayout.spike,D.zero_apex]
theorem dir_mem (D:ExteriorData I):dir D∈exteriorDirections I:=
  Set.mem_iUnion.mpr ⟨D.apex,D.w,⟨⟨D.nonneg,D.sum_one⟩,D.zero_apex⟩,rfl⟩
theorem mem_dir_iff (β:I→ℝ):β∈exteriorDirections I ↔ ∃D:ExteriorData I,dir D=β:=by
  constructor
  · intro h
    obtain ⟨i,w,⟨hw,hz⟩,rfl⟩:=Set.mem_iUnion.mp h
    exact ⟨⟨i,w,hw.1,hw.2,hz⟩,rfl⟩
  · rintro ⟨D,rfl⟩;exact dir_mem D
theorem ray_sum (D:ExteriorData I) (t:ℝ):∑i,ray D t i=1:=by
  change ∑i,(Analytic.vertex D.apex i+t*dir D i)=1
  simp [Analytic.vertex,Finset.sum_add_distrib,←Finset.mul_sum,dir_sum]
theorem signal_tropical (D:ExteriorData I):Graded.score (dir D) signal D.apex=tiltLen:=by
  rw [signal_score,dir_sum,dir_apex];ring

theorem logweight (i z:I):Real.log (signalWeight i z)=if i=z then tiltLen else 0:=by
  by_cases h:i=z <;> simp [signalWeight,tiltLen,h]
theorem signal_kl (i j:I) (h:i≠j):kl signal i j=3*tiltLen/cost I:=by
  have e:kl signalWeight i j=3*tiltLen:=by
    simp only [kl,logweight,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    simp [signalWeight,h]
    ring
  rw [signal,kl_scale _ _ (fun _=>inv_pos.mpr cost_pos) weight_pos,e]
  simp only [sub_self,mul_zero,add_zero];ring

theorem signal_moment (α:I→ℝ) (hs:∑i,α i=1):
    Analytic.moment signal α=(∑z,Real.exp (α z*tiltLen))/cost I:=by
  change (∑z,Real.exp (Graded.score α signal z))=_
  simp_rw [signal_score,hs,one_mul,Real.exp_sub,Real.exp_log cost_pos,←Finset.sum_div]

lemma signal_jensen (f:I→ℝ) (a:I) :
    Real.exp (∑z,signal a z*f z)≤∑z,signal a z*Real.exp (f z):=by
  simpa only [smul_eq_mul] using
    (convexOn_exp.map_sum_le (t:=Finset.univ) (p:=f) (w:=signal a)
      (fun i _=>(signal_pos a i).le) (signal_norm a) (fun _ _=>Set.mem_univ _))

theorem signal_weighted_dir (D:ExteriorData I) : ∑z,signal D.apex z*dir D z=3/cost I:=by
  simp only [signal,scale,mul_assoc]
  rw [←Finset.mul_sum]
  simp only [weight_form,add_mul,one_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    dir_sum,zero_add,Finset.sum_ite_eq,Finset.mem_univ,if_true,dir_apex,mul_one]
  ring

theorem signal_exterior (D:ExteriorData I) (t:ℝ):
    Real.exp (t*(3*tiltLen/cost I))≤Analytic.moment signal (ray D t):=by
  have e (z:I):Real.exp (Graded.score (ray D t) signal z)=
      signal D.apex z*Real.exp ((t*tiltLen)*dir D z):=by
    have hs:Graded.score (ray D t) signal z=Real.log (signal D.apex z)+(t*tiltLen)*dir D z:=by
      rw [signal_score,ray_sum]
      have hv:Graded.score (Analytic.vertex D.apex) signal z=Real.log (signal D.apex z):=by simp [Graded.score,Analytic.vertex,ite_mul]
      rw [←hv,signal_score]
      simp only [Analytic.vertex,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      change ((if z=D.apex then 1 else 0)+t*dir D z)*tiltLen-_=_
      ring
    rw [hs,Real.exp_add,Real.exp_log (signal_pos _ _)]
  change _≤∑z,Real.exp (Graded.score _ signal z)
  simp_rw [e]
  have h:=signal_jensen (fun z=>(t*tiltLen)*dir D z) D.apex
  have es:(∑z,signal D.apex z*((t*tiltLen)*dir D z))=t*(3*tiltLen/cost I):=by
    simp_rw [show ∀z,signal D.apex z*((t*tiltLen)*dir D z)=(t*tiltLen)*(signal D.apex z*dir D z) by intro z;ring]
    rw [←Finset.mul_sum,signal_weighted_dir];ring
  rwa [es] at h

end Release007.StrictRaw

