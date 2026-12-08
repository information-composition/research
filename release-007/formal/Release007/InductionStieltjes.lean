import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithm strictly detects any nonzero finite signed modular spectrum
whose Stieltjes transform is nonnegative and whose total mass is zero. -/
noncomputable section
namespace Release007.Induction.Stieltjes
open MeasureTheory Set Polynomial
open scoped BigOperators Interval Polynomial
set_option maxHeartbeats 800000

def resolvent (m:ℝ→₀ℝ) (s:ℝ) : ℝ := ∑ x ∈ m.support, m x/(s+Real.exp x)
def mass (m:ℝ→₀ℝ) : ℝ := ∑ x ∈ m.support,m x
def negLog (m:ℝ→₀ℝ) : ℝ := ∑ x ∈ m.support,m x*(-x)

theorem separates (m:ℝ→₀ℝ) (hn:m≠0):∃ s:ℝ, 0<s ∧ resolvent m s≠0 := by
  classical
  by_contra! hh
  let d (x:ℝ) : ℝ[X] := X+C (Real.exp x)
  let p : ℝ[X] := ∑ x ∈ m.support,C (m x)*∏ y ∈ m.support.erase x,d y
  have evalp (s:ℝ) : p.eval s=∑ x ∈ m.support,m x*∏ y ∈ m.support.erase x,(s+Real.exp y) := by
    simp only [p,d,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
  have ep (s:ℝ) (hs:0<s):p.IsRoot s := by
    change p.eval s=0
    rw [evalp]
    have term (x:ℝ) (hx:x∈m.support) : m x*∏ y ∈ m.support.erase x,(s+Real.exp y)=
        m x/(s+Real.exp x)*∏ y ∈ m.support,(s+Real.exp y) := by
      rw [←Finset.mul_prod_erase _ _ hx]
      field_simp [ne_of_gt (add_pos hs (Real.exp_pos x))]
    simp only [Finset.sum_congr rfl term,←Finset.sum_mul]
    change resolvent m s * _ = 0
    rw [hh s hs,zero_mul]
  have pz : p=0 := p.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (0:ℝ)).mono (by exact fun s h=>ep s h))
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hef := evalp (-Real.exp x)
  rw [pz,Polynomial.eval_zero] at hef
  have off (y:ℝ) (hy:y∈m.support) (hne:y≠x):m y*∏ z ∈ m.support.erase y,(-Real.exp x+Real.exp z)=0 := by
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,hx⟩) (by simp),mul_zero]
  rw [Finset.sum_eq_single_of_mem x hx off] at hef
  apply (mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Finset.prod_ne_zero_iff.mpr ?_)) hef.symm
  intro y hy
  have hne:Real.exp y≠Real.exp x:= Real.exp_injective.ne (Finset.mem_erase.mp hy).1
  exact fun h=>hne (by linarith)

def den (r t:ℝ):ℝ:= 1-t+t*r
def kern (r t:ℝ):ℝ:=(1-r)/den r t

theorem den_pos {r t:ℝ} (hr:0<r) (ht:t∈Icc (0:ℝ) 1):0<den r t := by
  by_cases h:t=0
  · simp [den,h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hr)

theorem kern_cont {r:ℝ} (hr:0<r):ContinuousOn (kern r) (Icc 0 1) := by
  exact continuousOn_const.div (by unfold den; fun_prop) fun _ ht=>(den_pos hr ht).ne'

theorem integral_exp (x:ℝ) : (∫ t in (0:ℝ)..1,kern (Real.exp x) t) = -x := by
  let r:=Real.exp x
  have hr:0<r:=Real.exp_pos x
  have hi : IntervalIntegrable (kern r) volume 0 1 := (kern_cont hr).intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1)
  have der (t:ℝ) (ht:t∈uIcc (0:ℝ) 1):HasDerivAt (fun v=> -Real.log (den r v)) (kern r t) t := by
    have dt : HasDerivAt (den r) (-1+r) t := by
      simpa [den] using (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_id t).mul_const r))
    have dh := (dt.log (den_pos hr (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht)).ne').neg
    convert dh using 1 <;> unfold kern <;> ring
  simpa [den,r] using intervalIntegral.integral_eq_sub_of_hasDerivAt der hi

theorem negative_log_strict (m:ℝ→₀ℝ) (hm:mass m=0) (hn:m≠0) (hp:∀ s:ℝ,0≤s→0≤resolvent m s):
    0<negLog m := by
  classical
  let g := fun t:ℝ=>∑x ∈ m.support,m x*kern (Real.exp x) t
  have hc:ContinuousOn g (Icc 0 1):= continuousOn_finset_sum _ fun x _=>continuousOn_const.mul (kern_cont (Real.exp_pos x))
  have evaluate (t:ℝ) (ht:0<t) (htu:t≤1):g t=(1/t^2)*resolvent m ((1-t)/t) := by
    have hh(x:ℝ):m x*kern (Real.exp x) t=1/t^2*(m x/((1-t)/t+Real.exp x))-m x/t := by
      have hd:=den_pos (Real.exp_pos x) (show t∈Icc (0:ℝ) 1 from ⟨ht.le,htu⟩)
      have hs:0<(1-t)/t+Real.exp x:=add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr htu) ht.le) (Real.exp_pos x)
      have hs' : (1-t)/t+Real.exp x=den (Real.exp x) t/t := by unfold den;field_simp <;> ring
      rw [hs']
      unfold kern
      field_simp [ht.ne',hd.ne']
      unfold den
      ring
    simp only [g,hh,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div]
    change 1/t^2*resolvent m _ - mass m/t=_
    rw [hm,zero_div,sub_zero]
  have hl(t:ℝ)(ht:t∈Ioc (0:ℝ) 1):0≤g t := by
    rw [evaluate t ht.1 ht.2]
    exact mul_nonneg (by positivity) (hp _ (div_nonneg (sub_nonneg.mpr ht.2) ht.1.le))
  obtain ⟨u,hu,hv⟩:=separates m hn
  let t:=1/(u+1)
  have ht:0<t:=by dsimp [t];positivity
  have htu:t≤1:=by dsimp [t];rw [div_le_one (by linarith)];linarith
  have he:(1-t)/t=u:=by dsimp [t];field_simp;ring
  have gg:0<g t:=by rw [evaluate t ht htu,he];exact mul_pos (by positivity) (lt_of_le_of_ne (hp _ hu.le) hv.symm)
  have hi:=intervalIntegral.integral_pos (by norm_num : (0:ℝ)<1) hc hl ⟨t,⟨ht.le,htu⟩,gg⟩
  have vi(x:ℝ) : IntervalIntegrable (fun t=>m x*kern (Real.exp x) t) volume 0 1:=
    (continuousOn_const.mul (kern_cont (Real.exp_pos x))).intervalIntegrable_of_Icc (by norm_num)
  simpa only [g,intervalIntegral.integral_finset_sum (fun x _=>vi x),intervalIntegral.integral_const_mul,integral_exp,negLog] using hi

end Release007.Induction.Stieltjes
#print axioms Release007.Induction.Stieltjes.negative_log_strict