import Release007.InductionFrenkelLayers
import Mathlib.MeasureTheory.Integral.Prod
/-! Joint measurability needs no eigenvalue-selection regularity theorem.
At fixed common shift the angular count is a finite step function; for
fixed angle the strict layer count is constant on some interval to the
right of each shift. Rational rectangles jointly generate each superlevel. -/
noncomputable section
namespace Release007.Induction.Frenkel
open Set MeasureTheory Relative Analytic.QuantumHinge
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 850000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

theorem level_nn (p:D→ℝ) (t r:ℝ):0≤level p t r:=by
  apply Finset.sum_nonneg;intro i _;split_ifs <;> norm_num

theorem level_anti (p:D→ℝ) {t r s:ℝ} (ht:1<t) (hrs:r≤s):level p t s≤level p t r:=by
  apply Finset.sum_le_sum;intro i _
  have h:(t-1)*r≤(t-1)*s:=mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr ht.le)
  split_ifs with h₁ h₂ <;> first | exact le_rfl | exact zero_le_one | exact False.elim (h₂ (lt_of_le_of_lt h h₁))

theorem level_const_right (p:D→ℝ) {t:ℝ} (ht:1<t) (r:ℝ):∃q:ℚ,r<q ∧ level p t q=level p t r:=by
  classical
  let δ:D→ℝ:=fun i=>if (t-1)*r<p i then p i/(t-1)-r else 1
  have tt:0<t-1:=sub_pos.mpr ht
  have pos(i:D):0<δ i:=by
    simp only [δ];split_ifs with h
    · exact sub_pos.mpr ((lt_div_iff₀ tt).2 (by simpa only [mul_comm] using h))
    · exact zero_lt_one
  have lower(S:Finset D):∃e:ℝ,0<e ∧ ∀i∈S,e≤δ i:=by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert i S hi IH =>
      obtain ⟨e,he,hS⟩:=IH
      exact ⟨min e (δ i),lt_min he (pos i),fun j hj=>by
        rcases Finset.mem_insert.mp hj with eq|h
        · subst j;exact min_le_right .. 
        · exact le_trans (min_le_left ..) (hS j h)⟩
  obtain ⟨e,he,h⟩:=lower Finset.univ
  obtain ⟨q,l,u⟩:=exists_rat_btwn (show r<r+e by linarith)
  refine ⟨q,l,Finset.sum_congr rfl ?_⟩
  intro i _
  by_cases hp:(t-1)*r<p i
  · have hi:=h i (Finset.mem_univ i)
    simp only [δ,if_pos hp] at hi
    have hi':(t-1)*(q:ℝ)<p i:=by rw [mul_comm];exact (lt_div_iff₀ tt).1 (by linarith only [u,hi])
    simp only [if_pos hp,if_pos hi']
  · have hi':¬(t-1)*(q:ℝ)<p i:=fun hh=>hp (lt_of_le_of_lt (mul_le_mul_of_nonneg_left l.le tt.le) hh)
    simp only [if_neg hp,if_neg hi']

theorem angles_measurable (v:D→ℝ):Measurable (angles v):=by
  unfold angles
  exact Finset.measurable_sum _ (fun i _=>measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)

def cutLevel (v:ℝ→D→ℝ) (x:ℝ×ℝ):ℝ:=if 0<x.1 ∧ 1<x.2 then level (v x.2) x.2 x.1 else 0
theorem cut_nn (v:ℝ→D→ℝ) (x:ℝ×ℝ):0≤cutLevel v x:=by unfold cutLevel;split_ifs;exact level_nn ..;exact le_rfl

theorem joint (v:ℝ→D→ℝ) (hv:∀r:ℝ,0<r→Measurable (fun t=>level (v t) t r)):Measurable (cutLevel v):=by
  apply measurable_of_Ioi;intro h
  by_cases hneg:h<0
  · have e:(cutLevel v ⁻¹' Ioi h)=univ:=Set.eq_univ_iff_forall.mpr (fun x=>lt_of_lt_of_le hneg (cut_nn _ _))
    rw [e];exact MeasurableSet.univ
  · have hn:0≤h:=le_of_not_gt hneg
    let R(q:ℚ):Set (ℝ×ℝ):=Ioo 0 (q:ℝ) ×ˢ (Ioi 1 ∩ {t:ℝ | h<level (v t) t q})
    have hm(q:ℚ):MeasurableSet (R q):=by
      by_cases hq:0<(q:ℝ)
      · exact measurableSet_Ioo.prod (measurableSet_Ioi.inter (measurableSet_lt measurable_const (hv _ hq)))
      · have e:Ioo (0:ℝ) (q:ℝ)=∅:=Ioo_eq_empty_of_le (le_of_not_gt hq)
        simp [R,e]
    have e:(cutLevel v ⁻¹' Ioi h)=⋃q:ℚ,R q:=by
      ext x
      change (h<cutLevel v x)↔_
      constructor
      · intro hh
        have good:0<x.1∧1<x.2:=by by_contra bad;rw [cutLevel,if_neg bad] at hh;exact (not_lt_of_ge hn) hh
        rw [cutLevel,if_pos good] at hh
        obtain ⟨q,hq,he⟩:=level_const_right (v x.2) good.2 x.1
        refine mem_iUnion.mpr ⟨q,⟨⟨good.1,hq⟩,good.2,?_⟩⟩;change h<level (v x.2) x.2 q;rw [he];exact hh
      · intro hh;obtain ⟨q,hh⟩:=mem_iUnion.mp hh
        obtain ⟨⟨hr,hrs⟩,ht,hl⟩:=hh
        rw [cutLevel,if_pos ⟨hr,ht⟩]
        exact lt_of_lt_of_le hl (level_anti (v x.2) ht hrs.le)
    rw [e];exact MeasurableSet.iUnion hm

theorem cuts_measurable (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) :
    Measurable (cutLevel (fun t=>(pencil_hermitian ha hb t).eigenvalues)) ∧
    Measurable (cutLevel (fun t=>(pencil_hermitian hb ha t).eigenvalues)):=by
  constructor
  · apply joint;intro r hr
    let d:=Relative.canonical _ (delta_pos a b hr.le)
    have e:(fun t=>level (pencil_hermitian ha hb t).eigenvalues t r)=angles d.val:=funext (fwd_read a b ha hb hr.le d)
    rw [e];exact angles_measurable _
  · apply joint;intro r hr
    let d:=Relative.canonical _ (delta_pos a b hr.le)
    have e:(fun t=>level (pencil_hermitian hb ha t).eigenvalues t r)=angles (fun i=>(d.val i)⁻¹):=funext (rev_read a b ha hb hr.le d)
    rw [e];exact angles_measurable _

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.cuts_measurable