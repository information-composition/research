import Release007.HarmonicRawCentral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! # Uniform near-vertex and finite-interval estimates for the actual signed finite moments -/
noncomputable section
open scoped BigOperators Pointwise Topology
open Set
namespace Release007.StrictRaw
open Harmonic
variable {I X Y:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

def gap (p:Table I X) (q:Table I Y) (α:I→ℝ):ℝ:=Analytic.moment p α-Analytic.moment q α
theorem gap_smooth (p:Table I X) (q:Table I Y) : ContDiff ℝ 1 (gap p q):=by
  unfold gap Analytic.moment;fun_prop
theorem gap_vertex (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (h:∀i,mass p i-mass q i=1) (a:I):gap p q (Analytic.vertex a)=1:=by
  rw [gap,Analytic.moment_vertex p hp,Analytic.moment_vertex q hq];exact h a
theorem norm_vertex (a:I):‖Analytic.vertex a‖≤1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
  by_cases e:i=a <;> simp [Analytic.vertex,e]
theorem norm_central (α:I→ℝ) (h:α∈stdSimplex ℝ I):‖α‖≤1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (h.1 i)]
  exact (mem_Icc_of_mem_stdSimplex h i).2
theorem norm_dir (D:ExteriorData I):‖dir D‖≤1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
  by_cases e:i=D.apex
  · simpa [e,dir_apex]
  · have hi:=mem_Icc_of_mem_stdSimplex (show D.w∈stdSimplex ℝ I from ⟨D.nonneg,D.sum_one⟩) i
    simp [dir,ExteriorLayout.spike,e,Real.norm_eq_abs,abs_of_nonneg hi.1,hi.2]
theorem dist_ray (D:ExteriorData I) (t:ℝ) (ht:0≤t):dist (ray D t) (Analytic.vertex D.apex)≤t:=by
  change dist (Analytic.vertex D.apex+t • dir D) (Analytic.vertex D.apex)≤_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr (norm_dir D))]
theorem norm_ray (D:ExteriorData I) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):‖ray D t‖≤2:=by
  change ‖Analytic.vertex D.apex+t • dir D‖≤_
  have h:=norm_add_le (Analytic.vertex D.apex) (t • dir D)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  nlinarith [norm_vertex D.apex,norm_dir D,mul_nonneg ht.1 (sub_nonneg.mpr (norm_dir D)),ht.2]
theorem lipschitz_gap (p:Table I X) (q:Table I Y) :
    ∃C:ℝ,1≤C ∧ ∀α β:I→ℝ,‖α‖≤2 → ‖β‖≤2 → |gap p q α-gap p q β|≤C*dist α β:=by
  let K:=Metric.closedBall (0:I→ℝ) 2
  obtain ⟨C,hC⟩:=(gap_smooth p q).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall (0:I→ℝ) 2)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro α β hα hβ
  have h:=hC.dist_le_mul α (by simpa using hα) β (by simpa using hβ)
  rw [Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem near_vertex_bounds (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (h:∀i,mass p i-mass q i=1) :
    ∃C:ℝ,1≤C ∧ (∀α∈stdSimplex ℝ I,∀a:I,gap p q α≤Real.exp (C*(1-α a))) ∧
    ∀D:ExteriorData I,∀t,0<t → t≤1/(2*C) → Real.exp (-(2*C)*t)≤gap p q (ray D t) := by
  obtain ⟨C,hC,hl⟩:=lipschitz_gap p q
  refine ⟨C,hC,?_,?_⟩
  · intro α hα a
    have h₁:=hl α (Analytic.vertex a) ((norm_central _ hα).trans (by norm_num)) ((norm_vertex _).trans (by norm_num))
    rw [gap_vertex p q hp hq h] at h₁
    have h₂:=mul_le_mul_of_nonneg_left (simplex_dist_vertex α hα a) (by linarith:0≤C)
    linarith [le_abs_self (gap p q α-1),Real.add_one_le_exp (C*(1-α a))]
  · intro D t ht hsm
    have hc:0<2*C:=by linarith
    have ht':t≤1:=by
      have h1:= (le_div_iff₀ hc).mp hsm;nlinarith [mul_nonneg ht.le (show 0≤C-1 by linarith)]
    have v:=hl (ray D t) (Analytic.vertex D.apex) (norm_ray D t ⟨ht.le,ht'⟩) ((norm_vertex _).trans (by norm_num))
    rw [gap_vertex p q hp hq h] at v
    let z:=gap p q (ray D t)
    have deficit:1-z≤C*t:=by linarith [neg_le_abs (z-1),mul_le_mul_of_nonneg_left (dist_ray D t ht.le) (by linarith:0≤C)]
    have hhalf:1/2≤z:=by have s:=(le_div_iff₀ hc).mp hsm;nlinarith
    have hpz:0<z:=by linarith
    have logb:=Real.log_le_sub_one_of_pos (inv_pos.mpr hpz)
    rw [Real.log_inv] at logb
    have tmp:(1-z)/z≤2*C*t:=by
      apply (div_le_iff₀ hpz).mpr
      nlinarith [mul_nonneg (by positivity:0≤C*t) (sub_nonneg.mpr hhalf)]
    have zz:z⁻¹-1=(1-z)/z:=by field_simp <;> ring
    rw [zz] at logb
    have l:-(2*C)*t≤Real.log z:=by linarith
    exact (Real.exp_le_exp.mpr l).trans_eq (Real.exp_log hpz)

def exponentBand (I:Type) [Fintype I] [DecidableEq I] (t₀ T:ℝ):Set (I→ℝ):=
  ⋃a:I,(fun z:(I→ℝ)×ℝ=>Analytic.vertex a+z.2 • (ExteriorLayout.spike a 1-z.1)) ''
    ((stdSimplex ℝ I∩{w|w a=0})×ˢIcc t₀ T)
theorem exponentBand_compact (t₀ T:ℝ):IsCompact (exponentBand I t₀ T):=by
  apply isCompact_iUnion;intro a
  apply IsCompact.image
  · exact ((isCompact_stdSimplex I).inter_right (isClosed_eq (continuous_apply a) continuous_const)).prod isCompact_Icc
  · fun_prop
theorem exponentBand_mem (D:ExteriorData I) {t₀ T t:ℝ} (ht:t∈Icc t₀ T):ray D t∈exponentBand I t₀ T:=
  Set.mem_iUnion.mpr ⟨D.apex,(D.w,t),⟨⟨⟨D.nonneg,D.sum_one⟩,D.zero_apex⟩,ht⟩,rfl⟩

theorem band_lower (p:Table I X) (q:Table I Y) (h:ExteriorMoments p q) {t₀ T:ℝ} (ht₀:0<t₀):
    ∃C:ℝ,0≤C ∧ ∀D:ExteriorData I,∀t∈Icc t₀ T,Real.exp (-C*t)≤gap p q (ray D t):=by
  have pos (α) (hα:α∈exponentBand I t₀ T):0<gap p q α:=by
    obtain ⟨a,⟨⟨w,t⟩,⟨⟨hw,hz⟩,ht⟩,rfl⟩⟩:=Set.mem_iUnion.mp hα
    exact sub_pos.mpr (h ⟨a,w,hw.1,hw.2,hz⟩ t (ht₀.trans_le ht.1))
  obtain ⟨m,hm⟩:=(exponentBand_compact (I:=I) t₀ T).bddBelow_image
    ((gap_smooth p q).continuous.continuousOn.log (fun α hα=>(pos α hα).ne'))
  let C:=max 0 (-m/t₀)
  refine ⟨C,le_max_left _ _,?_⟩
  intro D t ht
  have hs:=exponentBand_mem D ht
  have hlog:=hm (Set.mem_image_of_mem _ hs)
  change m≤Real.log (gap p q (ray D t)) at hlog
  have bound: -m≤C*t₀:=(div_le_iff₀ ht₀).mp (le_max_right _ _)
  have hd:=mul_le_mul_of_nonneg_left ht.1 (show 0≤C from le_max_left _ _)
  exact (Real.exp_le_exp.mpr (by linarith:-C*t≤Real.log (gap p q (ray D t)))).trans_eq (Real.exp_log (pos _ hs))

end Release007.StrictRaw
