import Release007.AnalyticWeightedPhysics
/-! # The final uniform approximation theorem for the concrete scalar profile -/
noncomputable section
set_option maxHeartbeats 1350000
open Set Filter
open scoped Topology BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable Analytic.Chart
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
theorem germ_agrees {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G) {δ B:ℝ} (hd:0<δ)
    {α:I→ℝ} (hα:α∈safeRegion I δ B) (c:Fin H.count):flagRatio e H δ c α=flagGerm H c α:=by
  unfold flagRatio normalized flagGerm centerNorm
  rw [mixed_center e _ hd _ (fun i=>by linarith [hα.2 i])]

theorem ray_mem_safe (D:ExteriorData I) {t ρ δ B:ℝ} (hr:0<ρ) (rp:ρ≤δ/2) (hd:δ≤1) (hb:1≤B) (ht:|t|≤ρ):
    ray D t∈safeRegion I δ B:=by
  have ud:0<δ:=by linarith
  rw [ray_eq_out]
  have ha:=abs_le.1 ht
  have hmax(j:I):out D t j≤1+δ/2:=by
    by_cases e:j=D.apex
    · subst j;rw [out_apex];linarith
    · rw [out_other D t e]
      have hw:D.w j≤1:=(Finset.single_le_sum (f:=D.w) (fun i _=>D.nonneg i) (Finset.mem_univ j)).trans_eq D.sum_one
      nlinarith [mul_nonneg (by linarith [ha.1]:0≤t+ρ) (D.nonneg j),mul_nonneg hr.le (sub_nonneg.2 hw),ha.1]
  refine ⟨?_,hmax⟩
  by_cases tp:0≤t
  · exact Or.inr ⟨D,t,⟨tp,by linarith [ha.2]⟩,rfl⟩
  · apply Or.inl
    refine ⟨?_,out_sum D t⟩
    intro i;by_cases e:i=D.apex
    · subst i;rw [out_apex];linarith [ha.1]
    · rw [out_other D t e];exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge tp) (D.nonneg _))

theorem real_value_error {n:ℕ} (e:Fin (n+1)≃I) (L ε δ B η M:ℝ) (Z:SampleBank I (Fin H.count))
    (ok:Approximates e H δ B η Z) (hm:0≤M) (he:0≤η) (z:RareAtlas.Z (V:=V)) {α:I→ℝ} (hx:α∈cutoff I B)
    (bound:∀c,|R.physicalWeight L ε z c α|≤M):
    |R.effectiveProfile L ε Z z α-R.formal L ε (mixedProfile e H δ) z α|≤(H.count:ℝ)*M*η:=by
  rw [wf_real,wf_mix,R.wf_error]
  calc _≤∑c,|R.physicalWeight L ε z c α*(Z.ratio c α-flagRatio e H δ c α)|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑_c:Fin H.count,M*η:=Finset.sum_le_sum (fun c _=>by rw [abs_mul];exact mul_le_mul (bound c) (ok.1 α hx c).le (abs_nonneg _) hm)
       _=(H.count:ℝ)*M*η:=by simp [mul_assoc]

theorem real_gradient_error {n:ℕ} (e:Fin (n+1)≃I) (L ε δ B η M:ℝ) (Z:SampleBank I (Fin H.count))
    (ok:Approximates e H δ B η Z) (hd:0<δ) (hm:0≤M) (he:0≤η) (z:RareAtlas.Z (V:=V)) (D:ExteriorData I)
    (t:ℝ) (hx:ray D t∈safeRegion I δ B) (bound:∀c,|R.physicalWeight L ε z c (ray D t)|≤M ∧
      ‖fderiv ℝ (R.physicalWeight L ε z c) (ray D t)‖≤M):
    |deriv (fun s=>R.effectiveProfile L ε Z z (ray D s)) t-deriv (fun s=>R.centerFormal L z (ε,ray D s)) t|≤
      (H.count:ℝ)*M*(1+Fintype.card I)*η:=by
  let x:=ray D t
  have eq:(fun s=>R.centerFormal L z (ε,ray D s))=fun s=>R.wf L ε z (flagGerm H) (ray D s):=
    funext fun s=>congrFun (wf_center R L ε z) (ray D s)
  rw [wf_real,eq,R.wf_gradient_error]
  case hP=>exact fun c=>(bank_ratio_smooth Z c).differentiable (by simp)
  case hQ=>
    intro c
    letI:Nonempty (Fin (H.dim c)):=⟨⟨0,H.dim_pos _⟩⟩
    exact (centerNorm_smooth (fun j=>H.block j c)).differentiable (by simp)
  have nv:‖dir D‖≤1:=norm_dir D
  have absdir:(∑i,|dir D i|)≤Fintype.card I:=by
    calc _≤∑_i:I,(1:ℝ):=Finset.sum_le_sum (fun i _=>by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (dir D) i).trans nv)
         _=_:=by simp
  have hV c:|Z.ratio c x-flagGerm H c x|≤η:=by rw [←germ_agrees e H hd hx];exact (ok.1 x hx.1 c).le
  have hD c:|fderiv ℝ (Z.ratio c) x (dir D)-fderiv ℝ (flagGerm H c) x (dir D)|≤η*(Fintype.card I):=
    (ok.2 x hx c _ (dir_sum D)).trans (mul_le_mul_of_nonneg_left absdir he)
  have hW c:|fderiv ℝ (R.physicalWeight L ε z c) x (dir D)|≤M:=by
    calc _=‖fderiv ℝ (R.physicalWeight L ε z c) x (dir D)‖:=(Real.norm_eq_abs _).symm
         _≤‖fderiv ℝ (R.physicalWeight L ε z c) x‖*‖dir D‖:=(fderiv ℝ (R.physicalWeight L ε z c) x).le_opNorm _
         _≤M*1:=mul_le_mul (bound c).2 nv (norm_nonneg _) hm
         _=M:=mul_one _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤∑_c:Fin H.count,(M*η+M*(η*(Fintype.card I))):=by
         apply Finset.sum_le_sum;intro c _
         apply (abs_add_le _ _).trans
         simp only [abs_mul]
         exact add_le_add (mul_le_mul (hW c) (hV c) (abs_nonneg _) hm) (mul_le_mul (bound c).1 (hD c) (abs_nonneg _) hm)
       _=_:=by simp;ring

/-- The uniform weighted sampler; J is independent of ε,L,B and the tolerance,
and every single finite sample value is bounded (not just its average). -/
theorem weighted_sampler {n:ℕ} (e:Fin (n+1)≃I):
    ∃J:ℝ,0<J ∧ ∀L ε δ B μ:ℝ,0<δ→δ≤1→0≤B→0<μ→
      ∃Z:SampleBank I (Fin H.count),Z.small ∧ (∀c f,Z.sample c f≤Real.exp (J*(1+B))) ∧
      (∀z:RareAtlas.Z (V:=V),∀α∈cutoff I B,|R.effectiveProfile L ε Z z α-R.formal L ε (mixedProfile e H δ) z α|<μ) ∧
      (∀(z:RareAtlas.Z (V:=V)) (D:ExteriorData I) (t:ℝ),ray D t∈safeRegion I δ B→
        |deriv (fun s=>R.effectiveProfile L ε Z z (ray D s)) t-deriv (fun s=>R.centerFormal L z (ε,ray D s)) t|<μ):=by
  obtain ⟨J,hJ,sampler⟩:=uniform_physical_sampler e H
  refine ⟨J,hJ,?_⟩;intro L ε δ B μ hd d1 b0 mpos
  obtain ⟨M,hM,cap⟩:=R.window_weight_budget L ε B
  let nC:ℝ:=H.count
  let nI:ℝ:=Fintype.card I
  let U:ℝ:=1+nC*M*(1+nI)
  have c0:0≤nC:=by dsimp [nC];positivity
  have i0:0≤nI:=by dsimp [nI];positivity
  have up:0<U:=by dsimp [U];positivity
  let η:=μ/(2*U)
  have η0:0<η:=by dsimp [η];positivity
  have small:U*η<μ:=by dsimp [η];field_simp [up.ne'];linarith
  have a1:nC*M≤U:=by dsimp [U];nlinarith [mul_nonneg (mul_nonneg c0 hM.le) i0]
  have a2:nC*M*(1+nI)≤U:=by dsimp [U];linarith
  obtain ⟨Z,sm,Lb,ok⟩:=sampler δ hd d1 B b0 η η0
  refine ⟨Z,sm,Lb,?_,?_⟩
  · intro z α hx
    exact (R.real_value_error e L ε δ B η M Z ok hM.le η0.le z hx (fun c=>(cap z c α hx).1)).trans_lt
      ((mul_le_mul_of_nonneg_right a1 η0.le).trans_lt small)
  · intro z D t hx
    exact (R.real_gradient_error e L ε δ B η M Z ok hd hM.le η0.le z D t hx (fun c=>cap z c _ hx.1)).trans_lt
      ((mul_le_mul_of_nonneg_right a2 η0.le).trans_lt small)

#print axioms weighted_sampler
end Release007.Graded.RareAtlas