import Release007.AnalyticDirichletBridge
/-! # The missing zero-*total*-shape Beta boundary
The earlier weak-face theorem keeps the total shape positive.  Here that total
tends to zero, and the limit is a mixture of the two endpoint atoms, not
another proper Beta law.  Both the mean and the total may vary together. -/
noncomputable section
open Set Filter MeasureTheory Polynomial
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic

def blendLaw {X : Type*} [MeasurableSpace X] (u : unitInterval) (μ ν : ProbabilityMeasure X) :
    ProbabilityMeasure X := by
  let p := ENNReal.ofReal (u:ℝ);let q := ENNReal.ofReal (1-(u:ℝ))
  refine ⟨p • (μ:Measure X)+q • (ν:Measure X),⟨?_⟩⟩
  simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,p,q]
  rw [←ENNReal.ofReal_add u.2.1 (sub_nonneg.2 u.2.2)]
  simp

theorem blend_integral {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (u : unitInterval) (μ ν : ProbabilityMeasure X) (F : C(X,ℝ)) :
    ∫x,F x ∂(blendLaw u μ ν:Measure X)=
      (u:ℝ)*(∫x,F x ∂(μ:Measure X))+(1-(u:ℝ))*(∫x,F x ∂(ν:Measure X)) := by
  change ∫x,F x ∂(ENNReal.ofReal (u:ℝ) • (μ:Measure X)+ENNReal.ofReal (1-(u:ℝ)) • (ν:Measure X))=_
  rw [integral_add_measure ((compact_integrable F _).smul_measure ENNReal.ofReal_ne_top)
    ((compact_integrable F _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure]
  simp [ENNReal.toReal_ofReal u.2.1,ENNReal.toReal_ofReal (sub_nonneg.2 u.2.2)]

theorem rise_head (x : ℝ) (n : ℕ) : rise x (n+1)=x*rise (x+1) n := by
  induction n with
  | zero=>simp [rise]
  | succ n ih=>
    rw [rise,ih]
    simp only [rise,Nat.cast_succ];ring

private theorem beta_pow_small {J : Type*} {l : Filter J} (t : J→ℝ) (u : J→unitInterval)
    (u₀ : unitInterval) (ht : ∀j,0<t j) (hl : Tendsto t l (𝓝 0)) (hU : Tendsto u l (𝓝 u₀)) (k : ℕ) :
    Tendsto (fun j=>∫v : unitInterval,(v:ℝ)^k ∂closedBeta (t j*(u j:ℝ)) (t j*(1-(u j:ℝ)))) l
      (𝓝 ((u₀:ℝ)*1^k+(1-(u₀:ℝ))*0^k)) := by
  have hu := continuous_subtype_val.continuousAt.tendsto.comp hU
  have total (j) : t j*(u j:ℝ)+t j*(1-(u j:ℝ))=t j := by ring
  have val (j) := closedBeta_pow (mul_nonneg (ht j).le (u j).2.1)
      (mul_nonneg (ht j).le (sub_nonneg.2 (u j).2.2)) (by rw [total];exact ht j) k
  cases k with
  | zero=>
    simp only [pow_zero,mul_one,add_sub_cancel]
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l))
  | succ n=>
    have hden : rise 1 n≠0:=(rise_pos one_pos n).ne'
    have h1 : Tendsto (fun j=>t j*(u j:ℝ)+1) l (𝓝 1) := by simpa using (hl.mul hu).add_const 1
    have h2 : Tendsto (fun j=>t j+1) l (𝓝 1) := by simpa using hl.add_const 1
    have h := hu.mul ((((rise_continuous n).continuousAt.tendsto.comp h1).div
      ((rise_continuous n).continuousAt.tendsto.comp h2) hden))
    simp only [div_self hden,mul_one] at h
    simp only [one_pow,mul_one,zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero]
    apply h.congr'
    filter_upwards with j
    rw [val,total,rise_head,rise_head]
    change (u j:ℝ)*(rise (t j*(u j:ℝ)+1) n/rise (t j+1) n)=_
    field_simp [(ht j).ne',(rise_pos (show 0<t j+1 by linarith [ht j]) n).ne'] <;> ring

private theorem beta_poly_small {J : Type*} {l : Filter J} (t : J→ℝ) (u : J→unitInterval)
    (u₀ : unitInterval) (ht : ∀j,0<t j) (hl : Tendsto t l (𝓝 0)) (hU : Tendsto u l (𝓝 u₀)) (P : ℝ[X]) :
    Tendsto (fun j=>∫v : unitInterval,P.eval (v:ℝ) ∂closedBeta (t j*(u j:ℝ)) (t j*(1-(u j:ℝ)))) l
      (𝓝 ((u₀:ℝ)*P.eval 1+(1-(u₀:ℝ))*P.eval 0)) := by
  let ν (j) := closedBeta (t j*(u j:ℝ)) (t j*(1-(u j:ℝ)))
  have poly (j:J) : (∫v : unitInterval,P.eval (v:ℝ) ∂ν j)=∑i∈P.support,P.coeff i*∫v : unitInterval,(v:ℝ)^i ∂ν j := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum]
    rw [integral_finset_sum];swap
    · intro i _
      exact compact_integrable (⟨(fun v : unitInterval=>P.coeff i*(v:ℝ)^i),by fun_prop⟩) _
    simp_rw [integral_const_mul]
  have target : (u₀:ℝ)*P.eval 1+(1-(u₀:ℝ))*P.eval 0=
      ∑i∈P.support,P.coeff i*((u₀:ℝ)*1^i+(1-(u₀:ℝ))*0^i) := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  change Tendsto (fun j=>∫v : unitInterval,P.eval (v:ℝ) ∂ν j) _ _
  simp_rw [poly];rw [target]
  exact tendsto_finset_sum _ (fun i _=>tendsto_const_nhds.mul (beta_pow_small t u u₀ ht hl hU i))

/-- At zero total concentration, the weak law is the two point masses with
the limiting mean as weight. This includes u₀=0 or 1 and moving u. -/
theorem probBeta_zero_total {J : Type*} {l : Filter J} (t : J→ℝ) (u : J→unitInterval)
    (u₀ : unitInterval) (ht : ∀j,0<t j) (hl : Tendsto t l (𝓝 0)) (hU : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun j=>probBeta (t j*(u j:ℝ)) (t j*(1-(u j:ℝ)))) l
      (𝓝 (blendLaw u₀ (pointLaw 1) (pointLaw 0))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let F:=f.toContinuousMap
  let μ:=blendLaw u₀ (pointLaw (1:unitInterval)) (pointLaw 0)
  let ν (j) := closedBeta (t j*(u j:ℝ)) (t j*(1-(u j:ℝ)))
  change Tendsto (fun j=>∫x,F x ∂ν j) l (𝓝 (∫x,F x ∂(μ:Measure unitInterval)))
  rw [Metric.tendsto_nhds];intro ε hε
  obtain ⟨P,hP⟩:=exists_polynomial_near_continuousMap 0 1 F (ε/3) (by linarith)
  let F' := P.toContinuousMapOn (Icc (0:ℝ) 1)
  have near (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
      |(∫x,F' x ∂ρ)-(∫x,F x ∂ρ)|<ε/3 := (integral_uniform_bound ρ F' F).trans_lt hP
  have lhs : ∫x,F' x ∂(μ:Measure unitInterval)=(u₀:ℝ)*P.eval 1+(1-(u₀:ℝ))*P.eval 0 := by
    rw [blend_integral];simp [pointLaw,F']
  have hp:=Metric.tendsto_nhds.1 (beta_poly_small t u u₀ ht hl hU P) (ε/3) (by linarith)
  filter_upwards [hp] with j hj
  rw [Real.dist_eq] at hj ⊢
  rw [←lhs] at hj
  change |(∫x,F' x ∂ν j)-(∫x,F' x ∂(μ:Measure unitInterval))|<ε/3 at hj
  have hn := near (ν j);have hm := near (μ:Measure unitInterval)
  exact abs_lt.2 ⟨by linarith [(abs_lt.1 hn).2,(abs_lt.1 hm).1,(abs_lt.1 hj).1],
    by linarith [(abs_lt.1 hn).1,(abs_lt.1 hm).2,(abs_lt.1 hj).2]⟩

#print axioms probBeta_zero_total
end Release007.Analytic