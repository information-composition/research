import Release007.AnalyticHockeySimplex
/-! # Coarse exponential envelope uniform across arbitrary apex/active lists.
No finite measurement required. Sufficient in a two-margin separator proof
that chooses the rare-to-bulk gap arbitrarily large. -/
set_option maxHeartbeats 1200000
noncomputable section
open Matrix Set MeasureTheory
open scoped Release007.Analytic.QuantumHinge.MatrixMeasure BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge
variable {I K:Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [Nonempty K]

attribute [local irreducible] profile moment curve mellin

theorem uniform_ray_budgets (H:K→Mat I) (h:∀i,(H i).PosDef) :
    ∃m M:ℝ,0<m ∧ 0<M ∧ (∀a:K,∀v:UnitRay I,m≤rayValue (H a) v) ∧
      ∀a:K,∀v:UnitRay I,rayValue (H a) v≤M :=by
  classical
  choose m low below using fun i:K=>ray_uniform_floor (h i)
  let M (i:K):=entryBudget (H i)+1
  obtain ⟨i,_,min⟩:=Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  obtain ⟨j,_,max⟩:=Finset.exists_max_image Finset.univ M Finset.univ_nonempty
  refine ⟨m i,M j,low _,?_,fun z v=>(min z (Finset.mem_univ _)).trans ?_,fun z v=>((le_abs_self _).trans (ray_upper_budget _ _)).trans ?_⟩
  · dsimp [M];linarith [entryBudget_nonneg (H j)]
  · exact below z v
  · exact (le_add_of_nonneg_right zero_le_one).trans (max z (Finset.mem_univ _))

theorem coarse_all_apex (H:K→Mat I) (h:∀i,(H i).PosDef) :
    ∃m C L:ℝ,0<m ∧ 0<C ∧ 0<L ∧ ∀a:K,∀n:ℕ,∀b:Fin (n+1)→K,∀t>0,
      ∀u:Fin (n+1)→ℝ,(∀i,0<u i)→
        m*Real.exp (-L*t)≤profile (H a) n (H ∘ b) t u ∧
        profile (H a) n (H ∘ b) t u≤C*Real.exp (L*t) :=by
  classical
  obtain ⟨m,M,hm,hM,floor,cap⟩:=uniform_ray_budgets H h
  let R:=(M+1)/m+1
  have hr:1<R:=by dsimp [R];linarith [div_pos (by linarith : 0<M+1) hm]
  have hr':0<R:=by linarith
  have c:R*m≥M:=by dsimp [R];rw [add_mul,div_mul_cancel₀ _ hm.ne',one_mul];linarith
  let C:=∑i,(H i).trace.re
  have hC:0<C:=Finset.sum_pos (fun i _=>(Complex.pos_iff.mp (h i).trace_pos).1) Finset.univ_nonempty
  refine ⟨m,C,Real.log R,hm,hC,Real.log_pos hr,?_⟩
  intro a n b t ht u hu
  let B:=H ∘ b
  let μ:Measure (Simplex n):=simplexLaw n (fun j=>t*u j)
  let F:=testMap n (h a) B (fun j=>h (b j)) ht
  rw [profile_eq_law n (h a) B (fun j=>h (b j)) ht u hu]
  have sides (x:Simplex n) (v:UnitRay I):
      m≤rayValue (mixLinear B x.1) v ∧ rayValue (mixLinear B x.1) v≤M:=by
    change m≤rayValue (∑i,x.1 i • B i) v ∧ rayValue (∑i,x.1 i • B i) v≤M
    have eq:rayValue (∑i,x.1 i • B i) v=∑i,x.1 i*rayValue (B i) v:=by
      change rayLinear v (∑i,x.1 i • B i)=_
      rw [map_sum];simp only [map_smul,smul_eq_mul];rfl
    rw [eq]
    constructor
    · calc m=∑i,x.1 i*m:=by rw [←Finset.sum_mul,x.2.2,one_mul]
           _≤_:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (floor (b i) v) (x.2.1 i))
    · calc _≤∑i,x.1 i*M:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (cap (b i) v) (x.2.1 i))
           _=M:=by rw [←Finset.sum_mul,x.2.2,one_mul]
  have up (x:Simplex n):F x≤C*Real.exp (Real.log R*t):=by
    have hd:=mix_pd n (B:=B) (fun j=>h (b j)) x
    have le:H a≤R • mixLinear B x.1:=ray_order (h a).1 hd.1 fun v=>(cap a v).trans (c.trans (mul_le_mul_of_nonneg_left (sides x v).1 hr'.le))
    have v:=moment_order_upper (h a) hd ht hr' le
    rw [Real.rpow_def_of_pos hr'] at v
    exact v.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _=>(Complex.pos_iff.mp (h i).trace_pos).1.le) (Finset.mem_univ a)) (Real.exp_pos _).le)
  have dn (x:Simplex n):m*Real.exp (-Real.log R*t)≤F x:=by
    let v:UnitRay I:=Classical.arbitrary _
    have hd:=mix_pd n (B:=B) (fun j=>h (b j)) x
    have hq:R⁻¹≤rayValue (H a) v/rayValue (mixLinear B x.1) v:=by
      rw [le_div_iff₀ (ray_pos hd v),←div_eq_inv_mul,div_le_iff₀ hr']
      exact (sides x v).2.trans (c.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (floor a v) hr'.le))
    have le:=Real.rpow_le_rpow (inv_nonneg.2 hr'.le) hq ht.le
    rw [Real.rpow_def_of_pos (inv_pos.2 hr'),Real.log_inv] at le
    exact (mul_le_mul (floor a v) le (Real.exp_pos _).le (ray_pos (h a) _).le).trans (moment_ray_lower (h a) hd ht v)
  exact ⟨(by simpa using integral_mono (μ:=μ) (integrable_const _) (compact_integrable F μ) dn),
    (by simpa using integral_mono (μ:=μ) (compact_integrable F μ) (integrable_const _) up)⟩

def oneColumn {J:Type*} [Fintype J] (A:Mat I) (B:J→Mat I) (t:ℝ) (u:J→ℝ) :=
  Real.exp ((1+t)*Real.log A.trace.re-t*∑j,u j*Real.log (B j).trace.re)

theorem one_column_log_envelope (H:K→Mat I) (h:∀i,(H i).PosDef) :
    ∃C:ℝ,0<C ∧ ∀a:K,∀n:ℕ,∀b:Fin (n+1)→K,∀t>0,
      ∀u:Fin (n+1)→ℝ,(∀i,0<u i)→(∑i,u i=1)→
        |Real.log (profile (H a) n (H ∘ b) t u/oneColumn (H a) (H ∘ b) t u)|≤C*(1+t) :=by
  classical
  obtain ⟨m,M,L,hm,hM,hL,bounds⟩:=coarse_all_apex H h
  let K₀:=∑i,|Real.log (H i).trace.re|
  have k:0≤K₀:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have kth (i:K):|Real.log (H i).trace.re|≤K₀:=Finset.single_le_sum (f:=fun j:K=>|Real.log (H j).trace.re|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
  let C:=|Real.log m|+|Real.log M|+L+2*K₀+1
  have hc:0<C:=by dsimp [C];positivity
  refine ⟨C,hc,?_⟩
  intro a n b t ht u hu su
  obtain ⟨lo,up⟩:=bounds a n b t ht u hu
  let M':=profile (H a) n (H ∘ b) t u
  have mp:0<M':=(mul_pos hm (Real.exp_pos _)).trans_le lo
  have zl:=Real.log_le_log (mul_pos hm (Real.exp_pos _)) lo
  have zu:=Real.log_le_log mp up
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne',Real.log_exp] at zl
  rw [Real.log_mul hM.ne' (Real.exp_pos _).ne',Real.log_exp] at zu
  have abslog:|Real.log M'|≤|Real.log m|+|Real.log M|+L*t:=by
    apply abs_le.2;constructor <;> dsimp [M'] <;> linarith [neg_abs_le (Real.log m),le_abs_self (Real.log M),
      abs_nonneg (Real.log m),abs_nonneg (Real.log M)]
  have avg:|∑j,u j*Real.log (H (b j)).trace.re|≤K₀:=calc
    _≤∑j,|u j*Real.log (H (b j)).trace.re|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j,u j*K₀:=by
      apply Finset.sum_le_sum;intro j _;rw [abs_mul,abs_of_pos (hu j)];exact mul_le_mul_of_nonneg_left (kth _) (hu j).le
    _=K₀:=by rw [←Finset.sum_mul,su,one_mul]
  change |Real.log (M'/Real.exp _)|≤_
  rw [Real.log_div mp.ne' (Real.exp_pos _).ne',Real.log_exp]
  calc
    _≤|Real.log M'|+(|(1+t)*Real.log (H a).trace.re|+|t*∑j,u j*Real.log (H (b j)).trace.re|):=by
      let y:=(1+t)*Real.log (H a).trace.re
      let z:=t*∑j,u j*Real.log (H (b j)).trace.re
      change |Real.log M'-(y-z)|≤|Real.log M'|+(|y|+|z|)
      exact (abs_sub _ (y-z)).trans (add_le_add_right (abs_sub y z) _)
    _≤(|Real.log m|+|Real.log M|+L*t)+((1+t)*K₀+t*K₀):=by
      rw [abs_mul,abs_mul,abs_of_pos (show 0<1+t from by linarith),abs_of_pos ht]
      exact add_le_add abslog (add_le_add (mul_le_mul_of_nonneg_left (kth a) (by linarith)) (mul_le_mul_of_nonneg_left avg ht.le))
    _≤C*(1+t):=by
      dsimp [C]
      nlinarith [mul_nonneg (abs_nonneg (Real.log m)) ht.le,mul_nonneg (abs_nonneg (Real.log M)) ht.le,
        mul_nonneg hL.le ht.le,mul_nonneg k ht.le,abs_nonneg (Real.log m),abs_nonneg (Real.log M)]

#print axioms one_column_log_envelope
end Release007.Analytic.Hockey