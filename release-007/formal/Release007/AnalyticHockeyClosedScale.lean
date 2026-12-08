import Release007.AnalyticHockeyClosedContinuous
import Release007.AnalyticHockeyCoarse
import Release007.AnalyticHockeySector
/-! # Homogeneity and global trace-column envelope on the entire closed simplex -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Hockey
open QuantumHinge
attribute [local irreducible] moment curve mellin profile closedProfile
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
theorem simplex_interior_limit (n:ℕ) (u:Fin (n+1)→ℝ) (hu:∀i,0≤u i) (hs:∑i,u i=1) :
    ∃v:ℕ→Fin (n+1)→ℝ,(∀k i,0<v k i) ∧ (∀k,∑i,v k i=1) ∧ ∀i,Tendsto (fun k=>v k i) atTop (𝓝 (u i)):=by
  let s (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have pos (k:ℕ):0<s k:=by dsimp [s];positivity
  have hs0:Tendsto s atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let N:ℝ:=n+1
  have hN:0<N:=by dsimp [N];positivity
  let v (k:ℕ) (i:Fin (n+1)):=(u i+s k)/(1+s k*N)
  refine ⟨v,fun k i=>div_pos (add_pos_of_nonneg_of_pos (hu i) (pos k)) (by positivity),?_,?_⟩
  · intro k;dsimp [v];rw [←Finset.sum_div,Finset.sum_add_distrib,hs]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    rw [show ((n:ℝ)+1)*s k=s k*N from mul_comm _ _]
    exact div_self (by positivity)
  · intro i
    have D:=((tendsto_const_nhds (x:=1)).add (hs0.mul_const N))
    have T:=((tendsto_const_nhds (x:=u i)).add hs0).div D (by simp)
    change Tendsto (fun k=>v k i) atTop (𝓝 ((u i+0)/(1+0*N))) at T
    simpa only [add_zero,zero_mul,div_one] using T

theorem closed_limit_of_interior (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I)
    (hb:∀i,(B i).PosDef) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀i,0≤u i) (hs:∑i,u i=1)
    (v:ℕ→Fin (n+1)→ℝ) (hv:∀k i,0<v k i) (Tv:∀i,Tendsto (fun k=>v k i) atTop (𝓝 (u i))) :
    Tendsto (fun k=>profile A n B t (v k)) atTop (𝓝 (closedProfile A n B t u)):=by
  have h:=closed_tendsto n ha B hb (fun _:ℕ=>t) (fun _=>ht) ht tendsto_const_nhds v u
    (fun k i=>(hv k i).le) hu (by rw [hs];norm_num) Tv
  exact h.congr fun k=>closedProfile_interior n ha B hb ht (v k) (hv k)

theorem closed_scale (n:ℕ) {A:Mat I} (ha:A.PosDef) (B:Fin (n+1)→Mat I) (hb:∀i,(B i).PosDef)
    {a:ℝ} (hap:0<a) (c:Fin (n+1)→ℝ) (hc:∀i,0<c i) {t:ℝ} (ht:0<t)
    (u:Fin (n+1)→ℝ) (hu:∀i,0≤u i) (hs:∑i,u i=1) :
    closedProfile (a • A) n (fun i=>c i • B i) t u =
      a^(1+t)*(∏i,c i^(-(t*u i)))*closedProfile A n B t u:=by
  obtain ⟨v,hv,sumV,Tv⟩:=simplex_interior_limit n u hu hs
  have TL:=closed_limit_of_interior n (ha.smul hap) (fun i=>c i • B i) (fun i=>(hb i).smul (hc i)) ht u hu hs v hv Tv
  have TR:=closed_limit_of_interior n ha B hb ht u hu hs v hv Tv
  have Tp (i:Fin (n+1)):Tendsto (fun k=>c i^(-(t*v k i))) atTop (𝓝 (c i^(-(t*u i)))):=
    (Real.continuous_const_rpow (hc i).ne').continuousAt.tendsto.comp (((Tv i).const_mul t).neg)
  apply tendsto_nhds_unique TL
  apply ((tendsto_const_nhds (x:=a^(1+t))).mul (tendsto_finset_prod _ (fun i _=>Tp i))).mul TR |>.congr
  intro k
  have e:(∑j,t*v k j)=t:=by rw [←Finset.mul_sum,sumV,mul_one]
  simpa only [e,profile] using (profile_scale n (fun l=>t*v k l) c (fun l=>mul_pos ht (hv k l))
      hc B ha hap).symm

theorem closed_mass_envelope {K:Type*} [Fintype K] [Nonempty K] (H:K→Mat I) (h:∀i,(H i).PosDef) :
    ∃m C L:ℝ,0<m ∧ 0<C ∧ 0<L ∧ ∀a:K,∀n:ℕ,∀b:Fin (n+1)→K,∀t>0,
      ∀u:Fin (n+1)→ℝ,(∀i,0≤u i)→(∑i,u i=1)→
      m*Real.exp (-L*t)≤closedProfile (H a) n (H ∘ b) t u ∧ closedProfile (H a) n (H ∘ b) t u≤C*Real.exp (L*t) := by
  obtain ⟨m,C,L,hm,hC,hL,Hb⟩:=coarse_all_apex H h
  refine ⟨m,C,L,hm,hC,hL,?_⟩;intro a n b t ht u hu hs
  obtain ⟨v,hv,_,Tv⟩:=simplex_interior_limit n u hu hs
  have T:=closed_limit_of_interior n (h a) (H ∘ b) (fun i=>h (b i)) ht u hu hs v hv Tv
  exact ⟨ge_of_tendsto' T (fun k=>(Hb a n b t ht (v k) (hv k)).1),le_of_tendsto' T (fun k=>(Hb a n b t ht (v k) (hv k)).2)⟩

theorem closed_log_envelope {K:Type*} [Fintype K] [Nonempty K] (H:K→Mat I) (h:∀i,(H i).PosDef) :
    ∃C:ℝ,0<C ∧ ∀a:K,∀n:ℕ,∀b:Fin (n+1)→K,∀t>0,
      ∀u:Fin (n+1)→ℝ,(∀i,0≤u i)→(∑i,u i=1)→
        |Real.log (closedProfile (H a) n (H ∘ b) t u/oneColumn (H a) (H ∘ b) t u)|≤C*(1+t) :=by
  obtain ⟨m,M,L,hm,_,_,Hb⟩:=closed_mass_envelope H h
  obtain ⟨C,hC,Bd⟩:=one_column_log_envelope H h
  refine ⟨C,hC,?_⟩;intro a n b t ht u hu hs
  obtain ⟨v,hv,sv,Tv⟩:=simplex_interior_limit n u hu hs
  have T:=closed_limit_of_interior n (h a) (H ∘ b) (fun i=>h (b i)) ht u hu hs v hv Tv
  have T0:=tendsto_finset_sum Finset.univ (fun j:Fin (n+1)=>fun _=>(Tv j).mul_const (Real.log (H (b j)).trace.re))
  have Tu:Tendsto (fun k=>oneColumn (H a) (H ∘ b) t (v k)) atTop (𝓝 (oneColumn (H a) (H ∘ b) t u)):=
    Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1+t)*Real.log (H a).trace.re)).sub (T0.const_mul t))
  have nu:0<oneColumn (H a) (H ∘ b) t u:=Real.exp_pos _
  have pw:0<closedProfile (H a) n (H ∘ b) t u:=(mul_pos hm (Real.exp_pos _)).trans_le (Hb a n b t ht u hu hs).1
  have LL:=(Real.continuousAt_log (div_pos pw nu).ne').tendsto.comp (T.div Tu nu.ne')
  exact le_of_tendsto' LL.abs (fun k=>Bd a n b t ht (v k) (hv k) (sv k))

#print axioms closed_scale
#print axioms closed_log_envelope
end Release007.Analytic.Hockey