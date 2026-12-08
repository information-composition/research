import Release007.AnalyticDirichletZero
/-! # All finite Dirichlet zero-concentration limits, including moving faces
Uniform-in-direction sequential form: concentration t→0 and normalized
weights varying towards an arbitrary point of the closed simplex. The weak
limit is characterized by the exact vertex expectation for *every* continuous
function. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem mix_ends_integral (h : C(unitInterval×X,X)) (a:X) (hl : ∀y,h (0,y)=y) (hr : ∀y,h (1,y)=a)
    (u : unitInterval) (ν : ProbabilityMeasure X) (F : C(X,ℝ)) :
    ∫x,F x ∂(mixLaw h (blendLaw u (pointLaw (1:unitInterval)) (pointLaw (0:unitInterval))) ν:Measure X)=
      (u:ℝ)*F a+(1-(u:ℝ))*∫x,F x ∂(ν:Measure X) := by
  rw [integral_mix_tail]
  have val (y:X) : (∫x,F (h (x,y)) ∂(blendLaw u (pointLaw (1:unitInterval)) (pointLaw (0:unitInterval)):Measure unitInterval))=
      (u:ℝ)*F a+(1-(u:ℝ))*F y := by
    let V : C(unitInterval,ℝ) := ⟨fun x=>F (h (x,y)),F.continuous.comp (h.continuous.comp (continuous_id.prodMk continuous_const))⟩
    change (∫x,V x ∂(blendLaw u (pointLaw (1:unitInterval)) (pointLaw (0:unitInterval)):Measure unitInterval))=_
    rw [blend_integral];simp [pointLaw,V,hl,hr]
  simp_rw [val]
  rw [integral_add (integrable_const _) ((compact_integrable F _).const_mul _),integral_const_mul]
  simp
  exact integral_const_mul _ _

private theorem blend_one {Y : Type*} [MeasurableSpace Y] (μ ν : ProbabilityMeasure Y) : blendLaw 1 μ ν=μ := by
  apply Subtype.ext;change ENNReal.ofReal ((1:unitInterval):ℝ) • (μ:Measure Y)+
    ENNReal.ofReal (1-((1:unitInterval):ℝ)) • (ν:Measure Y)=_
  simp

theorem dirLaw_zero_total (mix : X→C(unitInterval×X,X)) (h₀ : ∀a y,mix a (0,y)=y)
    (h₁ : ∀a y,mix a (1,y)=a) (n:ℕ) {J : Type*} {l : Filter J}
    (t:J→ℝ) (u:J→Fin (n+1)→ℝ) (v : Fin (n+1)→X) (p : Fin (n+1)→ℝ)
    (ht:∀j,0<t j) (hu:∀j i,0<u j i) (hs:∀j,∑i,u j i=1) (hp:∀i,0≤p i)
    (hsp:∑i,p i=1) (T:Tendsto t l (𝓝 0)) (U:∀i,Tendsto (fun j=>u j i) l (𝓝 (p i))) :
    ∃ν : ProbabilityMeasure X,
      Tendsto (fun j=>dirLaw mix n (fun i=>t j*u j i) v) l (𝓝 ν) ∧
      ∀F:C(X,ℝ),(∫x,F x ∂(ν:Measure X))=∑i,p i*F (v i) := by
  induction n generalizing t with
  | zero=>
    refine ⟨pointLaw (v 0),tendsto_const_nhds,?_⟩
    intro F
    have hh : p 0=1 := by simpa using hsp
    simp [pointLaw,hh]
  | succ n ih=>
    let q (j:J):=∑i : Fin (n+1),u j i.succ
    let q₀ := ∑i : Fin (n+1),p i.succ
    have hq (j:J):0<q j:=Finset.sum_pos (fun i _=>hu j _) Finset.univ_nonempty
    have hq₀:0≤q₀:=Finset.sum_nonneg (fun i _=>hp _)
    have total (j:J):u j 0+q j=1 := by rw [←Fin.sum_univ_succ];exact hs j
    have total₀ : p 0+q₀=1:=by rw [←Fin.sum_univ_succ];exact hsp
    let f (j:J):unitInterval:=⟨u j 0,(hu j 0).le,by linarith [total j,hq j]⟩
    let f₀ : unitInterval:=⟨p 0,hp 0,by linarith⟩
    have TU : Tendsto f l (𝓝 f₀) := tendsto_subtype_rng.2 (U 0)
    have Tq : Tendsto q l (𝓝 q₀) := tendsto_finset_sum _ (fun i _=>U i.succ)
    have hb:=probBeta_zero_total t f f₀ ht T TU
    have hh (j:J) : t j*(1-(f j:ℝ))=∑i : Fin (n+1),t j*u j i.succ := by
      rw [←Finset.mul_sum];congr 1;change 1-u j 0=q j;linarith [total j]
    simp_rw [hh] at hb
    rcases hq₀.eq_or_lt with eq|pos
    · have v1 : f₀=1 := Subtype.ext (by change p 0=1; linarith)
      rw [v1,blend_one] at hb
      refine ⟨pointLaw (v 0),mixLaw_collapse (mix (v 0)) (v 0) (h₁ _) _ _ hb,?_⟩
      intro F
      have z (i : Fin (n+1)) : p i.succ=0:= (Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈Finset.univ)=>hp i.succ)).1 eq.symm i (Finset.mem_univ _)
      have head : p 0=1 := by linarith
      simp [pointLaw,Fin.sum_univ_succ,z,head]
    · let t' (j:J):=t j*q j
      let u' (j:J) (i:Fin (n+1)):=u j i.succ/q j
      let p' (i:Fin (n+1)):=p i.succ/q₀
      have t'pos (j:J):0<t' j:=mul_pos (ht j) (hq j)
      have u'pos (j:J) (i:Fin (n+1)):0<u' j i:=div_pos (hu _ _) (hq j)
      have sum' (j:J):(∑i,u' j i)=1:=by simp only [u',←Finset.sum_div];exact div_self (hq j).ne'
      have p'non (i:Fin (n+1)):0≤p' i:=div_nonneg (hp _) pos.le
      have p'sum:(∑i,p' i)=1:=by simp only [p',←Finset.sum_div];exact div_self pos.ne'
      obtain ⟨ν,hν,hi⟩:=ih t' u' (fun i=>v i.succ) p' t'pos u'pos sum' p'non p'sum
        (by simpa [t'] using T.mul Tq) (fun i=>(U i.succ).div Tq pos.ne')
      have weights (j:J) (i:Fin (n+1)) : t' j*u' j i=t j*u j i.succ := by
        dsimp [t',u'];field_simp [(hq j).ne'] <;> ring
      simp_rw [weights] at hν
      refine ⟨mixLaw (mix (v 0)) (blendLaw f₀ (pointLaw 1) (pointLaw 0)) ν,
        (mixLaw_cont (mix (v 0))).continuousAt.tendsto.comp (hb.prodMk_nhds hν),?_⟩
      intro F;rw [mix_ends_integral _ _ (h₀ _) (h₁ _),hi,Fin.sum_univ_succ (fun i=>p i*F (v i))]
      change p 0*F (v 0)+(1-p 0)*_=_
      rw [show 1-p 0=q₀ by linarith,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl;intro i _
      dsimp only [p'];field_simp [pos.ne'] <;> ring

#print axioms dirLaw_zero_total
end Release007.Analytic