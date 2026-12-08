import Release007.HarmonicRawCompact
/-! # Tropical strictness on the compact entire exterior yields a uniform lower exponential rate -/
noncomputable section
open scoped BigOperators Pointwise
open Set
namespace Release007.StrictRaw
open Harmonic
variable {I X Y:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def hill (p:Table I X) (β:I→ℝ):ℝ:=Finset.univ.sup' Finset.univ_nonempty (Graded.score β p)
theorem hill_continuous (p:Table I X) : Continuous (hill p):=by unfold hill Graded.score;fun_prop
theorem hill_bound (p:Table I X) (β:I→ℝ) (x:X):Graded.score β p x≤hill p β:=Finset.le_sup' _ (Finset.mem_univ x)
theorem hill_attained (p:Table I X) (β:I→ℝ):∃x:X,hill p β=Graded.score β p x:=by
  obtain ⟨x,_,e⟩:=Finset.exists_mem_eq_sup' (s:=(Finset.univ:Finset X)) Finset.univ_nonempty (Graded.score β p)
  exact ⟨x,e⟩

theorem hill_margin (p:Table I X) (q:Table I Y) (h:Tropical p q):
    ∃e:ℝ,0<e ∧ ∀β∈exteriorDirections I,e≤hill p β-hill q β:=by
  by_cases he:(exteriorDirections I).Nonempty
  · obtain ⟨v,hv,hm⟩:=exterior_compact.exists_isMinOn he ((hill_continuous p).sub (hill_continuous q)).continuousOn
    obtain ⟨y,hy⟩:=hill_attained q v
    obtain ⟨x,hx⟩:=h v hv y
    exact ⟨_,sub_pos.mpr (hy ▸ hx.trans_le (hill_bound p v x)),fun β hβ=>hm hβ⟩
  · exact ⟨1,zero_lt_one,fun β hβ=>False.elim (he ⟨β,hβ⟩)⟩

theorem moment_ray (p:Table I X) (hp:Positive p) (D:ExteriorData I) (t:ℝ):
    Analytic.moment p (ray D t)=∑x,p D.apex x*Real.exp (t*Graded.score (dir D) p x):=by
  change ∑x,Real.exp (∑i,(Analytic.vertex D.apex i+t*dir D i)*Real.log (p i x))=_
  simp only [Graded.score,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum,
    Analytic.vertex,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Real.exp_add,Real.exp_log (hp _ _)]

theorem moment_upper (p:Table I X) (hp:Positive p) (D:ExteriorData I) (t:ℝ) (ht:0≤t):
    Analytic.moment p (ray D t)≤mass p D.apex*Real.exp (t*hill p (dir D)):=by
  rw [moment_ray p hp,mass,Finset.sum_mul]
  apply Finset.sum_le_sum;intro x _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hill_bound p _ x) ht)) (hp _ _).le

theorem moment_lower (p:Table I X) (hp:Positive p) (c:ℝ) (hc:∀i x,c≤p i x) (D:ExteriorData I) (t:ℝ):
    c*Real.exp (t*hill p (dir D))≤Analytic.moment p (ray D t):=by
  rw [moment_ray p hp]
  obtain ⟨x,hx⟩:=hill_attained p (dir D)
  rw [hx]
  exact (mul_le_mul_of_nonneg_right (hc D.apex x) (Real.exp_pos _).le).trans
    (Finset.single_le_sum (f:=fun y=>p D.apex y*Real.exp (t*Graded.score (dir D) p y))
       (fun y _=>mul_nonneg (hp D.apex y).le (Real.exp_pos _).le) (Finset.mem_univ x))

theorem uniform_tail (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (h:Tropical p q):
    ∃(T C:ℝ),1≤T ∧ 0≤C ∧ ∀D:ExteriorData I,∀t≥T,Real.exp (-C*t)≤gap p q (ray D t):=by
  obtain ⟨z,_,hz⟩:=Finset.univ.exists_min_image (fun z:I×X=>p z.1 z.2) Finset.univ_nonempty
  let c:=p z.1 z.2
  have cp:0<c:=hp _ _
  have cm (i x):c≤p i x:=hz (i,x) (Finset.mem_univ _)
  obtain ⟨i₀,_,hi₀⟩:=Finset.univ.exists_max_image (mass q) Finset.univ_nonempty
  let M:=mass q i₀
  have Mp:0<M:=Finset.sum_pos (fun y _=>hq i₀ y) Finset.univ_nonempty
  obtain ⟨γ,hγ,hγ'⟩:=hill_margin p q h
  obtain ⟨m,hm⟩:=exterior_compact.bddBelow_image (hill_continuous p).continuousOn
  let D₀:=Real.log (c/2)
  let L:=min 0 D₀
  let m₀:=min 0 m
  let T:=max 1 (Real.log (2*M/c)/γ)
  have htone:1≤T:=le_max_left _ _
  have hC:0≤ -(m₀+L):=by have e:m₀≤0:=min_le_left _ _;have f:L≤0:=min_le_left _ _;linarith
  refine ⟨T,-(m₀+L),htone,hC,?_⟩
  intro D t ht
  let β:=dir D
  have vb:β∈exteriorDirections I:=dir_mem D
  have t1:1≤t:=htone.trans ht
  have ht0:0≤t:=by linarith
  have g:=hγ' _ vb
  have mp:m≤hill p β:=hm (Set.mem_image_of_mem _ vb)
  have rt:Real.log (2*M/c)≤t*γ:=(div_le_iff₀ hγ).mp ((le_max_right _ _).trans ht)
  have hpRat:0<2*M/c:=by positivity
  have hratio:2*M/c≤Real.exp (t*(hill p β-hill q β)):=by
    rw [←Real.exp_log hpRat]
    exact Real.exp_le_exp.mpr (rt.trans (mul_le_mul_of_nonneg_left g ht0))
  have e:M*Real.exp (t*hill q β)≤(c/2)*Real.exp (t*hill p β):=by
    rw [mul_sub,Real.exp_sub] at hratio
    have hx:=(div_le_div_iff₀ cp (Real.exp_pos (t*hill q β))).mp hratio
    linarith
  have l:=moment_lower p hp c cm D t
  have u:=moment_upper q hq D t ht0
  have mQ:mass q D.apex≤M:=hi₀ _ (Finset.mem_univ _)
  have qq:Analytic.moment q (ray D t)≤(c/2)*Real.exp (t*hill p β):=
    u.trans ((mul_le_mul_of_nonneg_right mQ (Real.exp_pos _).le).trans e)
  have lower:(c/2)*Real.exp (t*hill p β)≤gap p q (ray D t):=by
    change _≤Analytic.moment p (ray D t)-Analytic.moment q (ray D t)
    change c*Real.exp (t*hill p β)≤_ at l
    linarith
  apply le_trans _ lower
  have em:m₀≤hill p β:=(min_le_right _ _).trans mp
  have el:L≤D₀:=min_le_right _ _
  have ez:L≤0:=min_le_left _ _
  calc
    _ ≤ Real.exp (D₀+t*hill p β):=by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr em),mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t1) ez]
    _ = _:=by rw [Real.exp_add,show Real.exp D₀=c/2 from Real.exp_log (by positivity)]

/-- A uniform true lower exponential bound, from the raw mass, strict finite orders and tropical
inequality alone. Together with the central bound this yields one finite spreading power. -/
theorem all_gap_bounds (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (hm:∀i,mass p i-mass q i=1) (he:ExteriorMoments p q) (ht:Tropical p q):
    ∃C:ℝ,0≤C ∧ (∀α∈stdSimplex ℝ I,∀a:I,gap p q α≤Real.exp (C*(1-α a))) ∧
      ∀D:ExteriorData I,∀t>0,Real.exp (-C*t)≤gap p q (ray D t):=by
  obtain ⟨c,hc,central,small⟩:=near_vertex_bounds p q hp hq hm
  obtain ⟨T,c₂,hT,h₂,large⟩:=uniform_tail p q hp hq ht
  have pos:0<1/(2*c):=by apply one_div_pos.mpr;linarith
  obtain ⟨c₁,h₁,middle⟩:=band_lower p q he (T:=T) pos
  let C:=2*c+c₁+c₂
  have c0:0≤C:=by unfold C;linarith
  refine ⟨C,c0,?_,?_⟩
  · intro α hα a
    exact (central α hα a).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold C;linarith)
      (sub_nonneg.mpr (mem_Icc_of_mem_stdSimplex hα a).2)))
  · intro D t ht'
    by_cases el:t≤1/(2*c)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold C;linarith:-C≤-(2*c)) ht'.le)).trans
        (small D t ht' el)
    by_cases eh:T≤t
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold C;linarith:-C≤-c₂) ht'.le)).trans (large D t eh)
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold C;linarith:-C≤-c₁) ht'.le)).trans
        (middle D t ⟨(lt_of_not_ge el).le,(lt_of_not_ge eh).le⟩)

end Release007.StrictRaw

