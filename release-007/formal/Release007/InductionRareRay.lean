import Release007.InductionRareTranslate
import Release007.AnalyticExterior
/-! Actual apex-normalized exterior directions and finite rare-source surplus
for the *same* partial maps and positive row arrays. Binary boundary directions
are included; empty residual targets require no nonempty instance. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open Set Metric Induction Harmonic StrictRaw
open scoped BigOperators InnerProductSpace Pointwise
set_option maxHeartbeats 900000
attribute [local instance] Classical.propDecidable
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)

theorem normalize_apex (D:ExteriorData I):∃x∈exterior I,∃s:ℝ,1≤s ∧ ∀i,dir D i=s*x i:=by
  let b:E (I:=I):=WithLp.toLp 2 (dir D)
  let s:=‖b‖
  have ha:b D.apex=1:=dir_apex D
  have hs:1≤s:=by simpa only [ha,Real.norm_eq_abs,abs_one] using PiLp.norm_apply_le b D.apex
  have ps:0<s:=lt_of_lt_of_le zero_lt_one hs
  let x:E (I:=I):=s⁻¹ • b
  have hx(i:I):x i=s⁻¹*dir D i:=rfl
  have xn:‖x‖=1:=by rw [show x=s⁻¹ • b from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ps)];exact inv_mul_cancel₀ ps.ne'
  have xs:(∑i,x i)=0:=by simp only [hx,←Finset.mul_sum,dir_sum,mul_zero]
  have xneg(i:I)(hi:i≠D.apex):x i≤0:=by
    rw [hx];apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ps.le)
    simp only [dir,Pi.sub_apply,ExteriorLayout.spike,if_neg hi,zero_sub,neg_nonpos];exact D.nonneg i
  exact ⟨x,⟨xn,xs,D.apex,xneg⟩,s,hs,fun i=>by rw [hx,←mul_assoc,mul_inv_cancel₀ ps.ne',one_mul]⟩

theorem score_homogeneous {T:Type*} (row:Table I T) (u:T) (β:I→ℝ) (x:E (I:=I)) (s:ℝ) (he:∀i,β i=s*x i):
    score β row u=s*score (coords x) row u:=by
  simp only [score,he,mul_assoc,Finset.mul_sum,coords]

theorem apex_margins (hp:Positive P) (hq:Positive Q) (M:ℝ):
    ∃L:ℝ,0<L ∧ ∃g:ℝ,0<g ∧ ∀(D:ExteriorData I) (z:Z (V:=V)),∃u:R.allSrc z,
      M<score (dir D) (R.shiftedSource L z) u ∧
      ∀y:R.allTgt z,g+score (dir D) (R.shiftedTarget L z) y≤score (dir D) (R.shiftedSource L z) u:=by
  obtain ⟨L,hL,g,hg,mar⟩:=R.two_margins hp hq (max M 0)
  refine ⟨L,hL,g,hg,?_⟩
  intro D z
  obtain ⟨x,hx,s,hs,he⟩:=normalize_apex D
  obtain ⟨u,hu,hb⟩:=mar x hx z
  have ps:0≤s:=le_trans zero_le_one hs
  refine ⟨u,?_,?_⟩
  · rw [score_homogeneous _ _ _ _ _ he]
    have p0:0≤score (coords x) (R.shiftedSource L z) u:=(le_max_right _ _).trans hu.le
    have eu:=mul_le_mul_of_nonneg_right hs p0
    linarith only [eu,hu,le_max_left M 0]
  · intro y;rw [score_homogeneous _ _ _ _ _ he,score_homogeneous _ _ _ _ _ he]
    have hh:=mul_le_mul_of_nonneg_left (hb y) ps
    have pg:=mul_le_mul_of_nonneg_right hs hg.le
    rw [mul_add] at hh;linarith only [pg,hh]

/-- True residual rare moment before applying the common scalar ε. -/
def rareGap (L:ℝ) (z:Z (V:=V)) (α:I→ℝ):ℝ:=
   Analytic.moment (R.shiftedSource L z) α-Analytic.moment (R.shiftedTarget L z) α

theorem every_ray {T:Type*} [Fintype T] (p:Table I T) (hp:Positive p) (D:ExteriorData I) (t:ℝ):
    Analytic.moment p (ray D t)=∑x,p D.apex x*Real.exp (t*score (dir D) p x):=by
  change ∑x,Real.exp (∑i,(Analytic.vertex D.apex i+t*dir D i)*Real.log (p i x))=_
  simp only [score,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum,
    Analytic.vertex,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Real.exp_add,Real.exp_log (hp _ _)]

theorem amplitude_bounds (hp:Positive P) (hq:Positive Q) (L:ℝ):
    ∃c:ℝ,0<c ∧ (∀z i u,c≤R.shiftedSource L z i u) ∧ ∃C:ℝ,0≤C ∧ ∀z i,mass (R.shiftedTarget L z) i≤C:=by
  classical
  let f:=fun (u:Σz:Z (V:=V),I×R.allSrc z)=>R.shiftedSource L u.1 u.2.1 u.2.2
  obtain ⟨c,hc,h⟩:=RareBounds.finite_lower f (fun u=>R.source_shift_pos hp L _ _ _)
  let T:=fun (u:Z (V:=V)×I)=>mass (R.shiftedTarget L u.1) u.2
  refine ⟨c,hc,fun z i u=>h ⟨z,i,u⟩,∑v,|T v|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro z i
  exact (le_abs_self (T (z,i))).trans (Finset.single_le_sum (f:=fun v=>|T v|) (fun _ _=>abs_nonneg _) (Finset.mem_univ (z,i)))

theorem surplus (hp:Positive P) (hq:Positive Q) (M:ℝ):
    ∃L:ℝ,0<L ∧ ∃g:ℝ,0<g ∧ ∃c:ℝ,0<c ∧ ∃T:ℝ,1≤T ∧
    (∀(D:ExteriorData I) (z:Z (V:=V)),∃u:R.allSrc z,M<score (dir D) (R.shiftedSource L z) u ∧
      ∀y:R.allTgt z,g+score (dir D) (R.shiftedTarget L z) y≤score (dir D) (R.shiftedSource L z) u) ∧
    ∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T→c*Real.exp (t*M)≤R.rareGap L z (ray D t):=by
  obtain ⟨L,hL,g,hg,hm⟩:=R.apex_margins hp hq M
  obtain ⟨c,hc,fit,C,hC,cap⟩:=R.amplitude_bounds hp hq L
  obtain ⟨T,hT,h⟩:=Analytic.poly_exp_uniform 0 hC (show 0<c/2 by linarith) hg
  refine ⟨L,hL,g,hg,c/2,by linarith,T,hT,hm,?_⟩
  intro D z t ht
  have pt:0≤t:=(le_trans zero_le_one hT).trans ht
  obtain ⟨u,top,sep⟩:=hm D z
  let a:=score (dir D) (R.shiftedSource L z) u
  have upper:Analytic.moment (R.shiftedTarget L z) (ray D t)≤C*Real.exp (t*(a-g)):=by
    rw [every_ray _ (R.target_shift_pos hq L z)]
    calc _ ≤ ∑y,R.shiftedTarget L z D.apex y*Real.exp (t*(a-g)):= by
              apply Finset.sum_le_sum;intro y _
              apply mul_le_mul_of_nonneg_left _ (R.target_shift_pos hq L z _ _).le
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by have hh:=sep y;dsimp [a];linarith only [hh]) pt)
         _ =mass (R.shiftedTarget L z) D.apex*Real.exp (t*(a-g)):=by rw [mass,Finset.sum_mul]
         _ ≤_:=mul_le_mul_of_nonneg_right (cap z D.apex) (Real.exp_pos _).le
  have lower:c*Real.exp (t*a)≤Analytic.moment (R.shiftedSource L z) (ray D t):=by
    rw [every_ray _ (R.source_shift_pos hp L z)]
    exact (mul_le_mul_of_nonneg_right (fit z D.apex u) (Real.exp_pos _).le).trans
      (Finset.single_le_sum (f:=fun y=>R.shiftedSource L z D.apex y*Real.exp (t*score (dir D) (R.shiftedSource L z) y))
      (fun y _=>mul_nonneg (R.source_shift_pos hp _ z _ y).le (Real.exp_pos _).le) (Finset.mem_univ u))
  have cmp:=h t ht (a-g) 0 (by linarith)
  simp only [pow_zero,mul_one,add_zero,sub_add_cancel] at cmp
  have sup:c/2*Real.exp (t*a)≤R.rareGap L z (ray D t):=by
    unfold rareGap;linarith only [upper,lower,cmp]
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left top.le pt)) (by linarith)) sup

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.surplus