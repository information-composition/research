import Release007.AnalyticPhysicalBank
/-! # Simultaneous full tangent error for a single positive corrected sample bank
Converts coordinatewise checks into a quantitative estimate for ANY physical
sum-zero direction. In particular, the finite grid is shared by every direction. -/
noncomputable section
set_option maxHeartbeats 1100000
open Set Filter
open scoped BigOperators Topology
namespace Release007.Analytic.Chart
variable {D R I C:Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
def coordsFree (e:Option R≃D) (v:R→ℝ) (t:ℝ) (i:D):ℝ:=(e.symm i).elim t v
theorem free_sum (e:Option R≃D) (v:R→ℝ) (t:ℝ): (∑i,coordsFree e v t i)=t+∑i,v i:=by
  have E:=(e.sum_comp (coordsFree e v t)).symm
  rw [E,Fintype.sum_option];simp [coordsFree]
theorem native_free (e:Option R≃D) (v:R→ℝ) (t:ℝ):nativeAlpha e v t=affine (coordsFree e v t):=by
  funext i;cases i with
  | none=>change 1-t-∑j,v j=1-∑i,coordsFree e v t i;rw [free_sum];ring
  | some j=>
    obtain ⟨o,rfl⟩:=e.surjective j
    change sliceAlpha v t (e.optionCongr.symm (some (e o)))=coordsFree e v t (e o)
    rw [←show e.optionCongr (some o)=some (e o) from rfl,e.optionCongr.symm_apply_apply]
    simp only [coordsFree,e.symm_apply_apply];cases o <;>rfl
theorem free_logistic (e:Option R≃D) (v:R→ℝ) (t:ℝ):
    axisInput e (logistic t) (sliceCube v)=fun i=>logistic (coordsFree e v t i):=by
  funext i;unfold axisInput coordsFree;cases e.symm i <;>rfl
theorem free_value (k:D) (x:D→ℝ):coordsFree (Equiv.optionSubtypeNe k) (fun j=>x j.1) (x k)=x:=by
  funext i;by_cases hi:i=k
  · subst i;unfold coordsFree;rw [Equiv.optionSubtypeNe_symm_self];rfl
  · unfold coordsFree;rw [Equiv.optionSubtypeNe_symm_of_ne hi];rfl
theorem free_deriv (k:D) (x:D→ℝ) (s:ℝ):
    HasDerivAt (coordsFree (Equiv.optionSubtypeNe k) (fun j=>x j.1)) (Pi.single k 1) s:=by
  apply hasDerivAt_pi.2;intro i;by_cases hi:i=k
  · subst i;simpa only [coordsFree,Equiv.optionSubtypeNe_symm_self,Pi.single_eq_same,Option.elim_none] using hasDerivAt_id s
  · simpa only [coordsFree,Equiv.optionSubtypeNe_symm_of_ne hi,Pi.single_eq_of_ne hi,Option.elim_some] using hasDerivAt_const s (x i)

def chartRatio (n:ℕ) (F:C(Cube D,ℝ)) (x:D→ℝ):=ratio n F (affine x)
def chartGoal (q:(D→ℝ)→ℝ) (x:D→ℝ):=q (fun i=>logistic (x i))
theorem moment_smooth {J L:Type*} [Fintype J] [Fintype L] (P:J→L→ℝ):ContDiff ℝ (⊤:ℕ∞) (Analytic.moment P):=by unfold Analytic.moment;fun_prop
theorem smooth_affine:ContDiff ℝ (⊤:ℕ∞) (affine (D:=D)):=by
  apply contDiff_pi.2;intro i;cases i <;> change ContDiff ℝ _ _ <;> simp only [affine] <;> fun_prop
theorem smooth_logistic:ContDiff ℝ (⊤:ℕ∞) logistic:=by
  unfold logistic;exact Real.contDiff_exp.div (contDiff_const.add Real.contDiff_exp) (fun t=>by positivity)
theorem chartRatio_smooth (n:ℕ) (F:C(Cube D,ℝ)):ContDiff ℝ (⊤:ℕ∞) (chartRatio n F):=
  ((moment_smooth (corrected (denominatorTable n) (sampledProfile n F))).div (moment_smooth _) (fun k=>(moment_pos _ k).ne')).comp smooth_affine
theorem chartGoal_smooth {q:(D→ℝ)→ℝ} (hq:ContDiff ℝ (⊤:ℕ∞) q):ContDiff ℝ (⊤:ℕ∞) (chartGoal q):=
  hq.comp (contDiff_pi.2 (fun i=>smooth_logistic.comp (contDiff_apply ℝ ℝ i)))
theorem partial_at (q:(D→ℝ)→ℝ) (hq:Differentiable ℝ q) (x:D→ℝ) (k:D):
    deriv (fun t=>q (coordsFree (Equiv.optionSubtypeNe k) (fun j=>x j.1) t)) (x k)=fderiv ℝ q x (Pi.single k 1):=by
  have d:=hq.differentiableAt.hasFDerivAt.comp_hasDerivAt (x k) (free_deriv k x (x k))
  simpa only [Function.comp_def,free_value] using d.deriv

theorem axes_to_tangents (q:C→(D→ℝ)→ℝ) (hq:∀c,ContDiff ℝ (⊤:ℕ∞) (q c))
    (hp:∀c (x:Cube D),0<q c (realCube x))
    (hv:∀c (i:Option D),q c (fun k=>logistic (vertex i (some k)))=1)
    (A η:ℝ) (hA:0≤A) (he:0<η):
    ∀ᶠ n:ℕ in atTop,∀c:C,∀x:D→ℝ,(∑i,|affine x i|)≤A→∀u:D→ℝ,
      |fderiv ℝ (chartRatio (n+1) (restriction (q c) (hq c).continuous)) x u -
          fderiv ℝ (chartGoal (q c)) x u|≤(∑i,|u i|)*η:=by
  classical
  filter_upwards [all_axes_approx q hq hp hv A η hA he] with n h c x bound u
  let F:=restriction (q c) (hq c).continuous
  let P:=chartRatio (n+1) F
  let Q:=chartGoal (q c)
  let L:=fderiv ℝ P x-fderiv ℝ Q x
  have bound1(k:D):|L (Pi.single k 1)|≤η:=by
    let e:=Equiv.optionSubtypeNe k
    let v:=fun j:{i:D//i≠k}=>x j.1
    have eb:(∑i,|sliceAlpha v (x k) i|)=∑i,|affine x i|:=by
      have S:=e.optionCongr.sum_comp (fun i=>|nativeAlpha e v (x k) i|)
      have C:=native_to_slice e v (x k)
      simp only [Function.comp_def] at C
      have hx:coordsFree e v (x k)=x:=free_value k x
      simpa only [←congrFun C _,native_free,hx] using S
    have H:=(h k c v (x k) (eb.le.trans bound)).2.le
    simp only [native_free,free_logistic] at H
    change |deriv (fun t=>P (coordsFree e v t)) (x k)-deriv (fun t=>Q (coordsFree e v t)) (x k)|≤η at H
    rwa [partial_at P ((chartRatio_smooth _ _).differentiable (by simp)),partial_at Q ((chartGoal_smooth (hq c)).differentiable (by simp))] at H
  have eq:(∑i,u i • (Pi.single i (1:ℝ):D→ℝ))=u:=by
    funext j;rw [Finset.sum_apply,Finset.sum_eq_single j] <;> simp_all [Pi.single_apply]
  change |L u|≤_
  conv_lhs=>rw [←eq,map_sum]
  simp only [map_smul,smul_eq_mul]
  calc _≤∑j,|u j* L (Pi.single j 1)|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑j,|u j| * η:=Finset.sum_le_sum (fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (bound1 j) (abs_nonneg _))
       _ = _:=by rw [Finset.sum_mul]

#print axioms axes_to_tangents
end Release007.Analytic.Chart