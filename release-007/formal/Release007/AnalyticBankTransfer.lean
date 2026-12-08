import Release007.AnalyticTangentBank
/-! # Physical sum-one tangent differentiations and genuine bank transfer -/
noncomputable section
set_option maxHeartbeats 750000
open Filter Set
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Chart
open Graded QuantumHinge
variable {D I ι C:Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
def free (d:Option D≃I) (x:I→ℝ) (j:D):=x (d (some j))
def plane (d:Option D≃I) (x:D→ℝ):I→ℝ:=affine x ∘ d.symm
theorem plane_sum (d:Option D≃I) (x:D→ℝ): (∑i,plane d x i)=1:=by
  rw [show (∑i,plane d x i)=∑i:Option D,affine x i from d.symm.sum_comp _,Fintype.sum_option]; simp [affine]
theorem affine_free (d:Option D≃I) {α:I→ℝ} (hs:∑i,α i=1):affine (free d α)=α ∘ d:=by
  have S:=(d.sum_comp α).trans hs
  rw [Fintype.sum_option] at S
  funext i;cases i with
  | none=>change 1-∑j,α (d (some j))=α (d none);linarith
  | some j=>rfl
theorem plane_free (d:Option D≃I) {α:I→ℝ} (hs:∑i,α i=1):plane d (free d α)=α:=by
  unfold plane;rw [affine_free d hs];ext j;simp
theorem smooth_plane (d:Option D≃I):ContDiff ℝ (⊤:ℕ∞) (plane d):=by
  exact contDiff_pi.2 (fun i=>(contDiff_apply ℝ ℝ (d.symm i)).comp smooth_affine)
theorem decode_free (d:Option D≃I) (x:D→ℝ):decode d (fun j=>logistic (x j))=plane d x:=by
  unfold decode plane
  have E:(logit ∘ (fun j=>logistic (x j)))=x:=funext fun j=>left_logistic _
  rw [E]
theorem free_sumabs (d:Option D≃I) (v:I→ℝ):∑j,|free d v j|≤∑i,|v i|:=by
  have E:=d.sum_comp (fun i=>|v i|)
  rw [Fintype.sum_option] at E;unfold free;linarith [abs_nonneg (v (d none))]
theorem parameterLine {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α v:E) :
    HasDerivAt (fun t:ℝ=>α+t • v) v 0 :=by
  have d:HasDerivAt (fun t:ℝ=>t • v) v 0:=by simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  exact d.const_add α
theorem along {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→ℝ} {α:E} (h:DifferentiableAt ℝ f α) (v:E):
    deriv (fun t:ℝ=>f (α+t • v)) 0=fderiv ℝ f α v:=by
  have d:=parameterLine α v
  have p:(fun t:ℝ=>α+t • v) 0=α:=by simp
  have h':DifferentiableAt ℝ f ((fun t:ℝ=>α+t • v) 0):=by simpa only [zero_smul,add_zero] using h
  simpa only [Function.comp_apply,zero_smul,add_zero] using (h'.hasFDerivAt.comp_hasDerivAt 0 d).deriv

/-- A function need only match the chart on the physical plane; its gradient in
unphysical normal directions is irrelevant. -/
theorem plane_direction (d:Option D≃I) (P:(I→ℝ)→ℝ) (Q:(D→ℝ)→ℝ) (hp:Differentiable ℝ P)
    (hq:Differentiable ℝ Q) (h:∀α:I→ℝ,(∑i,α i)=1→P α=Q (free d α)) {α v:I→ℝ}
    (hs:∑i,α i=1) (hz:∑i,v i=0):
    fderiv ℝ P α v=fderiv ℝ Q (free d α) (free d v):=by
  rw [←along hp.differentiableAt,←along hq.differentiableAt];congr 1;funext t
  apply h
  simp [Finset.sum_add_distrib,←Finset.mul_sum,hs,hz]

theorem bank_ratio_smooth (Z:SampleBank I C) (c:C):ContDiff ℝ (⊤:ℕ∞) (Z.ratio c):=
  (moment_smooth _).div (moment_smooth _) (fun α=>(moment_pos Z.den α).ne')

theorem grid_ratio_tangent (d:Option D≃I) (n:ℕ) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x) (c:C) {α v:I→ℝ} (hs:∑i,α i=1) (hz:∑i,v i=0):
    fderiv ℝ ((physicalBank d n F hp).ratio c) α v=fderiv ℝ (chartRatio n (F c)) (free d α) (free d v):=by
  apply plane_direction d _ _ ((bank_ratio_smooth _ _).differentiable (by simp)) ((chartRatio_smooth n _).differentiable (by simp)) _ hs hz
  intro x hx;rw [physical_ratio,chartRatio,affine_free d hx]

theorem center_goal_tangent [Nonempty I] [Nonempty ι] (d:Option D≃I) (H:I→Mat ι) (q:(D→ℝ)→ℝ)
    (hq:ContDiff ℝ (⊤:ℕ∞) q) {N:Set (D→ℝ)} (op:IsOpen N) (eq:∀x∈N,q x=centerNorm H (decode d x))
    {α v:I→ℝ} (hs:∑j,α j=1) (hz:∑j,v j=0) (hn:encode d α∈N):
    fderiv ℝ (centerNorm H) α v=fderiv ℝ (chartGoal q) (free d α) (free d v):=by
  have H0:=plane_direction d (centerNorm H) (fun x=>centerNorm H (plane d x)) ((centerNorm_smooth H).differentiable (by simp))
    (((centerNorm_smooth H).comp (smooth_plane d)).differentiable (by simp)) (fun x hx=>by dsimp only;rw [plane_free d hx]) hs hz
  have enc:Continuous (fun x:D→ℝ=>fun j=>logistic (x j)):=continuous_pi (fun j=>smooth_logistic.continuous.comp (continuous_apply j))
  have E:(fun x=>centerNorm H (plane d x))=ᶠ[𝓝 (free d α)] chartGoal q:=by
    have ev:∀ᶠ x in 𝓝 (free d α),(fun j=>logistic (x j))∈N:=enc.continuousAt (op.mem_nhds hn)
    filter_upwards [ev] with x hx
    change centerNorm H (plane d x)=q (fun j=>logistic (x j))
    rw [eq _ hx,decode_free]
  rw [H0,E.fderiv_eq]

#print axioms grid_ratio_tangent
#print axioms center_goal_tangent
end Release007.Analytic.Chart