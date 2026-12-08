import Release007.InductionFrenkelInertia
import Release007.InductionFrenkelWeights
import Release007.InductionPetzHalf
/-! Spectral calculus for the common shift in Frenkel's integral. The
change of metric is a genuine complex, generally noncommuting congruence. -/
noncomputable section
namespace Release007.Induction.Frenkel
open Matrix Relative
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def shifted (A:Operator D) (r:ℝ):Operator D:=A+(r:ℂ) • 1
def root (a:Spec A) (r:ℝ):Operator D:=functional a (fun x=>Real.sqrt (x+r))
def invRoot (a:Spec A) (r:ℝ):Operator D:=functional a (fun x=>(Real.sqrt (x+r))⁻¹)
def delta (A:Operator D) (b:Spec B) (r:ℝ):Operator D:=invRoot b r*shifted A r*invRoot b r

theorem func_add (a:Spec A) (f g:ℝ→ℝ):functional a (fun t=>f t+g t)=functional a f+functional a g:=by
  unfold functional Relative.diag
  have eq:(fun i:D=>((f (a.val i)+g (a.val i):ℝ):ℂ))=(fun i:D=>(f (a.val i):ℂ))+(fun i:D=>(g (a.val i):ℂ)):=by ext i;exact Complex.ofReal_add ..
  rw [eq];change a.U*diagonal (fun i=>((f (a.val i):ℝ):ℂ)+((g (a.val i):ℝ):ℂ))*a.Uᴴ=_
  rw [←Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]

theorem func_scalar (a:Spec A) (c:ℝ):functional a (fun _=>c)=(c:ℂ) • 1:=by
  have e:Relative.diag (fun _:D=>c)=(c:ℂ) • (1:Operator D):=by ext i j;by_cases h:i=j <;> simp [Relative.diag,Matrix.one_apply,h]
  simp only [functional,e,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,a.rightU]

theorem shift_func (a:Spec A) (r:ℝ):shifted A r=functional a (fun x=>x+r):=by
  change shifted A r=functional a (fun t=>id t+((fun _=>r):ℝ→ℝ) t)
  rw [func_add a id (fun _=>r),func_scalar]
  exact congrArg (fun X:Operator D=>X+(r:ℂ) • 1) a.dec

theorem func_pos (a:Spec A) (f:ℝ→ℝ) (hf:∀i,0<f (a.val i)):(functional a f).PosDef:=by
  have hp:(Relative.diag fun i=>f (a.val i)).PosDef:=Matrix.PosDef.diagonal (fun i=>Complex.zero_lt_real.mpr (hf i))
  have hU:IsUnit a.Uᴴ:=⟨⟨a.Uᴴ,a.U,a.leftU,a.rightU⟩,rfl⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using hp.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU)

theorem shifts_pos (a:Spec A) {r:ℝ} (hr:0≤r):(shifted A r).PosDef:=by
  rw [shift_func a];exact func_pos _ _ (fun i=>add_pos_of_pos_of_nonneg (a.pos i) hr)
theorem inv_pos (a:Spec A) {r:ℝ} (hr:0≤r):(invRoot a r).PosDef:=
  func_pos _ _ (fun i=>inv_pos_of_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (a.pos i) hr)))
theorem delta_pos (a:Spec A) (b:Spec B) {r:ℝ} (hr:0≤r):(delta A b r).PosDef:=by
  have h:=(shifts_pos a hr).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (inv_pos b hr).isUnit)
  simpa only [(inv_pos b hr).isHermitian.eq,delta] using h

theorem root_sq (a:Spec A) {r:ℝ} (hr:0≤r):root a r*root a r=shifted A r:=by
  rw [root,functional_mul,shift_func a]
  exact functional_congr _ _ _ (fun i=>Real.mul_self_sqrt (add_nonneg (a.pos i).le hr))
theorem root_inv (a:Spec A) {r:ℝ} (hr:0≤r):root a r*invRoot a r=1:=by
  rw [root,invRoot,functional_mul,←functional_one a]
  exact functional_congr _ _ _ (fun i=>mul_inv_cancel₀ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (a.pos i) hr)).ne')
theorem inv_root (a:Spec A) {r:ℝ} (hr:0≤r):invRoot a r*root a r=1:=by
  rw [root,invRoot,functional_mul,←functional_one a]
  exact functional_congr _ _ _ (fun i=>inv_mul_cancel₀ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (a.pos i) hr)).ne')
theorem inv_shift (a:Spec A) {r:ℝ} (hr:0≤r):invRoot a r*shifted A r*invRoot a r=1:=by
  rw [←root_sq a hr]
  simp only [Matrix.mul_assoc,root_inv a hr,Matrix.mul_one,inv_root a hr]
theorem root_delta (A:Operator D) (b:Spec B) {r:ℝ} (hr:0≤r):
    root b r*delta A b r*root b r=shifted A r:=by
  simp only [delta,Matrix.mul_assoc,←Matrix.mul_assoc (root b r) (invRoot b r) _,root_inv b hr,inv_root b hr,Matrix.one_mul,Matrix.mul_one]
theorem inv_sq (a:Spec A) {r:ℝ} (hr:0≤r):invRoot a r*invRoot a r=functional a (fun x=>(x+r)⁻¹):=by
  rw [invRoot,functional_mul];apply functional_congr;intro i
  rw [←_root_.mul_inv_rev,Real.mul_self_sqrt (add_nonneg (a.pos i).le hr)]

theorem func_trace (a:Spec A) (f:ℝ→ℝ):(functional a f).trace.re=∑i,f (a.val i):=by
  rw [functional,Matrix.trace_mul_comm];simp only [←Matrix.mul_assoc,a.leftU,Matrix.one_mul,Relative.diag,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re]
theorem func_det (a:Spec A) (f:ℝ→ℝ):(functional a f).det=↑(∏i,f (a.val i)):=by
  have hh:=congrArg Matrix.det a.rightU
  simp only [Matrix.det_mul,Matrix.det_one] at hh
  simp only [functional,Matrix.det_mul,Relative.diag,Matrix.det_diagonal,Complex.ofReal_prod]
  calc _=(a.U.det*a.Uᴴ.det)*(∏i,((f (a.val i):ℝ):ℂ)):=by ring
       _=_:=by rw [hh,one_mul]
theorem det_eq (a:Spec A):A.det=↑(∏i,a.val i):=by
  calc _=(functional a id).det:=congrArg Matrix.det a.dec
       _=_:=func_det _ _
theorem tr_eq (a:Spec A):A.trace.re=∑i,a.val i:=by
  calc _=(functional a id).trace.re:=congrArg (fun X:Operator D=>X.trace.re) a.dec
       _=_:=func_trace _ _

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.delta_pos