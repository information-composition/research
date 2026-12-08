import Release007.InductionFrenkelShift

/-! The sum of φ over the genuinely noncommuting shifted metric spectrum
equals the ordinary double spectral mixture of φ of the scalar ratios.
Off-diagonal eigenbasis overlaps are retained throughout. -/
noncomputable section
namespace Release007.Induction.Frenkel
open Matrix Relative MeasureTheory Set
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 950000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def mix (b:Spec B) (a:Spec A) (i j:D):ℝ:=Complex.normSq ((b.Uᴴ*a.U) i j)

theorem func_product (b:Spec B) (a:Spec A) (f g:ℝ→ℝ):
    ((functional b f)*(functional a g)).trace.re=∑j,∑i,mix b a i j*f (b.val i)*g (a.val j):=by
  have h:((functional b f)*(functional a g)).trace.re=ip (functional b f) (functional a g):=by rw [ip,(functional_sa b f).eq]
  have e:coords b a (functional b f)=Relative.diag (fun i=>f (b.val i))*(b.Uᴴ*a.U):=by
    simp only [coords,functional,Matrix.mul_assoc,←Matrix.mul_assoc b.Uᴴ b.U _,b.leftU,Matrix.one_mul]
  have ee:coords b a (functional a g)=(b.Uᴴ*a.U)*Relative.diag (fun j=>g (a.val j)):=by
    simp only [coords,functional,Matrix.mul_assoc,a.leftU,Matrix.mul_one]
  rw [h,←pair_coords b a _ _,e,ee,ip_sum]
  apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _
  simp only [Relative.diag,Matrix.mul_diagonal,Matrix.diagonal_mul,mix]
  rw [mul_comm ((b.Uᴴ*a.U) i j) (g (a.val j):ℂ),elem];ring

theorem mix_second (b:Spec B) (a:Spec A) (g:ℝ→ℝ):
    (∑j,∑i,mix b a i j*g (a.val j))=∑j,g (a.val j):=by
  have h:=func_product b a (fun _=>1) g
  simpa only [functional_one,Matrix.one_mul,mul_one,func_trace] using h.symm
theorem mix_first (b:Spec B) (a:Spec A) (f:ℝ→ℝ):
    (∑j,∑i,mix b a i j*f (b.val i))=∑i,f (b.val i):=by
  have h:=func_product b a f (fun _=>1)
  simpa only [functional_one,Matrix.mul_one,mul_one,func_trace] using h.symm

theorem shifted_trace (a:Spec A) (b:Spec B) {r:ℝ} (hr:0≤r) (d:Spec (delta A b r)):
    (∑k,d.val k)=∑j,∑i,mix b a i j*((a.val j+r)/(b.val i+r)):=by
  rw [←tr_eq d,delta,Matrix.trace_mul_comm,←Matrix.mul_assoc,inv_sq b hr,shift_func a,func_product]
  apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;ring

theorem shifted_log (a:Spec A) (b:Spec B) {r:ℝ} (hr:0≤r) (d:Spec (delta A b r)):
    (∑k,Real.log (d.val k))=(∑j,Real.log (a.val j+r))-(∑i,Real.log (b.val i+r)):=by
  have dA:=congrArg Matrix.det (root_delta A b hr)
  have dB:=congrArg Matrix.det (root_sq b hr)
  have hdet:(delta A b r).det*(shifted B r).det=(shifted A r).det:=by
    rw [←dB,←dA];simp only [Matrix.det_mul];ring
  rw [det_eq d,shift_func b,shift_func a,func_det,func_det,←Complex.ofReal_mul] at hdet
  have hd: (∏i,d.val i)*(∏i,(b.val i+r))=(∏i,(a.val i+r)):=Complex.ofReal_injective hdet
  have hu(i:D):0<b.val i+r:=add_pos_of_pos_of_nonneg (b.pos i) hr
  have hv(i:D):0<a.val i+r:=add_pos_of_pos_of_nonneg (a.pos i) hr
  have hg:=congrArg Real.log hd
  rw [Real.log_mul (Finset.prod_pos (fun i _=>d.pos i)).ne' (Finset.prod_pos (fun i _=>hu i)).ne',
    Real.log_prod (fun i _=>(d.pos i).ne'),Real.log_prod (fun i _=>(hu i).ne'),Real.log_prod (fun i _=>(hv i).ne')] at hg
  linarith

theorem kernel_mixture (a:Spec A) (b:Spec B) {r:ℝ} (hr:0≤r) (d:Spec (delta A b r)):
    (∑k,φ (d.val k))=∑j,∑i,mix b a i j*commonIntegrand (a.val j) (b.val i) r:=by
  have ht:=shifted_trace a b hr d
  have hl:=shifted_log a b hr d
  have eq(i j:D):mix b a i j*commonIntegrand (a.val j) (b.val i) r =
      mix b a i j*((a.val j+r)/(b.val i+r))-mix b a i j*1-
       (mix b a i j*Real.log (a.val j+r)-mix b a i j*Real.log (b.val i+r)):=by
    rw [commonIntegrand,φ,Real.log_div (add_pos_of_pos_of_nonneg (a.pos j) hr).ne' (add_pos_of_pos_of_nonneg (b.pos i) hr).ne'];ring
  simp only [eq,φ,Finset.sum_sub_distrib]
  rw [mix_second b a (fun _=>1),mix_second b a (fun x=>Real.log (x+r)),mix_first b a (fun x=>Real.log (x+r)),ht,hl]

def shiftMix (a:Spec A) (b:Spec B) (r:ℝ):ℝ:=∑j,∑i,mix b a i j*commonIntegrand (a.val j) (b.val i) r

theorem mixture_integral (a:Spec A) (b:Spec B) (ha:A.IsHermitian):
    IntegrableOn (shiftMix a b) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),shiftMix a b r)=Graded.rawKL A B-(A.trace.re-B.trace.re):=by
  have hin(j i:D):IntegrableOn (fun r=>mix b a i j*commonIntegrand (a.val j) (b.val i) r) (Ioi 0):=
    ((common_integral (a.pos j) (b.pos i)).1).const_mul _
  constructor
  · exact integrable_finset_sum _ (fun j _=>integrable_finset_sum _ (fun i _=>hin j i))
  · unfold shiftMix
    rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun i _=>hin j i))]
    simp only [integral_finset_sum _ (fun i _=>hin _ i),integral_const_mul,(common_integral (a.pos _) (b.pos _)).2]
    have eq(i j:D):mix b a i j*(a.val j*Real.log (a.val j/b.val i)-(a.val j-b.val i))=
        weight b a i j*(-loc b a i j)-(mix b a i j*a.val j-mix b a i j*b.val i):=by
      rw [logratio,Real.log_div (a.pos j).ne' (b.pos i).ne'];simp only [mix,weight];ring
    simp only [eq,Finset.sum_sub_distrib]
    rw [←rawKL_sum b a ha,mix_second b a (fun x=>x),mix_first b a (fun x=>x),tr_eq a,tr_eq b]

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.kernel_mixture
#print axioms Release007.Induction.Frenkel.mixture_integral