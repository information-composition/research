import Release007.AnalyticMatrixJets
/-! # The true sandwiched moment has raw Umegaki derivative at order one.
Includes moving denominator B→B₀, not just a fixed reference matrix. -/
noncomputable section
open Matrix Filter NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem sandwiched_order_one {J : Type*} {l : Filter J} (t:J→ℝ) (B:J→Mat I) {A B₀:Mat I}
    (hA:A.PosDef) (hB:∀j,(B j).PosDef) (h₀:B₀.PosDef)
    (ht:∀j,0<t j) (T:Tendsto t l (𝓝 0)) (H:Tendsto B l (𝓝 B₀)) :
    Tendsto (fun j=>(sandwichedMoment (1+t j) A (B j)-A.trace.re)/t j)
      l (𝓝 (Graded.rawKL A B₀)) := by
  let r (j:J):= -(1/(2*(1+t j)))
  let v : Mat I:=(-(1/2):ℝ) • CFC.log B₀
  let C (j:J):=(B j)^(t j*r j)
  have T' : Tendsto (fun j=>1+t j) l (𝓝 1):=by simpa using tendsto_const_nhds.add T
  have R : Tendsto r l (𝓝 (-(1/2):ℝ)) := by
    simpa [r] using ((tendsto_const_nhds.div (tendsto_const_nhds.mul T')
      (by norm_num : (2:ℝ)*1≠0)).neg : Tendsto
        (fun j=> -(1/(2*(1+t j)))) l (𝓝 (-(1/(2*1):ℝ))))
  have jetC : MatrixJet l t C 1 v := rpow_zero_jet t r B _ B₀ (fun j=>(ht j).ne') hB h₀ T R H
  let X (j:J):=C j*A*C j
  have jetX : MatrixJet l t X A (v*A+A*v) := by simpa [X] using (jetC.mul (constant_jet l t A)).mul jetC
  have heq (j:J) : X j=sandwichCore (((1+t j)-1)/(1+t j)) A (B j) := by
    have e : t j*r j= -(((1+t j)-1)/(1+t j))/2 := by dsimp only [r];field_simp [ne_of_gt (show 0<1+t j by linarith [ht j])];ring
    simp only [X,C,sandwichCore,e]
  have hX (j:J):(X j).PosDef := heq j ▸ sandwichCore_pd hA (hB j) _
  let D (j:J):=(X j)^(t j)
  have jetD : MatrixJet l t D 1 (CFC.log A) := by
    simpa [D] using rpow_zero_jet t (fun _=>1) X 1 A (fun j=>(ht j).ne') hX hA T tendsto_const_nhds jetX.value
  have W:=jetX.mul jetD
  let Z (j:J):=X j*D j
  have lim : Tendsto (fun j=>(t j)⁻¹ • (Z j-A)) l (𝓝 (v*A+A*v+A*CFC.log A)) := by
    simpa only [Z,mul_one] using W.slope
  let tr := (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  have htr:=Complex.continuous_re.continuousAt.tendsto.comp (tr.continuous.continuousAt.tendsto.comp lim)
  have z (j:J) : sandwichedMoment (1+t j) A (B j)=(Z j).trace.re := by
    unfold sandwichedMoment
    rw [←heq,CFC.rpow_add (hX j).isStrictlyPositive.isUnit,CFC.rpow_one _ (hX j).posSemidef.nonneg]
  have htgt : (v*A+A*v+A*CFC.log A).trace.re=Graded.rawKL A B₀ := by
    unfold v Graded.rawKL
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sub,Matrix.trace_sub,
      Matrix.trace_add,Complex.smul_re,Complex.add_re,Complex.sub_re,smul_eq_mul]
    rw [Matrix.trace_mul_comm (CFC.log B₀) A];ring
  rw [←htgt]
  apply htr.congr'
  filter_upwards with j
  change ((t j)⁻¹ • (Z j-A)).trace.re=_
  rw [z]
  simp [Matrix.trace_smul,Matrix.trace_sub,div_eq_inv_mul,(ht j).ne']

#print axioms sandwiched_order_one
end Release007.Analytic.QuantumHinge