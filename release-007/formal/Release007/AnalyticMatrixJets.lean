import Release007.AnalyticGibbsDerivative
import Release007.AnalyticSandwichProfiles
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Matrix-power jets at a vanishing exponent, uniformly on moving faithful input
This uses the true noncommutative Banach-algebra exponential. The logarithm of
the moving base need only be continuous. No derivative of a noncommuting
matrix logarithm and no false product rule for noncommuting powers. -/
noncomputable section
open Matrix Set Filter NormedSpace Asymptotics
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem rpow_eq_exp_scaled_log {A : Mat I} (h : A.PosDef) (s : ℝ) : A^s=exp (s • CFC.log A) := by
  have hlog : ContinuousOn Real.log (spectrum ℝ A) := Real.continuousOn_log.mono
    (fun x hx=>(h.isStrictlyPositive.spectrum_pos hx).ne')
  have hem : IsSelfAdjoint (s • CFC.log A) := IsSelfAdjoint.smul (IsSelfAdjoint.all s) (IsSelfAdjoint.log)
  rw [←CFC.real_exp_eq_normedSpace_exp hem,CFC.rpow_eq_cfc_real h.posSemidef.nonneg,CFC.log,←cfc_const_mul s Real.log A hlog,
    ←cfc_comp' (p:=IsSelfAdjoint) Real.exp (fun x=>s*Real.log x) A Real.continuous_exp.continuousOn (continuousOn_const.mul hlog) h.isHermitian.isSelfAdjoint]
  apply cfc_congr;intro x hx
  simp [Real.rpow_def_of_pos (h.isStrictlyPositive.spectrum_pos hx),mul_comm]

theorem log_tendsto_faithful {J : Type*} {l : Filter J} {B : J→Mat I} {A : Mat I}
    (hB : ∀j,(B j).PosDef) (hA : A.PosDef) (H : Tendsto B l (𝓝 A)) :
    Tendsto (fun j=>CFC.log (B j)) l (𝓝 (CFC.log A)) := by
  letI : CStarAlgebra (Mat I) := {}
  exact (CFC.continuousOn_log A ⟨hA.isHermitian,hA.isStrictlyPositive.isUnit⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨H,Eventually.of_forall (fun j=>⟨(hB j).isHermitian,(hB j).isStrictlyPositive.isUnit⟩)⟩)

theorem exp_scaled_slope {J : Type*} {l : Filter J} (t:J→ℝ) (X:J→Mat I) (A:Mat I)
    (ht:∀j,t j≠0) (T:Tendsto t l (𝓝 0)) (H:Tendsto X l (𝓝 A)) :
    Tendsto (fun j=>(t j)⁻¹ • (exp (t j • X j)-1)) l (𝓝 A) := by
  let R (Y:Mat I):=exp Y-1-Y
  have hx : Tendsto (fun j=>t j • X j) l (𝓝 0):=by simpa using T.smul H
  have hd : HasFDerivAt (exp : Mat I→Mat I) (1:Mat I→L[ℝ]Mat I) 0 := hasFDerivAt_exp_zero
  have ho : (fun y:Mat I=>R y)=o[𝓝 0] (fun y:Mat I=>y) := by
    simpa [R] using hasFDerivAt_iff_isLittleO_nhds_zero.1 hd
  have hN := (ho.norm_norm.tendsto_div_nhds_zero.comp hx).mul H.norm
  have hr : Tendsto (fun j=>(t j)⁻¹ • R (t j • X j)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply (show Tendsto (fun j=>(‖R (t j • X j)‖/‖t j • X j‖)*‖X j‖) l (𝓝 0) by simpa using hN).congr'
    filter_upwards with j
    by_cases z : X j=0
    · simp [z,R]
    · rw [norm_smul,norm_smul,norm_inv]
      field_simp [norm_ne_zero_iff.2 (ht j),norm_ne_zero_iff.2 z] <;> ring
  apply (show Tendsto (fun j=>(t j)⁻¹ • R (t j • X j)+X j) l (𝓝 A) by simpa using hr.add H).congr'
  filter_upwards with j
  simp [R,smul_sub,inv_smul_smul₀ (ht j)]

structure MatrixJet {J:Type*} (l:Filter J) (t:J→ℝ) (f:J→Mat I) (a v:Mat I) : Prop where
  value : Tendsto f l (𝓝 a)
  slope : Tendsto (fun j=>(t j)⁻¹ • (f j-a)) l (𝓝 v)

theorem constant_jet {J:Type*} (l:Filter J) (t:J→ℝ) (A:Mat I) : MatrixJet l t (fun _=>A) A 0 :=
  ⟨tendsto_const_nhds,by simp only [sub_self,smul_zero];exact tendsto_const_nhds⟩

theorem MatrixJet.mul {J:Type*} {l:Filter J} {t:J→ℝ} {f g:J→Mat I} {a b x y:Mat I}
    (hf:MatrixJet l t f a x) (hg:MatrixJet l t g b y) :
    MatrixJet l t (fun j=>f j*g j) (a*b) (x*b+a*y) := by
  refine ⟨hf.value.mul hg.value,(hf.slope.mul hg.value|>.add (tendsto_const_nhds.mul hg.slope)).congr' ?_⟩
  filter_upwards with j
  simp only [Matrix.smul_mul,Matrix.mul_smul,←smul_add,Matrix.sub_mul,Matrix.mul_sub]
  congr 1;abel

/-- Order t·r(t), varying matrix base B(t) → B. The first jet is r·log B. -/
theorem rpow_zero_jet {J:Type*} {l:Filter J} (t r:J→ℝ) (B:J→Mat I) (r₀:ℝ) (A:Mat I)
    (ht:∀j,t j≠0) (hB:∀j,(B j).PosDef) (hA:A.PosDef)
    (T:Tendsto t l (𝓝 0)) (R:Tendsto r l (𝓝 r₀)) (H:Tendsto B l (𝓝 A)) :
    MatrixJet l t (fun j=>(B j)^(t j*r j)) 1 (r₀ • CFC.log A) := by
  let X j:=r j • CFC.log (B j)
  have Xlim : Tendsto X l (𝓝 (r₀ • CFC.log A)) := R.smul (log_tendsto_faithful hB hA H)
  have eq (j:J) : (B j)^(t j*r j)=exp (t j • X j) := by
    rw [rpow_eq_exp_scaled_log (hB j),SemigroupAction.mul_smul]
  constructor
  · simp_rw [eq]
    have Z : Tendsto (fun j=>t j • X j) l (𝓝 0):=by simpa using T.smul Xlim
    simpa using (exp_analytic (𝕂:=ℝ) (0:Mat I)).continuousAt.tendsto.comp Z
  · simp_rw [eq]
    exact exp_scaled_slope t X _ ht T Xlim

#print axioms rpow_eq_exp_scaled_log
#print axioms exp_scaled_slope
#print axioms rpow_zero_jet
end Release007.Analytic.QuantumHinge