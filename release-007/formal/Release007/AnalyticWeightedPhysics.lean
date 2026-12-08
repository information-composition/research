import Release007.AnalyticUniformSampler
import Release007.HarmonicGluingWindows
/-! # From one common approximating sample bank to the actual perturbed graded signal
Only the finitely many genuine physical score weights appear; no desired sign
is assumed. Both value errors and every signed radial derivative are estimated. -/
noncomputable section
set_option maxHeartbeats 1100000
open Filter Set
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable Analytic.Chart
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

def physicalWeight (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (c:Fin H.count) (α:I→ℝ):=
  (gradeMoment p a (z.1-H.grade c) α-gradeMoment q b (z.1-H.grade c) α)*Real.exp (score α (R.reserve L ε) c)
def wf (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (f:Fin H.count→(I→ℝ)→ℝ) (α:I→ℝ):=
  (∑c,R.physicalWeight L ε z c α*f c α)+ε*R.rareGap L z α
theorem wf_real (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (Z:SampleBank I (Fin H.count)):
    R.effectiveProfile L ε Z z=R.wf L ε z Z.ratio:=by
  funext α;simp only [effectiveProfile,wf,physicalWeight,mul_assoc]
theorem wf_mix {n:ℕ} (e:Fin (n+1)≃I) (δ L ε:ℝ) (z:RareAtlas.Z (V:=V)):
    R.formal L ε (mixedProfile e H δ) z=R.wf L ε z (flagRatio e H δ):=by
  funext α;simp only [formal,wf,physicalWeight,mul_assoc];rfl
theorem wf_center (L ε:ℝ) (z:RareAtlas.Z (V:=V)):
    (fun α=>R.centerFormal L z (ε,α))=R.wf L ε z (flagGerm H):=by
  funext α;simp only [centerFormal,formal,wf,physicalWeight,mul_assoc];rfl

theorem weight_smooth (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (c:Fin H.count):ContDiff ℝ 1 (R.physicalWeight L ε z c):=by
  have H1:=gradeMoment_smooth p a (z.1-H.grade c)
  have H2:=gradeMoment_smooth q b (z.1-H.grade c)
  apply (H1.sub H2).mul
  unfold score;fun_prop

theorem window_weight_budget (L ε B:ℝ) :∃M:ℝ,0<M ∧ ∀z:RareAtlas.Z (V:=V),∀c:Fin H.count,∀α∈cutoff I B,
    |R.physicalWeight L ε z c α|≤M ∧ ‖fderiv ℝ (R.physicalWeight L ε z c) α‖≤M:=by
  classical
  let i:=Classical.arbitrary I
  have ne:(cutoff I B).Nonempty:=⟨Pi.single i 1,Or.inl (single_mem_stdSimplex _ i)⟩
  let f (s:RareAtlas.Z (V:=V)×Fin H.count) (α:I→ℝ):=|R.physicalWeight L ε s.1 s.2 α|+‖fderiv ℝ (R.physicalWeight L ε s.1 s.2) α‖
  have h(s:RareAtlas.Z (V:=V)×Fin H.count):∃m:ℝ,0<m ∧ ∀α∈cutoff I B,f s α≤m:=by
    have hc:Continuous (f s):=(R.weight_smooth L ε s.1 s.2).continuous.abs.add ((R.weight_smooth L ε s.1 s.2).continuous_fderiv (by norm_num)).norm
    obtain ⟨x,_,mx⟩:=(compact_cutoff B).exists_isMaxOn ne hc.continuousOn
    exact ⟨f s x+1,by dsimp [f];positivity,fun y hy=>(mx hy).trans (le_add_of_nonneg_right zero_le_one)⟩
  choose m pos b using h
  let M:=1+∑s,m s
  have hm:0<M:=by dsimp [M];linarith [Finset.sum_nonneg (f:=m) (s:=Finset.univ) (fun s _=>(pos s).le)]
  refine ⟨M,hm,?_⟩;intro z c α hα
  have b0:=b (z,c) α hα
  have b1:=Finset.single_le_sum (f:=m) (fun s _=>(pos s).le) (Finset.mem_univ (z,c))
  dsimp [f] at b0
  dsimp [M]
  constructor <;> linarith [abs_nonneg (R.physicalWeight L ε z c α),norm_nonneg (fderiv ℝ (R.physicalWeight L ε z c) α)]

theorem wf_error (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (P Q:Fin H.count→(I→ℝ)→ℝ) (α:I→ℝ):
    R.wf L ε z P α-R.wf L ε z Q α=∑c,R.physicalWeight L ε z c α*(P c α-Q c α):=by
  simp only [wf,mul_sub,Finset.sum_sub_distrib];ring

theorem has_ray (D:ExteriorData I) (t:ℝ):HasDerivAt (ray D) (dir D) t:=by
  have ht:HasDerivAt (fun s:ℝ=>s • dir D) (dir D) t:=by simpa using (hasDerivAt_id t).smul_const (dir D)
  exact ht.const_add (Analytic.vertex D.apex)

theorem wf_deriv (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (P:Fin H.count→(I→ℝ)→ℝ) (hP:∀c,Differentiable ℝ (P c))
    (D:ExteriorData I) (t:ℝ):
    deriv (fun s=>R.wf L ε z P (ray D s)) t=
      (∑c, (fderiv ℝ (R.physicalWeight L ε z c) (ray D t) (dir D)*P c (ray D t)
        +R.physicalWeight L ε z c (ray D t)*fderiv ℝ (P c) (ray D t) (dir D)))+
        ε*fderiv ℝ (R.rareGap L z) (ray D t) (dir D):=by
  have rayD:=has_ray D t
  have d (c:Fin H.count):=(((R.weight_smooth L ε z c).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t rayD).mul
    ((hP c).differentiableAt.hasFDerivAt.comp_hasDerivAt t rayD)
  have dg:=((R.gap_smooth L z).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t rayD
  have T:=(HasDerivAt.sum (u:=Finset.univ) (fun c _=>d c)).add (dg.const_mul ε)
  convert T.deriv using 1
  · congr 1;funext s;simp [wf]

theorem wf_gradient_error (L ε:ℝ) (z:RareAtlas.Z (V:=V)) (P Q:Fin H.count→(I→ℝ)→ℝ)
    (hP:∀c,Differentiable ℝ (P c)) (hQ:∀c,Differentiable ℝ (Q c)) (D:ExteriorData I) (t:ℝ):
    deriv (fun s=>R.wf L ε z P (ray D s)) t-deriv (fun s=>R.wf L ε z Q (ray D s)) t =
      ∑c,(fderiv ℝ (R.physicalWeight L ε z c) (ray D t) (dir D)*(P c (ray D t)-Q c (ray D t))+
        R.physicalWeight L ε z c (ray D t)*(fderiv ℝ (P c) (ray D t) (dir D)-fderiv ℝ (Q c) (ray D t) (dir D))):=by
  rw [R.wf_deriv L ε z P hP,R.wf_deriv L ε z Q hQ]
  simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib];ring

#print axioms window_weight_budget
#print axioms wf_gradient_error
end Release007.Graded.RareAtlas