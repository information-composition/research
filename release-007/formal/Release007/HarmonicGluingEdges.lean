import Release007.HarmonicGluingFinish
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Concrete order-one entropy and finite scalar tests from the effective moment curve
At matched row mass and unit denominator the common spectator has no derivative
contribution whatsoever. Strict derivatives are requested only on ordered vertex edges. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
variable {I X Y F:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype F]
def edge (i j:I) (s:ℝ):I→ℝ:=fun a=>Analytic.vertex i a+s*(Analytic.vertex j a-Analytic.vertex i a)
theorem edge_zero (i j:I):edge i j 0=Analytic.vertex i:=by funext z;simp [edge]
theorem score_edge (p:Table I X) (i j:I) (s:ℝ) (x:X):Graded.score (edge i j s) p x=
    Real.log (p i x)+s*(Real.log (p j x)-Real.log (p i x)):=by
  unfold Graded.score edge
  simp only [add_mul,mul_assoc,sub_mul,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [Analytic.vertex,ite_mul]
theorem moment_edge (p:Table I X) (hp:Positive p) (i j:I) (s:ℝ):
    Analytic.moment p (edge i j s)=∑x,p i x*Real.exp (s*(Real.log (p j x)-Real.log (p i x))):=by
  change (∑x,Real.exp (Graded.score (edge i j s) p x))=_
  simp only [score_edge,Real.exp_add,Real.exp_log (hp _ _)]
theorem vertex_kl_derivative (p:Table I X) (hp:Positive p) (i j:I):
    HasDerivAt (fun s:ℝ=>Analytic.moment p (edge i j s)) (-kl p i j) 0:=by
  simp_rw [moment_edge p hp i j]
  have h:HasDerivAt (fun s:ℝ=>∑x,p i x*Real.exp (s*(Real.log (p j x)-Real.log (p i x))))
       (∑x,p i x*(Real.log (p j x)-Real.log (p i x))) 0:=by
    apply HasDerivAt.fun_sum
    intro x _
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (Real.log (p j x)-Real.log (p i x))).exp.const_mul (p i x))
  convert h using 1
  unfold kl;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro x _;ring
def effective (p:Table I X) (q:Table I Y) (F₀:Table I F) (α:I→ℝ):ℝ:=
    (Analytic.moment p α-Analytic.moment q α)/Analytic.moment F₀ α
theorem effective_edge [Nonempty F] (p:Table I X) (q:Table I Y) (F₀:Table I F) (hp:Positive p) (hq:Positive q)
    (hf:Positive F₀) (nf:Normalized F₀) (i j:I) (h:mass p i=mass q i):
    HasDerivAt (fun s:ℝ=>effective p q F₀ (edge i j s)) (kl q i j-kl p i j) 0:=by
  have h₀:=((vertex_kl_derivative p hp i j).sub (vertex_kl_derivative q hq i j)).div
    (vertex_kl_derivative F₀ hf i j) (Analytic.moment_pos _ _).ne'
  simp only [Pi.sub_apply] at h₀
  rw [edge_zero,Analytic.moment_vertex p hp,Analytic.moment_vertex q hq,Analytic.moment_vertex F₀ hf,nf i] at h₀
  change (∑x,p i x)=(∑y,q i y) at h
  simpa only [effective,h,sub_self,zero_mul,sub_zero,mul_one,one_pow,div_one,sub_neg_eq_add,add_comm,sub_eq_add_neg,neg_zero,neg_neg,zero_add,add_zero] using h₀

/-- The operational FFHT tests from a *single* concrete scalar function and a true score certificate.
For strict deficits this requires NO central nor finite edge data. -/
theorem certificate_of_effective [Nonempty F] [Nonempty I] (p:Table I X) (q:Table I Y) (F₀:Table I F)
    (hp:Positive p) (hq:Positive q) (hf:Positive F₀) (nf:Normalized F₀)
    (Φ:(I→ℝ)→ℝ) (eq:∀α,effective p q F₀ α=Φ α)
    (he:∀D:Harmonic.ExteriorData I,∀s>0,0<Φ (ray D s)) (ht:Tropical p q)
    (caseH:(∀i,mass q i<mass p i) ∨
      ((∀i,mass p i=mass q i) ∧ (∀α,Central α→Φ α<0) ∧
        ∀i j:I,i≠j→deriv (fun s:ℝ=>Φ (edge i j s)) 0<0)) : ResidualCertificate p q:=by
  classical
  rcases isEmpty_or_nonempty Y with hy|ny
  · exact Or.inl hy
  rcases isEmpty_or_nonempty X with hx|nx
  · have absurdExt:False:=by
      let i:=Classical.choice ‹Nonempty I›
      have pos:0<mass q i:=Finset.sum_pos (fun y _=>hq i y) Finset.univ_nonempty
      have zero:mass p i=0:=by simp [mass]
      rcases caseH with h|h
      · linarith [h i]
      · linarith [h.1 i]
    exact absurdExt.elim
  have ext:ExteriorMoments p q:=by
    intro D s hs
    have z:=he D s hs
    rw [←eq] at z
    exact sub_pos.mp ((div_pos_iff_of_pos_right (Analytic.moment_pos _ _)).mp z)
  refine Or.inr ⟨nx,ny,?_⟩
  rcases caseH with hd|⟨hm,hc,hk⟩
  · exact Or.inl ⟨hd,ext,ht⟩
  · refine Or.inr ⟨hm,⟨?_,ext,ht,?_⟩⟩
    · intro α hα
      have z:=hc α hα;rw [←eq] at z
      change (Analytic.moment p α-Analytic.moment q α)/Analytic.moment F₀ α<0 at z
      exact sub_neg.mp (lt_of_not_ge (fun h0=>not_lt_of_ge (div_nonneg h0 (Analytic.moment_pos _ _).le) z))
    · intro i j hij
      have e:=effective_edge p q F₀ hp hq hf nf i j (hm i)
      simp_rw [eq] at e
      rw [←sub_neg];exact e.deriv ▸ hk i j hij

end Release007.StrictRaw
#print axioms Release007.StrictRaw.certificate_of_effective


