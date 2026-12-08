import Release007.AnalyticGibbsDerivative
import Release007.InductionPetzRecovery
/-! # Central equality ⇒ common recovery ⇒ strict central tests
This closes the central equality argument using an explicitly kernel-proved
Petz reverse family, not an entropy axiom or pairwise incompatible maps. -/
noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace Release007.Analytic.Center
open Release007.Induction.Quadratic Release007.Induction.Relative
variable {Z W V K : Type*} [Fintype Z] [Fintype W] [Fintype V] [Fintype K] [Nonempty K]
  {M : Z→Type*} {N : W→Type*} [∀z,Fintype (M z)] [∀w,Fintype (N w)]
  [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]

/-- The same reverse CPTP map recovers every active row at a central equality,
not just the one reference optimizer. -/
theorem central_sufficiency (T : KFamily M N V) (ht : tpFamily T)
    (H : K→(z:Z)→Operator (M z)) (J : K→(w:W)→Operator (N w))
    (hH : ∀i z,(H i z).PosDef) (hJ : ∀i w,(J i w).PosDef)
    (hm : ∀i w,mapped T (H i) w=J i w) (α : K→ℝ) (hα : ∀i,0≤α i) (hs : ∑i,α i=1)
    (eq : (∑z,moment (fun i=>H i z) α)=∑w,moment (fun i=>J i w) α) :
    ∃R : KFamily N M V,tpFamily R ∧ ∀i,0<α i→∀z,mapped R (J i) z=H i z := by
  classical
  let X(z:Z):=optimizer (fun i=>H i z) α
  let Y:=mapped T X
  have hx (z:Z) : (X z).PosDef:=optimizer_pos _ _
  have hy (w:W) : (Y w).PosDef := by
    let a:K:=Classical.arbitrary K
    apply mapped_faithful_comparison T (H a) X hx w
    rw [hm];exact hJ _ _
  obtain ⟨R,hrt,_,hR⟩:=common_petz T ht X Y hx hy (fun _=>rfl)
  refine ⟨R,hrt,?_⟩
  intro i hi
  exact hR (H i) (J i) (hH i) (hJ i) (hm i)
    ((central_dpi T ht H J hH hJ hm α hα hs).2 eq i hi)

/-- One strictly lost ordered KL pair with both weights positive forces
strict gain of the central moment. In particular, if every distinct ordered
pair is strict, every nonvertex exponent is strict. -/
theorem central_strict_of_pair (T : KFamily M N V) (ht : tpFamily T)
    (H : K→(z:Z)→Operator (M z)) (J : K→(w:W)→Operator (N w))
    (hH : ∀i z,(H i z).PosDef) (hJ : ∀i w,(J i w).PosDef)
    (hm : ∀i w,mapped T (H i) w=J i w) (α : K→ℝ) (hα : ∀i,0≤α i) (hs : ∑i,α i=1)
    (i j:K) (hi:0<α i) (hj:0<α j)
    (gap:(∑w,Graded.rawKL (J i w) (J j w))<∑z,Graded.rawKL (H i z) (H j z)) :
    (∑z,moment (fun k=>H k z) α)<∑w,moment (fun k=>J k w) α := by
  apply lt_of_le_of_ne (central_dpi T ht H J hH hJ hm α hα hs).1
  intro e
  obtain ⟨R,hR,ret⟩:=central_sufficiency T ht H J hH hJ hm α hα hs e
  exact (not_le_of_gt gap) (kl_dpi_and_rigidity R hR (J j) (J i) (H j) (H i) (hJ j) (hJ i) (hH i)
    (ret j hj) (ret i hi) (fun w=>canonical _ (hJ j w)) (fun w=>canonical _ (hJ i w))
    (fun z=>canonical _ (hH j z)) (fun z=>canonical _ (hH i z))).1

#print axioms central_sufficiency
#print axioms central_strict_of_pair
end Release007.Analytic.Center