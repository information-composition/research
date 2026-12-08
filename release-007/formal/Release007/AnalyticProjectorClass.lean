import Release007.AnalyticSchur
import Release007.AnalyticProjectorScale
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Irreducible projector-scale classes across independently sized flags
The classification acts on actual rectangular intertwiners. No identification
of labels or pre-agreed dimensions is imposed. A local identity for a fixed
Kraus block extends entry by entry to the whole real axis. -/
noncomputable section
open Matrix Set
open scoped Matrix ComplexOrder BigOperators Topology
namespace Release007.Analytic.ProjectorClass
open Release007.Analytic.Schur Release007.Analytic.ProjectorScale
variable {I O V : Type*} [Fintype I] [Fintype O] [Fintype V]
 [DecidableEq I] [DecidableEq O] [DecidableEq V]
abbrev Mat (I : Type*) := Matrix I I ℂ

def EntryAnalytic (P : ℝ→Mat I) := ∀i j,AnalyticOnNhd ℝ (fun t => P t i j) univ

omit [DecidableEq I] [DecidableEq O] in
/-- Analytic continuation of a fixed rectangular intertwiner, proved on the
scalar entries rather than assuming an operator-valued continuation lemma. -/
theorem extend_intertwiner (P : ℝ→Mat I) (Q : ℝ→Mat O) (hP : EntryAnalytic P)
    (hQ : EntryAnalytic Q) (K : Matrix O I ℂ) (r s : ℝ)
    {a b : ℝ} (ha : a<b) (he : ∀t∈Ioo a b,Q (t/s)*K=K*P (t/r)) :
    ∀t,Q (t/s)*K=K*P (t/r) := by
  have scale (z u : ℝ) : AnalyticAt ℝ (fun t:ℝ => t/u) z := by simp only [div_eq_mul_inv];fun_prop
  intro t
  ext i j
  have lhs : AnalyticOnNhd ℝ (fun t => (Q (t/s)*K) i j) univ := by
    intro z _
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro k _
    exact ((hQ i k (z/s) (mem_univ _)).comp (f:=fun t:ℝ => t/s) (x:=z) (scale z s)).mul analyticAt_const
  have rhs : AnalyticOnNhd ℝ (fun t => (K*P (t/r)) i j) univ := by
    intro z _
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro k _
    exact analyticAt_const.mul ((hP k j (z/r) (mem_univ _)).comp (f:=fun t:ℝ => t/r) (x:=z) (scale z r))
  exact congrFun (analytic_interval_id _ _ lhs rhs ha (fun t ht => congrFun (congrFun (he t ht) i) j)) t

omit [Fintype I] [DecidableEq I] in
private theorem continuous_entry {P : ℝ→Mat I} (hP : EntryAnalytic P) : Continuous P := by
  exact continuous_pi (fun i => continuous_pi (fun j => continuousOn_univ.1 (hP i j).continuousOn))

/-- Equivalence of possibly DIFFERENT matrix alphabets with specified scale.
The parameter convention is P(t)=U Q(t/s) U†. -/
def Matches (P : ℝ→Mat I) (Q : ℝ→Mat O) (s : ℝ) : Prop :=
  0<s ∧ ∃U : Matrix I O ℂ, Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ ∀t,P t=U*Q (t/s)*Uᴴ

theorem matches_refl (P : ℝ→Mat I) : Matches P P 1 :=
  ⟨one_pos,1,by simp,by simp,by simp⟩

theorem matches_symm {P : ℝ→Mat I} {Q : ℝ→Mat O} {s : ℝ}
    (h : Matches P Q s) : Matches Q P s⁻¹ := by
  obtain ⟨hs,U,hU,hV,H⟩ := h
  refine ⟨inv_pos.2 hs,Uᴴ,by simpa using hV,by simpa using hU,?_⟩
  intro t
  rw [H,div_inv_eq_mul,mul_div_cancel_right₀ _ hs.ne',conjTranspose_conjTranspose]
  calc
    _ = ((Uᴴ*U)*Q t)*(Uᴴ*U) := by rw [hU];simp
    _ = _ := by simp only [Matrix.mul_assoc]

theorem matches_trans {P : ℝ→Mat I} {Q : ℝ→Mat O} {R : ℝ→Mat V} {s r : ℝ}
    (h : Matches P Q s) (h' : Matches Q R r) : Matches P R (s*r) := by
  obtain ⟨hs,U,hU,hV,H⟩ := h
  obtain ⟨hr,W,hW,hZ,J⟩ := h'
  refine ⟨mul_pos hs hr,U*W,?_,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U W,hU,Matrix.one_mul,hW]
  · rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc W Wᴴ Uᴴ,hZ,Matrix.one_mul,hV]
  · intro t
    rw [H,J,div_div,conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private def hsSquare (X : Mat I) : ℝ := (Xᴴ*X).trace.re

omit [DecidableEq I] in
private theorem hsSquare_zero {X : Mat I} : hsSquare X=0 ↔ X=0 := by
  constructor
  · intro h
    have hh := RCLike.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X).trace_nonneg
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1
    exact Complex.ext h (by simpa using hh.2)
  · rintro rfl;simp [hsSquare]

omit [DecidableEq O] in
private theorem hsSquare_rect (U : Matrix O I ℂ) (hU : Uᴴ*U=1) (X : Mat I) :
    hsSquare (U*X*Uᴴ)=hsSquare X := by
  unfold hsSquare
  congr 1
  calc
    _ = (U*(Xᴴ*X)*Uᴴ).trace := by
      congr 1
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
      calc
        _ = U*Xᴴ*(Uᴴ*U)*X*Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU,Matrix.mul_one];simp only [Matrix.mul_assoc]
    _ = (Uᴴ*(U*(Xᴴ*X))).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [←Matrix.mul_assoc,hU,Matrix.one_mul]

/-- Uniqueness of positive scale with rectangular unitaries, via Hilbert–Schmidt
distance to the value at zero; continuity at zero suffices. -/
theorem matches_unique {P : ℝ→Mat I} {Q : ℝ→Mat O} {r s : ℝ}
    (hc : ContinuousAt Q 0) (hn : ∃t,Q t≠Q 0) (h₁ : Matches P Q r) (h₂ : Matches P Q s) :
    r=s := by
  obtain ⟨hr,U,hU,hU',h₁⟩ := h₁
  obtain ⟨hs,V,hV,hV',h₂⟩ := h₂
  by_contra hne
  let F (t : ℝ) := hsSquare (Q t-Q 0)
  have hcomp (W : Matrix I O ℂ) (hW : Wᴴ*W=1) (d : ℝ)
      (h : ∀t,P t=W*Q (t/d)*Wᴴ) (t : ℝ) : hsSquare (P t-P 0)=F (t/d) := by
    rw [h t,h 0,zero_div,←Matrix.sub_mul,←Matrix.mul_sub,hsSquare_rect W hW]
  have hscale (t) : F t=F ((r/s)*t) := by
    have e := (hcomp U hU r h₁ (r*t)).symm.trans (hcomp V hV s h₂ (r*t))
    rwa [mul_div_cancel_left₀ _ hr.ne',show r*t/s=(r/s)*t by ring] at e
  have cF : ContinuousAt F 0 := by dsimp [F,hsSquare];fun_prop
  obtain ⟨t,ht⟩ := hn
  have h := dilation_constant F cF (div_pos hr hs) (fun hh => hne ((div_eq_one_iff_eq hs.ne').1 hh)) hscale t
  have hz : hsSquare (Q t-Q 0)=0 := by simpa [F,hsSquare] using h
  exact ht (sub_eq_zero.1 (hsSquare_zero.1 hz))

/-- On a single open common sign interval, a nonzero rectangular block forces
both global unitary equivalence and the *exact* effective shift. -/
theorem local_matches [Nonempty I] [Nonempty O]
    (P : ℝ→Mat I) (Q : ℝ→Mat O) (hP : EntryAnalytic P) (hQ : EntryAnalytic Q)
    (hp : Schur.Irreducible P) (hq : Schur.Irreducible Q)
    (hPh : ∀t,(P t).IsHermitian) (hQh : ∀t,(Q t).IsHermitian)
    (K : Matrix O I ℂ) (hn : K≠0) {r s a b : ℝ} (hr : 0<r) (hs : 0<s)
    (hab : a<b) (he : ∀t∈Ioo a b,Q (t/s)*K=K*P (t/r)) :
    Matches Q P (r/s) := by
  have hG := extend_intertwiner P Q hP hQ K r s hab he
  have full (t) : Q t*K=K*P (t/(r/s)) := by
    have e := hG (t*s)
    rwa [mul_div_cancel_right₀ _ hs.ne',show t*s/r=t/(r/s) by field_simp] at e
  have hp' : Schur.Irreducible (fun t => P (t/(r/s))) := by
    intro W h
    apply hp W
    intro t v hv
    simpa [mul_div_cancel_right₀ _ (div_pos hr hs).ne'] using h (t*(r/s)) v hv
  obtain ⟨c,U,hc,hrep,hU,hV,hrel⟩ := intertwiner_unitary _ _ hp' hq (fun t => hPh _) hQh K hn full
  exact ⟨div_pos hr hs,U,hU,hV,hrel⟩

#print axioms local_matches
#print axioms matches_unique
end Release007.Analytic.ProjectorClass
