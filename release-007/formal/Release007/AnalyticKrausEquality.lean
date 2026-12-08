import Release007.AnalyticQuantumHinge
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel

/-! # Release 007 §3.2: TNI Kraus equality intertwines each rectangular block
A common input Hilbert space is allowed to feed arbitrarily many output flags with
different dimensions. This is an explicit sum-of-squares, not a commutativity premise.
-/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {J : A → Type*} [∀a, Fintype (J a)] [∀a, DecidableEq (J a)]

def pull (K : (a:A) → Matrix (J a) I ℂ) (Q : (a:A) → Mat (J a)) : Mat I :=
  ∑ a, (K a)ᴴ * Q a * K a

def totalK (K : (a:A) → Matrix (J a) I ℂ) : Mat I := ∑a,(K a)ᴴ*K a

/-- Every effect is pulled back to an effect by any TNI Kraus family. -/
theorem pull_effect (K : (a:A)→Matrix (J a) I ℂ) (Q : (a:A)→Mat (J a))
    (htni : ((1:Mat I)-totalK K).PosSemidef) (hq : ∀a,Effect (Q a)) :
    Effect (pull K Q) := by
  have h₁ : 0 ≤ pull K Q :=
    Finset.sum_nonneg (fun a _ => ((hq a).1.conjTranspose_mul_mul_same (K a)).nonneg)
  have h₂ : 0 ≤ pull K (fun a => 1-Q a) :=
    Finset.sum_nonneg (fun a _ => ((hq a).2.conjTranspose_mul_mul_same (K a)).nonneg)
  have h : (1:Mat I)-pull K Q = (1-totalK K)+pull K (fun a => 1-Q a) := by
    unfold pull totalK
    simp only [Matrix.mul_sub,Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
    abel
  exact ⟨h₁.posSemidef, h ▸ (add_nonneg htni.nonneg h₂).posSemidef⟩

omit [DecidableEq I] [∀a, DecidableEq (J a)] in
/-- Trace pairing of the actual Schrödinger and Heisenberg Kraus maps,
allowing different dimensions in all summands. -/
theorem pull_trace (K : (a:A)→Matrix (J a) I ℂ) (Q : (a:A)→Mat (J a)) (X : Mat I) :
    ((pull K Q)*X).trace = ∑a,(Q a*(K a*X*(K a)ᴴ)).trace := by
  simp only [pull,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ((K a)ᴴ*(Q a*(K a*X))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Q a*(K a*X))*(K a)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

omit [∀a, DecidableEq (J a)] in
/-- For projections, equality in the effect pullback forces *each* Kraus
amplitude to intertwine. No inverse, lower eigenvalue bound or TP assumption
is made on the transformation. -/
theorem pull_projection_intertwines (K : (a:A)→Matrix (J a) I ℂ) (Q : (a:A)→Mat (J a))
    (P : Mat I) (hP : P.IsHermitian) (hPP : P*P=P)
    (hQ : ∀a,(Q a).IsHermitian) (hQQ : ∀a,Q a*Q a=Q a)
    (htni : ((1:Mat I)-totalK K).PosSemidef) (hpull : pull K Q=P) :
    ∀a, Q a * K a = K a * P := by
  let D (a:A) := Q a * K a - K a * P
  have expand (a : A) : (D a)ᴴ*D a =
      ((K a)ᴴ*Q a*K a) - ((K a)ᴴ*Q a*K a)*P - P*((K a)ᴴ*Q a*K a) +
      (P*((K a)ᴴ*K a))*P := by
    have hflip : Q a*(Q a*K a)=Q a*K a := by rw [←Matrix.mul_assoc,hQQ]
    simp only [D,conjTranspose_sub,conjTranspose_mul,hP.eq,(hQ a).eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,hflip]
    abel
  have hs : ∑a,(D a)ᴴ*D a = P*(totalK K)*P-P := by
    simp_rw [expand]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Matrix.sum_mul,←Matrix.mul_sum,← Matrix.sum_mul,←Matrix.mul_sum]
    change pull K Q - pull K Q * P - P*pull K Q + P*totalK K*P = _
    rw [hpull,hPP]; abel
  have hdef : (P*((1:Mat I)-totalK K)*P).PosSemidef := by
    simpa only [hP.eq] using htni.conjTranspose_mul_mul_same P
  have he : (∑a,(D a)ᴴ*D a) + P*((1:Mat I)-totalK K)*P = 0 := by
    rw [hs, Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hPP]; abel
  have hnon (a : A) : 0 ≤ (D a)ᴴ*D a := (posSemidef_conjTranspose_mul_self _).nonneg
  intro a
  have hle : (D a)ᴴ*D a ≤ ∑i,(D i)ᴴ*D i :=
    Finset.single_le_sum (fun j (_:j∈Finset.univ) => hnon j) (Finset.mem_univ a)
  have hle' : (D a)ᴴ*D a ≤ 0 := he ▸ (hle.trans (le_add_of_nonneg_right hdef.nonneg))
  exact sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 (le_antisymm hle' (hnon a)))

/-- Section 3.2 at a single nonsingular input threshold: saturation of the actual
trace test implies intertwining for every rectangular Kraus block. The output may
be a finite direct sum; it suffices that its optimizing effects are projections. -/
theorem equality_intertwines (K : (a:A)→Matrix (J a) I ℂ) (Q : (a:A)→Mat (J a))
    {X : Mat I} (hX : X.IsHermitian) (hinv : ∀i,hX.eigenvalues i≠0)
    (htni : ((1:Mat I)-totalK K).PosSemidef)
    (hQ : ∀a,Effect (Q a)) (hQQ : ∀a,Q a*Q a=Q a)
    (he : ((∑a,(Q a*(K a*X*(K a)ᴴ)).trace):ℂ).re=positiveTrace hX) :
    ∀a, Q a*K a=K a*positiveProjector hX := by
  have he' : ((pull K Q)*X).trace.re=positiveTrace hX := by rw [pull_trace]; exact he
  have hp := unique_maximizer hX (pull_effect K Q htni hQ) hinv he'
  exact pull_projection_intertwines K Q _ (projector_attains hX).1.1.1
    (projector_attains hX).2.1 (fun a => (hQ a).1.1) hQQ htni hp

section CommonOutput
variable {O : Type*} [Fintype O] [DecidableEq O]

def push (K : A→Matrix O I ℂ) (X : Mat I) : Mat O := ∑a,K a*X*(K a)ᴴ

omit [DecidableEq I] [DecidableEq O] in
theorem push_pairing (K : A→Matrix O I ℂ) (X : Mat I) (Q : Mat O) :
    (Q*push K X).trace = ((pull K (fun _ => Q))*X).trace := by
  rw [pull_trace,push,Matrix.mul_sum,trace_sum]

/-- The actual TNI map contracts tr(X)₊ for arbitrary Hermitian X, even if singular. -/
theorem positive_hinge_contraction (K : A→Matrix O I ℂ) {X : Mat I} {Y : Mat O}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hmap : push K X=Y)
    (htni : ((1:Mat I)-totalK K).PosSemidef) : positiveTrace hY ≤ positiveTrace hX := by
  have hend := (projector_attains hY).2.2
  calc
    _ = ((positiveProjector hY)*Y).trace.re := hend.symm
    _ = ((positiveProjector hY)*push K X).trace.re := congrArg (fun B => (positiveProjector hY*B).trace.re) hmap.symm
    _ = ((pull K (fun _ => positiveProjector hY))*X).trace.re := by rw [push_pairing]
    _ ≤ _ := true_positive_trace hX _ (pull_effect K _ htni (fun _ => (projector_attains hY).1))

/-- At equality every genuine Kraus map carries the nonsingular input's two spectral
subspaces into the corresponding output spectral subspaces. This is the operator
assertion driving the common-grid decomposition of §3.2. -/
theorem equal_hinges_intertwine (K : A→Matrix O I ℂ) {X : Mat I} {Y : Mat O}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hmap : push K X=Y)
    (htni : ((1:Mat I)-totalK K).PosSemidef) (hinv : ∀i,hX.eigenvalues i≠0)
    (he : positiveTrace hY=positiveTrace hX) :
    ∀a, positiveProjector hY*K a=K a*positiveProjector hX := by
  apply equality_intertwines K (fun _ => positiveProjector hY) hX hinv htni
    (fun _ => (projector_attains hY).1) (fun _ => (projector_attains hY).2.1)
  rw [←pull_trace,←push_pairing,hmap,(projector_attains hY).2.2,he]
end CommonOutput

#print axioms equal_hinges_intertwine
#print axioms positive_hinge_contraction
#print axioms pull_effect
#print axioms pull_trace
#print axioms pull_projection_intertwines
#print axioms equality_intertwines
end Release007.Analytic.QuantumHinge
