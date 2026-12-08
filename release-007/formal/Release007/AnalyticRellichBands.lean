import Release007.AnalyticBreakpoints
import Release007.AnalyticProjectorClass
import Mathlib.Topology.Order.IntermediateValue
/-! # Sign-band continuation supplied by a real Rellich diagonalization
The external matrix perturbation theorem is NOT introduced as an axiom.
Given its usual, independently checkable eigenvector/eigenvalue data, every
subsequent analytic sign-extension and identification with the true optimizing
projector on a nonsingular band is proved here. -/
noncomputable section
open Set Matrix Unitary
open scoped BigOperators Matrix ComplexOrder
namespace Release007.Analytic.QuantumHinge
open ProjectorClass
variable {I : Type*} [Fintype I] [DecidableEq I]

structure RellichData (X : ℝ→Mat I) where
  vec : ℝ→unitary (Mat I)
  val : ℝ→I→ℝ
  avec : EntryAnalytic (fun z => (vec z : Mat I))
  aval : ∀j,AnalyticOnNhd ℝ (fun z => val z j) univ
  diagonalizes : ∀z,X z=conjStarAlgAut ℂ (Mat I) (vec z) (diagonalPencil (val z))

omit [DecidableEq I] in
private theorem entry_mul {A B : ℝ→Mat I} (hA : EntryAnalytic A) (hB : EntryAnalytic B) :
    EntryAnalytic (fun t => A t*B t) := by
  intro i j t ht
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun k _ => (hA i k t ht).mul (hB k j t ht))

omit [Fintype I] [DecidableEq I] in
private theorem entry_star {A : ℝ→Mat I} (hA : EntryAnalytic A) :
    EntryAnalytic (fun t => (A t)ᴴ) := by
  intro i j t ht
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (f:=fun z => A z j i) (hA j i t ht)

def RellichData.continued {X : ℝ→Mat I} (D : RellichData X) (z t : ℝ) :=
  conjStarAlgAut ℂ (Mat I) (D.vec t) (diagonalSign (D.val z))

theorem RellichData.continued_analytic {X : ℝ→Mat I} (D : RellichData X) (z : ℝ) :
    EntryAnalytic (D.continued z) := by
  let K := diagonalSign (D.val z)
  have hc : EntryAnalytic (fun _ : ℝ => K) := fun _ _ _ _ => analyticAt_const
  exact entry_mul (entry_mul D.avec hc) (entry_star D.avec)

theorem RellichData.continued_projector {X : ℝ→Mat I} (D : RellichData X) (z t : ℝ) :
    Effect (D.continued z t) ∧ D.continued z t*D.continued z t=D.continued z t := by
  exact ⟨(rotate_effect _ _).2 (sign_effect _),by unfold RellichData.continued;rw [←map_mul,sign_idempotent]⟩

private theorem canonical_from_diagonal {X : Mat I} (hX : X.IsHermitian)
    (U : unitary (Mat I)) (v : I→ℝ)
    (hD : X=conjStarAlgAut ℂ _ U (diagonalPencil v))
    (hn : ∀i,hX.eigenvalues i≠0) :
    conjStarAlgAut ℂ _ U (diagonalSign v)=positiveProjector hX := by
  let E := conjStarAlgAut ℂ (Mat I) U (diagonalSign v)
  have hE : Effect E := (rotate_effect _ _).2 (sign_effect _)
  have hval : (E*X).trace.re=∑i,max (v i) 0 := by
    rw [hD];dsimp only [E];rw [←map_mul,rotate_trace,diagonal_attained]
  have Hb := true_positive_trace hX E hE
  rw [hval] at Hb
  have Hbest := projector_attains hX
  let e := conjStarAlgAut ℂ (Mat I) U
  have hdiag : e.symm X=diagonalPencil v := by rw [hD];exact e.symm_apply_apply _
  have hrot : Effect (e.symm (positiveProjector hX)) := by
    rw [show e.symm=conjStarAlgAut ℂ _ (star U) from conjStarAlgAut_symm U]
    exact (rotate_effect _ _).2 Hbest.1
  have H := diagonal_bound hrot v
  rw [←hdiag,←map_mul,show e.symm=conjStarAlgAut ℂ _ (star U) from conjStarAlgAut_symm U,
      rotate_trace,Hbest.2.2] at H
  exact unique_maximizer hX hE hn (hval.trans (le_antisymm Hb H))

theorem RellichData.val_ne {X : ℝ→Mat I} (D : RellichData X) (t : ℝ) (ht : (X t).det≠0) (i : I) :
    D.val t i≠0 := by
  intro h
  apply ht
  rw [D.diagonalizes,conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,diagonalPencil,Matrix.det_diagonal]
  have hz : (∏j,((D.val t j):ℂ))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  rw [hz,mul_zero,zero_mul]

/-- The real-analytic projection defined along *all* real times is the optimizing
positive projector all through a specified connected nonsingular sign band. -/
theorem RellichData.continued_on_band {X : ℝ→Mat I} (D : RellichData X)
    (hX : ∀t,(X t).IsHermitian) {S : Set ℝ} (hS : IsPreconnected S)
    (hdet : ∀t∈S,(X t).det≠0) (z : ℝ) (hz : z∈S) (t : ℝ) (ht : t∈S) :
    D.continued z t=positiveProjector (hX t) := by
  have same (i : I) (x y : ℝ) (hx : x∈S) (hy : y∈S) (hpos : 0<D.val x i) :
      0<D.val y i := by
    by_contra! hbad
    have hc : ContinuousOn (fun z => D.val z i) S := (D.aval i).continuousOn.mono (subset_univ _)
    obtain ⟨w,hw,hw'⟩ := hS.intermediate_value hy hx hc (show (0:ℝ)∈Icc _ _ from ⟨hbad,hpos.le⟩)
    exact D.val_ne w (hdet w hw) i hw'
  have hsgn : diagonalSign (D.val z)=diagonalSign (D.val t) := by
    have iff' (i) : 0<D.val z i ↔ 0<D.val t i := ⟨same i z t hz ht,same i t z ht hz⟩
    simp only [diagonalSign,iff']
  have nonsingular (i) : (hX t).eigenvalues i≠0 := by
    intro h;apply hdet t ht
    rw [(hX t).det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  rw [RellichData.continued,hsgn]
  exact canonical_from_diagonal (hX t) (D.vec t) (D.val t) (D.diagonalizes t) nonsingular

omit [DecidableEq I] in
/-- The true component trace expression has an analytic extension past its
closed band (including exceptional endpoints). -/
theorem analytic_traced_pencil {P : ℝ→Mat I} (hP : EntryAnalytic P) (A B : Mat I) :
    AnalyticOnNhd ℝ (fun t => ((P t)*(A-t • B)).trace.re) univ := by
  have hpencil : EntryAnalytic (fun t : ℝ => A-t • B) := by
    intro i j t ht
    simp only [Matrix.sub_apply,Matrix.smul_apply]
    fun_prop
  have h := entry_mul hP hpencil
  intro t ht
  exact (Complex.reCLM.analyticAt _).comp (f:=fun z => ((P z)*(A-z • B)).trace)
      (Finset.analyticAt_fun_sum _ (fun k _ => h k k t ht))

#print axioms RellichData.continued_on_band
#print axioms analytic_traced_pencil
end Release007.Analytic.QuantumHinge
