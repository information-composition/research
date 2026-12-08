import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Release 007 §3.2: uniqueness of the positive-pencil maximizing effect
This is a genuinely complex matrix statement, not a scalar/commuting restriction:
effects are arbitrary positive semidefinite matrices below the identity.
-/
noncomputable section
open Matrix Unitary
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ

def Effect (E : Mat I) : Prop := E.PosSemidef ∧ (1-E).PosSemidef

def diagonalPencil (r : I→ℝ) : Mat I := diagonal (fun i => (r i : ℂ))

def diagonalSign (r : I→ℝ) : Mat I := diagonal (fun i => if 0 < r i then 1 else 0)

omit [Fintype I] in
theorem sign_effect (r : I→ℝ) : Effect (diagonalSign r) := by
  constructor
  · apply PosSemidef.diagonal
    intro i
    by_cases hr : 0<r i <;> simp [hr]
  · have h : 1-diagonalSign r =
        diagonal (fun i => if 0 < r i then (0:ℂ) else 1) := by
      ext i j
      by_cases h : i=j
      · subst j; by_cases hr : 0<r i <;> simp [diagonalSign,hr]
      · simp [diagonalSign,h]
    rw [h]; apply PosSemidef.diagonal
    intro i; by_cases hr : 0<r i <;> simp [hr]

theorem sign_idempotent (r : I→ℝ) : diagonalSign r * diagonalSign r = diagonalSign r := by
  rw [diagonalSign,diagonal_mul_diagonal]
  congr 1
  funext i; split <;> simp

theorem zero_column_of_zero_diag {M : Mat I} (hM : M.PosSemidef) {j : I}
    (hj : M j j = 0) (i : I) : M i j=0 := by
  have hz : star (Pi.single j (1:ℂ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = 0 := by
    simp [Pi.star_single,hj]
  have h := congrFun ((hM.dotProduct_mulVec_zero_iff _).mp hz) i
  simpa [mulVec_single_one] using h

omit [Fintype I] in
theorem effect_diag {E : Mat I} (he : Effect E) (i : I) :
    0≤(E i i).re ∧ (E i i).re≤1 ∧ (E i i).im=0 := by
  have h := (RCLike.nonneg_iff.mp (he.1.diag_nonneg (i:=i)))
  have h' := (RCLike.nonneg_iff.mp (he.2.diag_nonneg (i:=i))).1
  change 0≤(E i i).re ∧ (E i i).im=0 at h
  change 0≤(((1:Mat I)-E) i i).re at h'
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h'
  exact ⟨h.1,by linarith,h.2⟩

theorem trace_diagonal_test (E : Mat I) (r : I→ℝ) :
    (E*diagonalPencil r).trace.re = ∑ i, (E i i).re*r i := by
  simp [diagonalPencil,Matrix.trace,Matrix.mul_diagonal,Complex.re_sum,Complex.mul_re]

theorem diagonal_bound {E : Mat I} (he : Effect E) (r : I→ℝ) :
    (E*diagonalPencil r).trace.re ≤ ∑i,max (r i) 0 := by
  rw [trace_diagonal_test]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨h0,h1,_⟩ := effect_diag he i
  rcases le_total 0 (r i) with hr|hr
  · rw [max_eq_left hr]; simpa using mul_le_mul_of_nonneg_right h1 hr
  · rw [max_eq_right hr]; exact mul_nonpos_of_nonneg_of_nonpos h0 hr

theorem diagonal_attained (r : I→ℝ) :
    (diagonalSign r * diagonalPencil r).trace.re = ∑i,max (r i) 0 := by
  rw [trace_diagonal_test]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : 0<r i <;> simp [diagonalSign,hr,le_of_lt,le_of_not_gt]

/-- In an invertible sign band, the maximizing effect is unique on every column,
even if the effect is not diagonal and the eigenvalues are degenerate. -/
theorem diagonal_equality {E : Mat I} (he : Effect E) (r : I→ℝ) (hr : ∀i,r i≠0)
    (h : (E*diagonalPencil r).trace.re = ∑i,max (r i) 0) : E=diagonalSign r := by
  rw [trace_diagonal_test] at h
  have hgap (i) : 0≤max (r i) 0-(E i i).re*r i := by
    obtain ⟨h0,h1,_⟩ := effect_diag he i
    rcases le_total 0 (r i) with hp|hn
    · rw [max_eq_left hp]; nlinarith [mul_nonneg (sub_nonneg.2 h1) hp]
    · rw [max_eq_right hn]; nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hn]
  have hs : (∑i,(max (r i) 0-(E i i).re*r i)) = 0 := by rw [Finset.sum_sub_distrib, h,sub_self]
  have eqt (i : I) := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hgap i)).1 hs i (Finset.mem_univ i)
  ext i j
  by_cases hp : 0<r j
  · have e := eqt j
    rw [max_eq_left hp.le] at e
    have hre : (E j j).re=1 := mul_right_cancel₀ (hr j) (by linarith : (E j j).re * r j=1*r j)
    have hc : E j j=1 := Complex.ext (by simpa using hre) (by simpa using (effect_diag he j).2.2)
    have hc' : ((1:Mat I)-E) j j=0 := by simp [hc]
    have hcol := zero_column_of_zero_diag he.2 hc' i
    rw [Matrix.sub_apply,sub_eq_zero] at hcol
    rw [← hcol]
    by_cases hij : i=j <;> simp [diagonalSign,hij,hp,Matrix.one_apply]
  · have hn : r j<0 := lt_of_le_of_ne (not_lt.1 hp) (hr j)
    have e := eqt j
    rw [max_eq_right hn.le] at e
    have hre : (E j j).re=0 := (mul_eq_zero.mp (show (E j j).re*r j=0 by linarith)).resolve_right (hr j)
    have hc : E j j=0 := Complex.ext (by simpa using hre) (by simpa using (effect_diag he j).2.2)
    rw [zero_column_of_zero_diag he.1 hc i]
    by_cases hij : i=j <;> simp [diagonalSign,hij,hp]

/-- Unitary change of basis preserves both effect inequalities. -/
theorem rotate_effect (U : unitary (Mat I)) (E : Mat I) :
    Effect (conjStarAlgAut ℂ _ U E) ↔ Effect E := by
  have hsub : 1-(conjStarAlgAut ℂ _ U E) = conjStarAlgAut ℂ _ U (1-E) := by rw [map_sub,map_one]
  unfold Effect
  rw [hsub,conjStarAlgAut_apply,conjStarAlgAut_apply]
  exact and_congr (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff)
    (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff)

theorem rotate_trace (U : unitary (Mat I)) (A : Mat I) :
    (conjStarAlgAut ℂ _ U A).trace=A.trace := by
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul]

def positiveTrace {A : Mat I} (hA : A.IsHermitian) := ∑i,max (hA.eigenvalues i) 0

def positiveProjector {A : Mat I} (hA : A.IsHermitian) : Mat I :=
  conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonalSign hA.eigenvalues)

theorem true_positive_trace {A : Mat I} (hA : A.IsHermitian) (E : Mat I) (hE : Effect E) :
    (E*A).trace.re ≤ positiveTrace hA := by
  let U := hA.eigenvectorUnitary
  have hdiag : conjStarAlgAut ℂ _ (star U) A = diagonalPencil hA.eigenvalues :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have h := diagonal_bound ((rotate_effect (star U) E).2 hE) hA.eigenvalues
  rw [←hdiag,←map_mul,rotate_trace] at h
  exact h

theorem projector_attains {A : Mat I} (hA : A.IsHermitian) :
    Effect (positiveProjector hA) ∧ positiveProjector hA*positiveProjector hA=positiveProjector hA ∧
    (positiveProjector hA*A).trace.re=positiveTrace hA := by
  refine ⟨(rotate_effect _ _).2 (sign_effect _),?_,?_⟩
  · unfold positiveProjector
    rw [←map_mul,sign_idempotent]
  · have hdiag : A = conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonalPencil hA.eigenvalues) :=
      hA.spectral_theorem
    calc
      _ = ((positiveProjector hA)*(conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonalPencil hA.eigenvalues))).trace.re := congrArg (fun B => (positiveProjector hA*B).trace.re) hdiag
      _ = _ := by unfold positiveProjector; rw [←map_mul,rotate_trace]; exact diagonal_attained _

/-- The unique-effect equality in (5), for any nonsingular COMPLEX Hermitian pencil.
The spectral nonzero condition concerns exactly this single threshold, not all thresholds. -/
theorem unique_maximizer {A E : Mat I} (hA : A.IsHermitian) (hE : Effect E)
    (hinv : ∀i, hA.eigenvalues i ≠ 0) (he : (E*A).trace.re=positiveTrace hA) :
    E=positiveProjector hA := by
  let U := hA.eigenvectorUnitary
  let e := conjStarAlgAut ℂ _ U
  have hdiag : e.symm A = diagonalPencil hA.eigenvalues := by
    rw [show e.symm = conjStarAlgAut ℂ _ (star U) from conjStarAlgAut_symm U]
    exact hA.conjStarAlgAut_star_eigenvectorUnitary
  have heff : Effect (e.symm E) := by
    rw [show e.symm = conjStarAlgAut ℂ _ (star U) from conjStarAlgAut_symm U]
    exact (rotate_effect (star U) E).2 hE
  have he' : (e.symm E * diagonalPencil hA.eigenvalues).trace.re = positiveTrace hA := by
    rw [←hdiag,←map_mul,show e.symm = conjStarAlgAut ℂ _ (star U) from conjStarAlgAut_symm U,
      rotate_trace]; exact he
  have hd := diagonal_equality heff _ hinv he'
  calc
    E = e (e.symm E) := (e.apply_symm_apply _).symm
    _ = _ := congrArg e hd

#print axioms true_positive_trace
#print axioms projector_attains
#print axioms unique_maximizer
#print axioms diagonal_bound
#print axioms diagonal_equality
end Release007.Analytic.QuantumHinge
