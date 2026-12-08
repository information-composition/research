import Release007.AnalyticRellichBands
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-! # Actual Rellich data for a diagonal family and constant unitary rotations
These constructors introduce no external eigenvalue-selection assumption. -/
noncomputable section
open Matrix Unitary Set
open scoped Matrix BigOperators ComplexOrder
namespace Release007.Analytic.QuantumHinge
open ProjectorClass
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem entry_analytic_mul {A B : ℝ→Mat I} (ha : EntryAnalytic A) (hb : EntryAnalytic B) :
    EntryAnalytic (fun t=>A t*B t) := by
  intro i j t ht
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun k _=>(ha i k t ht).mul (hb k j t ht))

def diagonalRellich (a : ℝ→I→ℝ) (ha : ∀i,AnalyticOnNhd ℝ (fun t=>a t i) univ) :
    RellichData (fun t=>diagonalPencil (a t)) where
  vec _ := 1
  val := a
  avec := fun _ _ _ _=>analyticAt_const
  aval := ha
  diagonalizes t := by simp [conjStarAlgAut_apply]

/-- A fixed basis change, even to unrelated eigenvector coordinates, does not
affect the existence of actual analytic unitary eigenvectors. -/
def RellichData.rotate {X : ℝ→Mat I} (D : RellichData X) (U : unitary (Mat I)) :
    RellichData (fun t=>conjStarAlgAut ℂ (Mat I) U (X t)) where
  vec t := U*D.vec t
  val := D.val
  avec := entry_analytic_mul (fun _ _ _ _=>analyticAt_const) D.avec
  aval := D.aval
  diagonalizes t := (congrArg (conjStarAlgAut ℂ (Mat I) U) (D.diagonalizes t)).trans
    (conjStarAlgAut_mul_apply U (D.vec t) _).symm

def RellichData.of_eq {X Y : ℝ→Mat I} (D : RellichData X) (h : ∀t,Y t=X t) : RellichData Y where
  vec := D.vec
  val := D.val
  avec := D.avec
  aval := D.aval
  diagonalizes t := (h t).trans (D.diagonalizes t)

theorem real_sqrt_analytic {f : ℝ→ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) (hp : 0<f t) :
    AnalyticAt ℝ (fun s=>Real.sqrt (f s)) t := by
  have hl := hf.log hp
  have he := (hl.mul (analyticAt_const (v:=(1/2:ℝ)))).rexp
  apply he.congr
  filter_upwards [hf.continuousAt.eventually_const_lt hp] with s hs
  simp [Function.comp_apply,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hs]

#print axioms diagonalRellich
#print axioms RellichData.rotate
#print axioms real_sqrt_analytic
end Release007.Analytic.QuantumHinge