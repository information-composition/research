import Release007.AnalyticCentralDPI
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-! # Analyticity and the exact central derivatives of Eq. (7)
No assumption that the log matrices commute.  The Gibbs optimizer supplies a
global touching affine lower support on every sum-one line; differentiability
then identifies its slope with the true derivative. -/
noncomputable section
open Matrix Set Filter NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Center
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

theorem moment_analytic (H : K→Operator I) (α : K→ℝ) : AnalyticAt ℝ (moment H) α := by
  have hg : AnalyticAt ℝ (logMean H) α := by
    apply Finset.analyticAt_fun_sum;intro i _
    exact ((ContinuousLinearMap.proj i : (K→ℝ)→L[ℝ]ℝ).analyticAt α).smul analyticAt_const
  have hx := (NormedSpace.exp_analytic (𝕂:=ℝ) (logMean H α)).comp hg
  let tr := (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap
  exact (Complex.reCLM.analyticAt _).comp ((tr.analyticAt _).comp hx)

theorem optimizer_at_vertex [DecidableEq K] (H : K→Operator I) (h : ∀i,(H i).PosDef) (a : K) :
    optimizer H (Pi.single a 1)=H a := by
  have eq : logMean H (Pi.single a 1)=CFC.log (H a) := by
    unfold logMean
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj;simp [Pi.single_eq_of_ne hj]
    · simp
  rw [optimizer,eq,CFC.exp_log (H a) (h a).isStrictlyPositive]

/-- Exact scalar derivative along every tangent direction on the whole
affine exponent space (not merely one-sided derivatives from the simplex). -/
theorem moment_derivative (H : K→Operator I) (α β : K→ℝ) (hα : ∑i,α i=1) (hβ : ∑i,β i=0) :
    HasDerivAt (fun t : ℝ=>moment H (fun i=>α i+t*β i))
      (-(∑i,β i*Graded.rawKL (optimizer H α) (H i))) 0 := by
  let x (t : ℝ) (i : K) := α i+t*β i
  let m (t : ℝ):=moment H (x t)
  let R:=optimizer H α
  let d:=∑i,β i*Graded.rawKL R (H i)
  have x0 : x 0=α := by ext i;simp [x]
  have hs (t : ℝ) : (∑i,x t i)=1 := by simp [x,Finset.sum_add_distrib,←Finset.mul_sum,hα,hβ]
  have tangent (t : ℝ) : freeEnergy H (x t) R=freeEnergy H α R-t*d := by
    simp only [freeEnergy,x,d,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    ring
  have low (t : ℝ) : m 0≤m t+t*d := by
    have hb:=(gibbs H (hs t)).1 _ (optimizer_pos H α)
    rw [tangent,(gibbs H hα).2] at hb
    change moment H (x 0)≤ moment H (x t)+t*d
    rw [x0];linarith
  have hmin : IsLocalMin (fun t=>m t+t*d) 0 :=
    Filter.Eventually.of_forall (fun t=>by simpa using low t)
  have analyticX : AnalyticAt ℝ x 0 :=
    AnalyticAt.pi (fun i=>analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  have df : HasDerivAt m (deriv m 0) 0 :=
    ((moment_analytic H _).comp analyticX).differentiableAt.hasDerivAt
  have eq:=hmin.hasDerivAt_eq_zero (df.add ((hasDerivAt_id 0).mul_const d))
  have e : deriv m 0= -d := by
    simp only [one_mul] at eq
    linarith
  exact e ▸ df

/-- The ordered KL is exactly minus the outgoing first derivative from
vertex a to vertex b, even when all conditional states fail to commute. -/
theorem vertex_derivative [DecidableEq K] (H : K→Operator I) (h : ∀i,(H i).PosDef) (a b : K) :
    HasDerivAt (fun t : ℝ=>moment H (fun i=>(Pi.single a 1 : K→ℝ) i+t*((Pi.single b 1 : K→ℝ) i-(Pi.single a 1 : K→ℝ) i)))
      (-Graded.rawKL (H a) (H b)) 0 := by
  let β : K→ℝ := fun i=>(Pi.single b 1 : K→ℝ) i-(Pi.single a 1 : K→ℝ) i
  have one (k:K) : (∑i,(Pi.single k 1 : K→ℝ) i)=1 := by
    classical
    simp
  have hv : (∑i,β i)=0 := by simp [β,Finset.sum_sub_distrib,one]
  have e:=moment_derivative H (Pi.single a 1) β (one a) hv
  rw [optimizer_at_vertex H h a] at e
  have pick (k:K) (f:K→ℝ) : (∑i,(Pi.single k 1 : K→ℝ) i*f i)=f k := by
    classical
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ h;simp [Pi.single_eq_of_ne h]
    · simp
  have hself : Graded.rawKL (H a) (H a)=0 := by simp [Graded.rawKL]
  simpa only [β,sub_mul,Finset.sum_sub_distrib,pick,hself,sub_zero] using e

#print axioms moment_analytic
#print axioms moment_derivative
#print axioms vertex_derivative
end Release007.Analytic.Center