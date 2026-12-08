import Release007.AnalyticCentralStrict
import Release007.AnalyticGibbsDerivative
import Release007.InductionFirstPadding
import Release007.InductionPencils
/-! # The actual normalized central exponent test, pulled back to the original flags -/
noncomputable section
open Matrix Set NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Center
variable {I K:Type*} [Fintype I] [DecidableEq I] [Fintype K]
theorem positive_scale (H:K→Operator I) (h:∀i,(H i).PosDef) (p α:K→ℝ) (hp:∀i,0<p i) :
    moment (fun i=>p i • H i) α=Real.exp (∑i,α i*Real.log (p i))*moment H α := by
  let s:=∑i,α i*Real.log (p i)
  have alg (i:K) : α i • algebraMap ℝ (Operator I) (Real.log (p i))=
      algebraMap ℝ (Operator I) (α i*Real.log (p i)):=by rw [Algebra.smul_def,map_mul]
  have e:logMean (fun i=>p i • H i) α=algebraMap ℝ (Operator I) s+logMean H α:=by
    simp only [logMean,CFC.log_smul' _ (hp _) (h _).isStrictlyPositive,smul_add,Finset.sum_add_distrib,alg,map_sum,s]
  have mem (X:Operator I): X∈Metric.eball 0 (expSeries ℝ (Operator I)).radius:=by rw [expSeries_radius_eq_top ℝ (Operator I)];exact edist_lt_top _ _
  rw [moment,optimizer,e,NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) (Algebra.commutes _ _) (mem _) (mem _),
    ←NormedSpace.algebraMap_exp_comm (𝔸:=Operator I) s,←Real.exp_eq_exp_ℝ,←Algebra.smul_def]
  change ((Real.exp s) • optimizer H α).trace.re=Real.exp s*(optimizer H α).trace.re
  rw [Matrix.trace_smul,Complex.smul_re];rfl

#print axioms positive_scale
end Release007.Analytic.Center

namespace Release007.Graded
open Release007.Analytic.Center Induction.Quadratic
variable {I X Y G:Type*} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def trueCenter (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (α:I→ℝ) :=
  ∑z:Occ a H.grade g,Real.exp (∑i,α i*Real.log (p i z.1.1))*Analytic.Center.moment (fun i=>H.block i z.1.2) α

def liftedState (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (i:I) (z:Occ a H.grade g) :
    Operator (Fin (H.dim z.1.2)):=p i z.1.1 • H.block i z.1.2

theorem lifted_maps (p:Table I X) (a:X→G) (q:Table I Y) (b:Y→G) (H:Flags I G) (g:G) {r:ℕ}
    (K:HKraus H (fun z:Occ a H.grade g=>z.1.2) (fun w:Occ b H.grade g=>w.1.2) r)
    (he:HReturn H _ _ (fun i z=>p i z.1.1) (fun i w=>q i w.1.1) K) (i:I) :
    HMaps H _ _ K (liftedState p a H g i) (liftedState q b H g i) := by
  intro w
  simpa [liftedState,Matrix.mul_smul,Matrix.smul_mul,Complex.real_smul] using he i w

theorem trueCenter_eq (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G) (g:G) (α:I→ℝ) :
    (∑z:Occ a H.grade g,Analytic.Center.moment (fun i=>liftedState p a H g i z) α)=trueCenter p a H g α:=by
  apply Finset.sum_congr rfl;intro z _
  exact positive_scale _ (fun i=>H.faithful i z.1.2) _ α (fun i=>hp i z.1.1)

theorem trueCenter_strict (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G)
    (H:Flags I G) (g:G) (h:quantumSector p q a b H g) (tight:TightSector p q a b H g) (α:I→ℝ)
    (hα:∀i,0≤α i) (hs:∑i,α i=1) (i j:I) (hi:0<α i) (hj:0<α j)
    (gap:sectorKL q b H i j g < sectorKL p a H i j g) : trueCenter p a H g α<trueCenter q b H g α := by
  classical
  letI:Nonempty I:=⟨i⟩
  obtain ⟨r,K,hk,he⟩:=h
  let S:=fun z:Occ a H.grade g=>z.1.2
  let T:=fun w:Occ b H.grade g=>w.1.2
  let A:=liftedState p a H g
  let C:=liftedState q b H g
  have tp:=tp_of_heterogeneous_row_tight H S T _ _ K hk he i (fun z=>hp i z.1.1) (tight i)
  rw [←trueCenter_eq p hp a H g,←trueCenter_eq q hq b H g]
  exact central_strict_of_pair K tp A C (fun i z=>(H.faithful i _).smul (hp i _))
    (fun i w=>(H.faithful i _).smul (hq i _)) (fun i=>lifted_maps p a q b H g K he i) α hα hs i j hi hj gap

#print axioms trueCenter_strict
end Release007.Graded