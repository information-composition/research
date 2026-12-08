import Release007.AnalyticQuantumNetBound
import Release007.AnalyticDirichletBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.Convex.Topology
/-! # Actual compact convex faithful supports for exterior quantum moments -/
noncomputable section
open Matrix Set MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem unitRay_compact_set : IsCompact {v : I→ℂ | rayMass v=1} := by
  have hc : Continuous (rayMass (I:=I)) := by unfold rayMass;fun_prop
  apply (isCompact_closedBall (0:I→ℂ) 1).of_isClosed_subset (isClosed_eq hc continuous_const)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (ray_coordinate_norm ⟨v,hv⟩)

instance unitRay_compactSpace : CompactSpace (UnitRay I) := isCompact_iff_compactSpace.mp (unitRay_compact_set (I:=I))

omit [DecidableEq I] in
theorem ray_cont : Continuous (fun p : Mat I×(I→ℂ)=>rayValue p.1 p.2) := by
  simp_rw [ray_expand];fun_prop

omit [DecidableEq I] in
theorem ray_cont_matrix (v : I→ℂ) : Continuous (fun A : Mat I=>rayValue A v) :=
  ray_cont.comp (continuous_id.prodMk continuous_const)

omit [DecidableEq I] in
theorem ray_cont_vec (A : Mat I) : Continuous (fun v : UnitRay I=>rayValue A v) :=
  ray_cont.comp (continuous_const.prodMk continuous_subtype_val)

omit [DecidableEq I] in
theorem entryBudget_cont : Continuous (entryBudget (I:=I)) := by unfold entryBudget;fun_prop

omit [Fintype I] [DecidableEq I] in
theorem matrix_pd_convex : Convex ℝ {A : Mat I|A.PosDef} := by
  intro A hA B hB a b ha hb hab
  rcases ha.eq_or_lt with h|ha
  · have h' : b=1 := by linarith
    simpa [←h,h'] using hB
  · exact (hA.smul ha).add_posSemidef (hB.posSemidef.smul hb)

theorem sandwich_continuousOn {A : Mat I} (hA : A.PosDef) (s : ℝ) :
    ContinuousOn (fun B : Mat I=>qExtended s A B) {B : Mat I|B.PosDef} := by
  letI : CStarAlgebra (Mat I) := {}
  let r := (s-1)/s
  have hh (u : ℝ) : ContinuousOn (fun B : Mat I=>B^u) {B : Mat I|B.PosDef} :=
    (CFC.continuousOn_rpow u).mono (fun B hB=>hB.isStrictlyPositive)
  have h₁ : ContinuousOn (fun B : Mat I=>sandwichCore r A B) {B : Mat I|B.PosDef} :=
    ((hh (-r/2)).mul continuousOn_const).mul (hh (-r/2))
  have h₂ : ContinuousOn (fun B : Mat I=>(sandwichCore r A B)^s) {B : Mat I|B.PosDef} :=
    (hh s).comp h₁ (fun B hB=>sandwichCore_pd hA hB r)
  have h₃ : Continuous (fun B : Mat I=>B.trace.re) := by unfold Matrix.trace;fun_prop
  apply (h₃.continuousOn.comp h₂ (mapsTo_univ ..)).congr
  intro B hB
  simp [qExtended,show B.PosDef from hB,r,sandwichedMoment]

/-- The finite faithful convex hull is enough for every choice of exponent.
Here are one joint spectral floor and one joint entry budget, uniform over
all denominator matrices in the hull and ALL rays. -/
theorem faithful_compact_bounds [Nonempty I] {S : Set (Mat I)} [CompactSpace S] [Nonempty S]
    (hS : ∀B : S,(B:Mat I).PosDef) {A : Mat I} (hA : A.PosDef) :
    ∃m M : ℝ,0<m ∧ 0≤M ∧
      (∀v : UnitRay I,m≤rayValue A v) ∧ (∀B : S,∀v : UnitRay I,m≤rayValue (B:Mat I) v) ∧
      entryBudget A≤M ∧ ∀B : S,entryBudget (B:Mat I)≤M := by
  obtain ⟨a,ha,ha'⟩:=ray_uniform_floor hA
  let f (p : S×UnitRay I) := rayValue (p.1:Mat I) (p.2:I→ℂ)
  have hf : Continuous f := ray_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))
  obtain ⟨⟨B,v⟩,_,hmin⟩:=isCompact_univ.exists_isMinOn (univ_nonempty (α:=S×UnitRay I)) hf.continuousOn
  let g (B : S) := entryBudget (B:Mat I)
  have hg : Continuous g := entryBudget_cont.comp continuous_subtype_val
  obtain ⟨C,_,hmax⟩:=isCompact_univ.exists_isMaxOn (univ_nonempty (α:=S)) hg.continuousOn
  refine ⟨min a (f (B,v)),max (entryBudget A) (g C),lt_min ha (ray_pos (hS B) v),
    (entryBudget_nonneg A).trans (le_max_left ..),fun u=>(min_le_left ..).trans (ha' _),
    fun Y u=>(min_le_right ..).trans (hmin (mem_univ (Y,u))),le_max_left ..,fun Y=>(hmax (mem_univ Y)).trans (le_max_right ..)⟩

#print axioms sandwich_continuousOn
#print axioms faithful_compact_bounds
end Release007.Analytic.QuantumHinge