import Release007.InductionBinaryAdapter
import Release007.AnalyticFlagAssembly
/-! # Realizing finite scalar hinge interpolants as the actual graded flags
This bridges the scalar §3 interpolation to the heterogeneous physical-sector
API. Occurrence sums are over the full grade Cartesian product and are
reindexed exactly, including empty grades. -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Graded
open Release007.Analytic.Binary
variable {G X : Type*} [AddCommGroup G] [DecidableEq G] [Fintype X]
variable {H : Flags (Fin 2) G}

private theorem unroll {F : Type*} [Fintype F] (a : X→G) (g : F→G) (t : G)
    (f : X→F→ℝ) : (∑z : Occ a g t,f z.1.1 z.1.2)=
      ∑x,∑j,if a x+g j=t then f x j else 0 := by
  classical
  let p := fun z : X×F=>a z.1+g z.2=t
  let s := (Finset.univ : Finset (X×F))
  have h:=Finset.sum_subtype_eq_sum_filter (s:=s) (fun z : X×F=>f z.1 z.2) (p:=p)
  simpa [s,p,Finset.sum_filter,Fintype.sum_prod_type] using h

/-- Group actual occurrences by their source flag owner, with no alignment
assumption between their quantum dimensions or classical alphabet sizes. -/
theorem TraceRefinement.groupOccurrences (L : TraceRefinement H) (a : X→G) (t : G) (f : X→Fin L.count→ℝ) :
    (∑z : Occ a L.grade t,f z.1.1 z.1.2)=
      ∑z : Occ a H.grade t,∑k,if L.owner k=z.1.2 then f z.1.1 k else 0 := by
  classical
  rw [unroll a L.grade t f,unroll a H.grade t (fun x c=>∑k,if L.owner k=c then f x k else 0)]
  apply Finset.sum_congr rfl; intro x _
  have swap (c : Fin H.count) : (if a x+H.grade c=t then ∑k,if L.owner k=c then f x k else 0 else 0)=
      ∑k,if a x+H.grade c=t then (if L.owner k=c then f x k else 0) else 0 := by
    by_cases h : a x+H.grade c=t <;> simp [h]
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  symm
  rw [Finset.sum_eq_single (L.owner k)]
  · simp [grade]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- P0 times the flag hinge evaluated at the shifted threshold. -/
def sectorHinge (P : Table (Fin 2) X) (a : X→G) (H : Flags (Fin 2) G)
    (f : Fin H.count→ℝ→ℝ) (t : G) (s : ℝ) :=
  ∑z : Occ a H.grade t,P 0 z.1.1*f z.1.2 (s/(P 0 z.1.1/P 1 z.1.1))
def sectorBudget (P : Table (Fin 2) X) (a : X→G) (H : Flags (Fin 2) G) (i : Fin 2) (t : G) :=
  ∑z : Occ a H.grade t,P i z.1.1*traceTable H i z.1.2

def TraceRefinement.flagHinge (L : TraceRefinement H) (c : Fin H.count) (s : ℝ) :=
  ∑k,if L.owner k=c then max (L.row 0 k-s*L.row 1 k) 0 else 0

theorem TraceRefinement.plusTest_factor (L : TraceRefinement H)
    (P : Table (Fin 2) X) (hp : Positive P) (a : X→G) (t : G) (s : ℝ) :
    plusTest (sectorRow P L.row a L.grade t 0) (sectorRow P L.row a L.grade t 1) s=
      sectorHinge P a H L.flagHinge t s := by
  classical
  unfold plusTest sectorRow sectorHinge
  rw [L.groupOccurrences a t (fun x k=>max (P 0 x*L.row 0 k-s*(P 1 x*L.row 1 k)) 0)]
  apply Finset.sum_congr rfl;intro z _
  unfold flagHinge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  by_cases e : L.owner k=z.1.2
  · rw [if_pos e,if_pos e,mul_max_of_nonneg _ _ (hp 0 _).le,mul_zero]
    congr 1
    field_simp [(hp 0 _).ne',(hp 1 _).ne'] <;> ring
  · simp [e]

theorem TraceRefinement.minusTest_factor (L : TraceRefinement H)
    (P : Table (Fin 2) X) (hp : Positive P) (a : X→G) (t : G) (s : ℝ) :
    minusTest (sectorRow P L.row a L.grade t 0) (sectorRow P L.row a L.grade t 1) s=
      sectorHinge P a H L.flagHinge t s+s*sectorBudget P a H 1 t-sectorBudget P a H 0 t := by
  rw [minusTest_eq,L.plusTest_factor P hp a t s]
  have b (i : Fin 2) : (∑z,sectorRow P L.row a L.grade t i z)=sectorBudget P a H i t :=
    L.occ_mass_eq i (P i) a t
  rw [b,b]

#print axioms TraceRefinement.groupOccurrences
#print axioms TraceRefinement.plusTest_factor
#print axioms TraceRefinement.minusTest_factor
end Release007.Graded