import Release007.InductionRefinement
import Release007.AnalyticBinary
import Mathlib.Tactic.FinCases

/-! Strictly scoped interface for the genuinely open step of the binary base:
one shared positive trace-exact flag refinement preserving both scalar pencil
inequalities in every valid grade and at every positive t. From that premise
alone (no postulated stochastic kernels or physical normalization) the exact full
selected-grade theorem for two hypotheses follows. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
open Release007.Analytic.Binary

variable {I G X Y : Type*} [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]

def sectorRow {F : Type*} (P : Table I X) (R : Table I F) (a : X → G) (g : F → G)
    (t : G) (i : I) (z : Occ a g t) : ℝ := P i z.1.1 * R i z.1.2

/-- Since all old individual traces are retained, no grade padding/erosion is
needed when the same refinement works on every valid sector. -/
theorem TraceRefinement.selected_of_sectors [Nonempty I] (P : Table I X) (Q : Table I Y)
    (a : X → G) (b : Y → G) (H : Flags I G) (U : Set G) (L : TraceRefinement H)
    (hc : ∀ t ∈ U, classicalSector P Q a b L.grade L.row t) :
    SelectedReplacement P Q a b H U := by
  classical
  let B : Finset G := {0}
  let u : Table I {g // g ∈ B} := fun _ _ => 1
  refine ⟨B,Finset.singleton_nonempty _,u,fun _ _ => zero_lt_one,?_,L.count,L.count_pos,
    L.grade,L.row,L.positive,L.normalized,?_,?_,?_⟩
  · intro i
    simp [u,B]
  · change flagSupport L.grade = flagSupport H.grade + (0 : Finset G)
    rw [add_zero,L.support]
  · intro i t
    simpa [paddedMass,u,B] using L.mass i t
  · intro t ht
    exact hc t (by simpa using ht 0 (Finset.mem_singleton_self 0))

def PreservesHinges (P : Table (Fin 2) X) (Q : Table (Fin 2) Y)
    (a : X → G) (b : Y → G) (H : Flags (Fin 2) G) (L : TraceRefinement H) (t : G) : Prop :=
  let A := sectorRow P L.row a L.grade t 0
  let B := sectorRow P L.row a L.grade t 1
  let C := sectorRow Q L.row b L.grade t 0
  let D := sectorRow Q L.row b L.grade t 1
  ∀ s > (0:ℝ), plusTest C D s ≤ plusTest A B s ∧ minusTest C D s ≤ minusTest A B s

/-- The remaining shared finite positive interpolation premise for selected binary
data. It asserts only the two explicit inequalities, plus the flag traces; no
actual converters, or row capacity conclusions, are smuggled into this target. -/
def BinaryHingeInterpolationStatement : Prop :=
  ∀ (rank m l : ℕ), 0 < m → 0 < l →
    ∀ (P : Table (Fin 2) (Fin m)) (Q : Table (Fin 2) (Fin l))
      (a : Fin m → Lattice rank) (b : Fin l → Lattice rank)
      (H : Flags (Fin 2) (Lattice rank)) (U : Set (Lattice rank)),
      Positive P → Positive Q → (∀ t ∈ U, quantumSector P Q a b H t) →
      ∃ L : TraceRefinement H, ∀ t ∈ U, PreservesHinges P Q a b H L t

/-- From one concrete flagwise interpolant to the full selected two-row result.
All inequalities, including the independent total mass budgets, are discharged
by actual raw-CP trace data or the interpolation premise. -/
theorem selectedGrade_two_of_hinge_interpolation (hb : BinaryHingeInterpolationStatement) :
    SelectedGradeStatement 2 := by
  intro rank m l hm hl P Q a b H U hp hq hu
  classical
  obtain ⟨L,hL⟩ := hb rank m l hm hl P Q a b H U hp hq hu
  apply L.selected_of_sectors P Q a b H U
  intro t ht
  let A := sectorRow P L.row a L.grade t 0
  let B := sectorRow P L.row a L.grade t 1
  let C := sectorRow Q L.row b L.grade t 0
  let D := sectorRow Q L.row b L.grade t 1
  have h0 := L.sector_bounds P Q a b H t hp (hu t ht) 0
  have h1 := L.sector_bounds P Q a b H t hp (hu t ht) 1
  obtain ⟨K,hK,hs,hA,hB⟩ := binary_substochastic A B C D
    (fun z => (mul_pos (hp 0 _) (L.positive 0 _)).le)
    (fun z => (mul_pos (hp 1 _) (L.positive 1 _)).le)
    (fun z => (mul_pos (hq 0 _) (L.positive 0 _)).le)
    (fun z => (mul_pos (hq 1 _) (L.positive 1 _)).le)
    h0 h1 (fun s h => (hL t ht s h).1) (fun s h => (hL t ht s h).2)
  refine ⟨K,⟨hK,hs⟩,fun i y => ?_⟩
  fin_cases i
  · exact hA y
  · exact hB y

end Release007.Graded
#print axioms Release007.Graded.selectedGrade_two_of_hinge_interpolation