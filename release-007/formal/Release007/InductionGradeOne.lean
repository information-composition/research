import Release007.InductionHeterogeneous

/-! §7's one-hypothesis base of the *full selected* statement: the same flag
letters and grades, no padding, correct per-grade masses, genuine converters on
all selected Cartesian sectors including empty ones. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped ComplexOrder BigOperators Pointwise

variable {I G X Y : Type*}

theorem flags_count_pos [Nonempty I] (H : Flags I G) : 0 < H.count := by
  classical
  by_contra! h
  haveI : IsEmpty (Fin H.count) := ⟨fun i => (not_lt_of_ge (Nat.zero_le _)) (i.isLt.trans_le h)⟩
  have h1 := H.normalized (Classical.arbitrary I)
  simpa using h1

/-- Exact one-row scalarization on any selected Cartesian sector. -/
theorem classicalSector_one [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]
    (P : Table (Fin 1) X) (Q : Table (Fin 1) Y) (a : X → G) (b : Y → G)
    (H : Flags (Fin 1) G) (t : G) (hc : quantumSector P Q a b H t) :
    classicalSector P Q a b H.grade (traceTable H) t := by
  classical
  obtain ⟨r,K,ht,he⟩ := hc
  obtain ⟨C,hC,hrow⟩ := trace_scalarization H (fun z : Occ a H.grade t => z.1.2)
    (fun z : Occ b H.grade t => z.1.2) (fun i z => P i z.1.1) (fun i z => Q i z.1.1)
    K ht he 0
  refine ⟨C,hC,fun i w => ?_⟩
  rw [Subsingleton.elim i 0]
  exact hrow w

theorem selectedGrade_one : SelectedGradeStatement 1 := by
  intro rank m l hm hl P Q a b H U hp hq hu
  classical
  let B : Finset (Lattice rank) := {0}
  let u : Table (Fin 1) {g // g ∈ B} := fun _ _ => 1
  refine ⟨B,Finset.singleton_nonempty _,u,fun _ _ => zero_lt_one,?_,
    H.count,flags_count_pos H,H.grade,traceTable H,traceTable_pos H,H.normalized,?_,?_,?_⟩
  · intro i
    simp [u,B]
  · change flagSupport H.grade = flagSupport H.grade + (0 : Finset (Lattice rank))
    rw [add_zero]
  · intro i t
    simp [paddedMass,u,B]
  · intro t ht
    apply classicalSector_one
    apply hu
    have hh := ht 0 (Finset.mem_singleton_self 0)
    simpa using hh

end Release007.Graded
#print axioms Release007.Graded.selectedGrade_one