import Release007.InductionGraded
import Release007.InductionGradeOne
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Positive classical refinement with exact individual flag traces. This is a
local structural API, not the existence claim for the binary interpolant. Exact
individual traces imply global normalization, exact grade masses/support,
and the input/output sector mass bounds in every valid comparison. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise

variable {I G X Y : Type*}

structure TraceRefinement (H : Flags I G) where
  count : ℕ
  owner : Fin count → Fin H.count
  row : Table I (Fin count)
  positive : Positive row
  trace : ∀ i c, Induction.fiberMass (row i) owner c = traceTable H i c

def TraceRefinement.grade {H : Flags I G} (L : TraceRefinement H) : Fin L.count → G :=
  fun z => H.grade (L.owner z)

theorem TraceRefinement.test {H : Flags I G} (L : TraceRefinement H) (i : I) (f : Fin H.count → ℝ) :
    (∑ z, f (L.owner z)*L.row i z) = ∑ c, f c*traceTable H i c := by
  classical
  apply Induction.eq_sum_test_of_fiberMass (L.row i) (traceTable H i) L.owner id _ f
  intro v
  rw [L.trace]
  unfold Induction.fiberMass
  symm
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem TraceRefinement.normalized {H : Flags I G} (L : TraceRefinement H) : Normalized L.row := by
  intro i
  simpa using (L.test i (fun _ => 1)).trans (by simpa [traceTable] using H.normalized i)

theorem TraceRefinement.owner_onto [Nonempty I] {H : Flags I G} (L : TraceRefinement H) :
    Function.Surjective L.owner := by
  classical
  intro c
  by_contra! h
  let i := Classical.arbitrary I
  have hz : Induction.fiberMass (L.row i) L.owner c = 0 := by simp [Induction.fiberMass,h]
  have hp := traceTable_pos H i c
  rw [← L.trace i c,hz] at hp
  exact lt_irrefl _ hp

theorem TraceRefinement.count_pos [Nonempty I] {H : Flags I G} (L : TraceRefinement H) :
    0 < L.count := by
  obtain ⟨z,_⟩ := L.owner_onto (⟨0,flags_count_pos H⟩ : Fin H.count)
  exact Nat.zero_lt_of_lt z.isLt

theorem TraceRefinement.support [Nonempty I] [DecidableEq G] {H : Flags I G} (L : TraceRefinement H) :
    flagSupport L.grade = flagSupport H.grade := by
  classical
  ext v
  simp only [flagSupport,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨L.owner z,rfl⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨z,hz⟩ := L.owner_onto c
    exact ⟨z,congrArg H.grade hz⟩

theorem TraceRefinement.mass {H : Flags I G} (L : TraceRefinement H) (i : I) (t : G) :
    flagMass L.grade L.row i t = flagMass H.grade (traceTable H) i t := by
  classical
  have h := L.test i (fun c => if H.grade c=t then 1 else 0)
  simpa only [flagMass,Induction.fiberMass,TraceRefinement.grade,ite_mul,one_mul,zero_mul] using h

/-- Mass of the full Cartesian grade restriction is exactly convolution (even for
empty sectors and signed rows). This permits switching traced flag alphabets. -/
theorem occ_mass {A F : Type*} [Fintype A] [Fintype F] [AddCommGroup G] [DecidableEq G]
    (p : A → ℝ) (a : A → G) (g : F → G) (R : F → ℝ) (t : G) :
    (∑ z : Occ a g t,p z.1.1*R z.1.2) = ∑ x, p x * Induction.fiberMass R g (t-a x) := by
  classical
  have hsub : (∑ z : Occ a g t,p z.1.1*R z.1.2) =
      ∑ z : A×F, if a z.1 + g z.2=t then p z.1*R z.2 else 0 := by
    let s := (Finset.univ : Finset (A×F))
    let pred := fun z : A×F => a z.1 + g z.2=t
    have h := Finset.sum_subtype_eq_sum_filter (s:=s) (fun z : A×F => p z.1*R z.2) (p:=pred)
    simpa [s,pred,Finset.sum_filter] using h
  rw [hsub,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Induction.fiberMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hh : a x+g z=t ↔ g z=t-a x := by rw [eq_sub_iff_add_eq,add_comm]
  by_cases h : a x+g z=t
  · simp only [if_pos h,if_pos (hh.mp h)]
  · simp only [if_neg h,if_neg (fun h' => h (hh.mpr h')),mul_zero]
  
theorem TraceRefinement.occ_mass_eq {A : Type*} [Fintype A] [AddCommGroup G] [DecidableEq G]
    {H : Flags I G} (L : TraceRefinement H) (i : I) (p : A → ℝ) (a : A → G) (t : G) :
    (∑ z : Occ a L.grade t,p z.1.1*L.row i z.1.2) =
      ∑ z : Occ a H.grade t,p z.1.1*traceTable H i z.1.2 := by
  rw [occ_mass,occ_mass]
  exact Finset.sum_congr rfl (fun x _ => congrArg (p x * ·) (L.mass i _))

theorem TraceRefinement.sector_bounds [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
    (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G) (H : Flags I G) (L : TraceRefinement H)
    (t : G) (hp : Positive P) (hc : quantumSector P Q a b H t) (i : I) :
    (∑ w : Occ b L.grade t,Q i w.1.1*L.row i w.1.2) ≤ ∑ z : Occ a L.grade t,P i z.1.1*L.row i z.1.2 := by
  rw [L.occ_mass_eq,L.occ_mass_eq]
  obtain ⟨r,K,ht,he⟩ := hc
  have h := heterogeneous_mass_dichotomy H (fun z : Occ a H.grade t => z.1.2)
    (fun w : Occ b H.grade t => w.1.2) (fun i z => P i z.1.1) (fun i w => Q i w.1.1)
    K ht he (fun i z => hp i _)
  exact h.elim (fun z => (z.2 i).symm.le) (fun z => (z i).le)

end Release007.Graded
#print axioms Release007.Graded.TraceRefinement.sector_bounds