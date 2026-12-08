import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Release 007, §6.1 and §§6.3–7: exact finite support padding

This module starts with a finite barycentric *integer witness*:
`n • d = ∑ j < n, b j` with all `b j ∈ B`.  No order, topology, chosen
coordinates, or torsion-freeness of the ambient additive group is needed below.
-/
namespace Release007.Induction
open scoped Pointwise BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- One element's rational barycentre, presented after clearing denominators. -/
def CycleCert (d : G) (B : Finset G) : Prop :=
  ∃ (n : ℕ) (b : ℕ → G), 0 < n ∧ (∀ j < n, b j ∈ B) ∧
    (∑ j ∈ Finset.range n, b j) = n • d

/-- A common finite padding set supplies an exact inclusion of sums (not an approximation). -/
def Absorbs (D B S : Finset G) : Prop :=
  ∀ d ∈ D, ∀ s ∈ S, ∃ b ∈ B, ∃ s' ∈ S, d + s = b + s'

theorem absorbs_iff (D B S : Finset G) :
    Absorbs D B S ↔ D + S ⊆ B + S := by
  constructor
  · intro h x hx
    obtain ⟨d, hd, s, hs, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b, hb, t, ht, he⟩ := h d hd s hs
    exact Finset.mem_add.mpr ⟨b, hb, t, ht, he.symm⟩
  · intro h d hd s hs
    obtain ⟨b, hb, t, ht, he⟩ := Finset.mem_add.mp (h (Finset.mem_add.mpr ⟨d, hd, s, hs, rfl⟩))
    exact ⟨b, hb, t, ht, he.symm⟩

/-- The orbit closes exactly after n steps, so the final successor is represented by step zero. -/
theorem cycleCert_absorb_singleton (d : G) (B : Finset G) (hc : CycleCert d B) :
    ∃ S : Finset G, S.Nonempty ∧ Absorbs {d} B S := by
  obtain ⟨n, b, hn, hb, he⟩ := hc
  let w (j : ℕ) : G := j • d - ∑ k ∈ Finset.range j, b k
  have h0 : w 0 = 0 := by simp [w]
  have hn0 : w n = 0 := by simp [w, he]
  have hstep (j : ℕ) : d + w j = b j + w (j+1) := by
    simp only [w, Finset.sum_range_succ, succ_nsmul]
    abel
  let S := (Finset.range n).image w
  have hmem (j : ℕ) (hj : j < n) : w j ∈ S :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  refine ⟨S, ⟨w 0, hmem 0 hn⟩, ?_⟩
  intro d' hd s hs
  obtain rfl : d' = d := Finset.mem_singleton.mp hd
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
  have hjn := Finset.mem_range.mp hj
  refine ⟨b j, hb j hjn, w (j+1), ?_, hstep j⟩
  rcases (Nat.succ_le_of_lt hjn).lt_or_eq with hlt | heq
  · exact hmem _ hlt
  · change j + 1 = n at heq
    rw [heq, hn0, ← h0]
    exact hmem 0 hn

theorem absorbs_pad_right {D B S : Finset G} (h : Absorbs D B S) (E : Finset G) :
    Absorbs D B (S + E) := by
  intro d hd z hz
  obtain ⟨s, hs, e, he, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨b,hb,t,ht,hdt⟩ := h d hd s hs
  exact ⟨b,hb,t+e,Finset.mem_add.mpr ⟨t,ht,e,he,rfl⟩, by rw [← add_assoc, hdt, add_assoc]⟩

/-- Simultaneous padding over all elements of D. Empty D causes no loss of nonemptiness. -/
theorem cycleCert_absorb (D B : Finset G) (hc : ∀ d ∈ D, CycleCert d B) :
    ∃ S : Finset G, S.Nonempty ∧ Absorbs D B S := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨{0}, ⟨0, by simp⟩, by simp [Absorbs]⟩
  | @insert d D hnot ih =>
    obtain ⟨S, hS, hp⟩ := ih (fun d' hd' => hc d' (Finset.mem_insert_of_mem hd'))
    obtain ⟨E, hE, hd⟩ := cycleCert_absorb_singleton d B (hc d (Finset.mem_insert_self _ _))
    refine ⟨S+E, ?_, ?_⟩
    · obtain ⟨s,hs⟩ := hS
      obtain ⟨e,he⟩ := hE
      exact ⟨s+e,Finset.mem_add.mpr ⟨s,hs,e,he,rfl⟩⟩
    · intro d' hd'
      rcases Finset.mem_insert.mp hd' with rfl | hdin
      · have h := absorbs_pad_right hd S
        rw [add_comm E S] at h
        exact h d' (by simp)
      · exact absorbs_pad_right hp E d' hdin

/-- One and the same finite padding works for finitely many unrelated supports/vertex sets,
as in equation (33). -/
theorem cyclic_absorption_simultaneous {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (D B : ι → Finset G) (hc : ∀ i ∈ I, ∀ d ∈ D i, CycleCert d (B i)) :
    ∃ S : Finset G, S.Nonempty ∧ ∀ i ∈ I, D i + S ⊆ B i + S := by
  induction I using Finset.induction_on with
  | empty => exact ⟨{0}, ⟨0, by simp⟩, by simp⟩
  | @insert i I hnot ih =>
    obtain ⟨S,hS,hf⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨E,hE,hi⟩ := cycleCert_absorb (D i) (B i) (hc i (Finset.mem_insert_self _ _))
    obtain ⟨s,hs⟩ := hS
    obtain ⟨e,he⟩ := hE
    refine ⟨S+E, ⟨s+e,Finset.mem_add.mpr ⟨s,hs,e,he,rfl⟩⟩, ?_⟩
    intro j hj
    apply (absorbs_iff ..).mp
    rcases Finset.mem_insert.mp hj with rfl | hji
    · simpa only [add_comm E S] using absorbs_pad_right hi S
    · exact absorbs_pad_right ((absorbs_iff ..).mpr (hf j hji)) E

/-- Valid sectors erode when a dummy helper is tensored on. -/
def erosion (U : Set G) (B : Finset G) : Set G := {t | ∀ b ∈ B, t - b ∈ U}

omit [DecidableEq G] in
@[simp] theorem mem_erosion {U : Set G} {B : Finset G} {t : G} :
    t ∈ erosion U B ↔ ∀ b ∈ B, t - b ∈ U := Iff.rfl

theorem erosion_add (U : Set G) (B C : Finset G) :
    erosion U (B+C) = erosion (erosion U B) C := by
  ext t
  constructor
  · intro ht c hc b hb
    simpa only [sub_sub, add_comm c b] using ht (b+c) (Finset.mem_add.mpr ⟨b,hb,c,hc,rfl⟩)
  · intro ht z hz
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp hz
    simpa only [sub_sub, add_comm c b] using ht c hc b hb

/-- Concrete sufficiency of (33): every occupied defect in an eroded sector detects an
*old valid* vertex, not just a vertex somewhere outside the chosen sectors. -/
theorem valid_vertex_after_padding {U : Set G} {D V S : Finset G} {t : G}
    (hpad : D+S ⊆ V+S) (ht : t ∈ erosion U S) (hocc : t ∈ D+S) :
    ∃ v ∈ V, v ∈ U ∧ ∃ s ∈ S, v+s = t := by
  obtain ⟨v,hv,s,hs,rfl⟩ := Finset.mem_add.mp (hpad hocc)
  exact ⟨v,hv,by simpa using ht s hs,s,hs,rfl⟩

/-- Pair-neutrality remains valid on every old dummy slice (paper §7.3, (44)). -/
theorem slice_neutral_after_padding {A C B : Finset G} {t b : G}
    (hn : t ∉ A+(C+B)) (hb : b ∈ B) : t-b ∉ A+C := by
  intro h
  obtain ⟨a,ha,c,hc,he⟩ := Finset.mem_add.mp h
  apply hn
  refine Finset.mem_add.mpr ⟨a,ha,c+b,Finset.mem_add.mpr ⟨c,hc,b,hb,rfl⟩,?_⟩
  rw [← add_assoc, he, sub_add_cancel]

end Release007.Induction

#print axioms Release007.Induction.cyclic_absorption_simultaneous
#print axioms Release007.Induction.erosion_add
#print axioms Release007.Induction.valid_vertex_after_padding
#print axioms Release007.Induction.slice_neutral_after_padding
