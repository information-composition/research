import Release007.Foundations
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
/-! # Release 007, §8.2: the finite tag family preserves the nerve and inclusion preorder
The witness universe can be infinite. For quantum supports it is the nonzero vectors. -/
namespace Release007.Induction
open scoped BigOperators
noncomputable section

section Tags
variable {I V : Type*} [Fintype I] [DecidableEq I] (M : I → Set V)

/-- Nonempty collection of hypotheses with a common support witness. -/
def face (L : Finset I) : Prop := L.Nonempty ∧ ∃ v, ∀ i ∈ L, v ∈ M i

def maximalFace (L : Finset I) : Prop :=
  face M L ∧ ∀ L' : Finset I, L ⊆ L' → face M L' → L'=L

def upTag (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j => M i ⊆ M j

omit [DecidableEq I] in
@[simp] theorem mem_upTag (i j : I) : j ∈ upTag M i ↔ M i ⊆ M j := by
  classical
  simp [upTag]

def chosenTag (L : Finset I) : Prop := maximalFace M L ∨ ∃ i, L=upTag M i

theorem maximal_extension {L : Finset I} (h : face M L) :
    ∃ U, L ⊆ U ∧ maximalFace M U := by
  classical
  let candidates : Finset (Finset I) := Finset.univ.filter fun U => L ⊆ U ∧ face M U
  have hL : L ∈ candidates := by simpa [candidates] using h
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_,hL⟩
  have info : L ⊆ U ∧ face M U := (Finset.mem_filter.mp hU).2
  refine ⟨U,info.1,info.2,fun Z hUZ hZ => (Finset.eq_of_subset_of_card_le hUZ ?_).symm⟩
  apply hmax
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,info.1.trans hUZ,hZ⟩

omit [DecidableEq I] in
theorem principal_face (hne : ∀ i, (M i).Nonempty) (i : I) : face M (upTag M i) := by
  obtain ⟨v,hv⟩ := hne i
  exact ⟨⟨i, (mem_upTag ..).mpr Set.Subset.rfl⟩, v, fun j hj => (mem_upTag ..).mp hj hv⟩

theorem chosen_face (hne : ∀ i, (M i).Nonempty) {L : Finset I} (h : chosenTag M L) :
    face M L := by
  rcases h with h | ⟨i,rfl⟩
  · exact h.1
  · exact principal_face M hne i

theorem chosen_upward {L : Finset I} (h : chosenTag M L) {i j : I}
    (hi : i ∈ L) (hij : M i ⊆ M j) : j ∈ L := by
  rcases h with ⟨⟨hL, v,hv⟩, hmax⟩ | ⟨k,rfl⟩
  · have ins : face M (insert j L) := by
      refine ⟨⟨j,Finset.mem_insert_self _ _⟩, v, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hij (hv i hi)
      · exact hv a ha
    have he := hmax (insert j L) (Finset.subset_insert _ _) ins
    exact he ▸ Finset.mem_insert_self j L
  · exact (mem_upTag ..).mpr (((mem_upTag ..).mp hi).trans hij)

/-- Positive incidence patterns of the chosen tags equal the original nerve. -/
theorem nerve_iff_chosen_cover (hne : ∀ i, (M i).Nonempty) (L : Finset I) :
    face M L ↔ L.Nonempty ∧ ∃ U, chosenTag M U ∧ L ⊆ U := by
  constructor
  · intro h
    obtain ⟨U,hsub,hmax⟩ := maximal_extension M h
    exact ⟨h.1,U,Or.inl hmax,hsub⟩
  · rintro ⟨hL,U,hU,hsub⟩
    obtain ⟨_,v,hv⟩ := chosen_face M hne hU
    exact ⟨hL,v,fun i hi => hv i (hsub hi)⟩

/-- Principal upset tags detect every failure of support inclusion. -/
theorem preorder_iff_chosen_incidence (i j : I) :
    M i ⊆ M j ↔ ∀ U, chosenTag M U → i ∈ U → j ∈ U := by
  refine ⟨fun hij U hU hi => chosen_upward M hU hi hij, fun h => ?_⟩
  exact (mem_upTag ..).mp (h (upTag M i) (Or.inr ⟨i,rfl⟩)
    ((mem_upTag ..).mpr Set.Subset.rfl))

end Tags

/-- General semantic form: a faithful alphabet within each tagged block whose positive rows
are exactly the chosen face's rows has identical nerve and preorder. -/
theorem tagged_support_exact {I V A : Type*} [Fintype I] [DecidableEq I]
    (M : I → Set V) (hm : ∀ i, (M i).Nonempty) (R : Table I A) (tag : A → Finset I)
    (hta : ∀ a, chosenTag M (tag a)) (hsur : ∀ U, chosenTag M U → ∃ a, tag a = U)
    (hpos : ∀ i a, 0 < R i a ↔ i ∈ tag a) :
    (∀ L, L ∈ classicalNerve R ↔ face M L) ∧
    (∀ i j, M i ⊆ M j ↔ ∀ a, 0 < R i a → 0 < R j a) := by
  constructor
  · intro L
    rw [nerve_iff_chosen_cover M hm L]
    constructor
    · rintro ⟨hne,a,ha⟩
      exact ⟨hne,tag a,hta a, fun i hi => (hpos i a).mp (ha i hi)⟩
    · rintro ⟨hne,U,hU,hs⟩
      obtain ⟨a,rfl⟩ := hsur U hU
      exact ⟨hne,a,fun i hi => (hpos i a).mpr (hs hi)⟩
  · intro i j
    rw [preorder_iff_chosen_incidence M i j]
    constructor
    · intro h a ha
      exact (hpos ..).mpr (h (tag a) (hta a) ((hpos ..).mp ha))
    · intro h U hU hi
      obtain ⟨a,rfl⟩ := hsur U hU
      exact (hpos ..).mp (h a ((hpos ..).mpr hi))

end
end Release007.Induction
#print axioms Release007.Induction.tagged_support_exact
