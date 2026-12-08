import Release007.HarmonicVertexPadding
import Mathlib.Analysis.Convex.StdSimplex
/-! # All normalized exterior directions, including every simplex boundary, are covered by the physical layout -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I:Type} [Fintype I] [DecidableEq I]

/-- A normalized exterior direction has one positive apex and an arbitrary (possibly sparse)
probability vector on the complementary hypotheses. Its zero weights are *spectators*, not
positive-weight denominators. -/
def exteriorDirections (I:Type) [Fintype I] [DecidableEq I] : Set (I→ℝ) :=
  ⋃a:I,(fun w:I→ℝ=>ExteriorLayout.spike a 1-w) '' (stdSimplex ℝ I ∩ {w|w a=0})

theorem exterior_compact : IsCompact (exteriorDirections I) := by
  apply isCompact_iUnion
  intro a
  apply IsCompact.image
  · exact (isCompact_stdSimplex I).inter_right (isClosed_eq (continuous_apply a) continuous_const)
  · exact continuous_const.sub continuous_id

structure ExteriorData (I:Type) [Fintype I] where
  apex : I
  w : I→ℝ
  nonneg : ∀i,0≤w i
  sum_one : ∑i,w i=1
  zero_apex : w apex=0

namespace ExteriorData
variable (D:ExteriorData I)
theorem has_anchor : ∃i,0<D.w i := by
  by_contra! h
  have hz (i:I):D.w i=0:=le_antisymm (h i) (D.nonneg i)
  simpa [hz] using D.sum_one
def anchor:=D.has_anchor.choose
lemma anchor_pos : 0<D.w D.anchor:=D.has_anchor.choose_spec
lemma anchor_ne : D.anchor≠D.apex:=by intro h;have p:=D.anchor_pos;rw [h,D.zero_apex] at p;exact (lt_irrefl _ p)
abbrev Other:={i:I//0<D.w i ∧ i≠D.anchor}
abbrev Retain:={i:I//i≠D.apex ∧ (D.w i=0 ∨ i=D.anchor)}
def retainAnchor:D.Retain:=⟨D.anchor,D.anchor_ne,Or.inr rfl⟩
def insertRole : D.Retain⊕Option D.Other→I
  | .inl r => r.val
  | .inr none => D.apex
  | .inr (some j) => j.val
theorem inject_role:Function.Injective D.insertRole:=by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>exact congrArg Sum.inl (Subtype.ext h)
    | inr y =>
      cases y with
      | none => exact False.elim (x.property.1 h)
      | some y =>
        have hn:x.val≠y.val:=by
          intro e
          obtain hh|hh:=x.property.2
          · exact y.property.1.ne' (e ▸ hh)
          · exact y.property.2 (e ▸ hh)
        exact False.elim (hn h)
  | inr x =>
    cases x with
    | none =>
      cases y with
      | inl y =>exact False.elim (y.property.1 h.symm)
      | inr y =>
        cases y with
        | none =>rfl
        | some y =>have t:=y.property.1;change D.apex=y.val at h;rw [←h,D.zero_apex] at t;exact False.elim (lt_irrefl _ t)
    | some x =>
      cases y with
      | inl y =>
        change x.val=y.val at h
        obtain e|e:=y.property.2
        · exact False.elim (x.property.1.ne' ((congrArg D.w h).trans e))
        · exact False.elim (x.property.2 (h.trans e))
      | inr y =>
        cases y with
        | none =>have t:=x.property.1;change x.val=D.apex at h;rw [h,D.zero_apex] at t;exact False.elim (lt_irrefl _ t)
        | some y =>exact congrArg (fun j=>Sum.inr (some j)) (Subtype.ext h)

theorem surj_role:Function.Surjective D.insertRole:=by
  intro i
  by_cases ha:i=D.apex
  · exact ⟨.inr none,ha.symm⟩
  by_cases h:D.w i=0 ∨ i=D.anchor
  · exact ⟨.inl ⟨i,ha,h⟩,rfl⟩
  · push_neg at h
    exact ⟨.inr (some ⟨i,lt_of_le_of_ne (D.nonneg i) h.1.symm,h.2⟩),rfl⟩

def layout : ExteriorLayout I D.Retain D.Other :=
  ⟨Equiv.ofBijective D.insertRole ⟨D.inject_role,D.surj_role⟩,D.retainAnchor⟩
def weights (j:D.Other):ℝ:=D.w j.val
theorem weights_pos (j:D.Other):0<D.weights j:=j.property.1
theorem decompose (i:I) : D.w i=ExteriorLayout.spike D.anchor (D.w D.anchor) i+
    ∑j:D.Other,ExteriorLayout.spike j.val (D.weights j) i := by
  classical
  by_cases hi:0<D.w i ∧ i≠D.anchor
  · let k:D.Other:=⟨i,hi⟩
    have e:∑j:D.Other,ExteriorLayout.spike j.val (D.weights j) i=D.weights k:=by
      rw [Finset.sum_eq_single k]
      · simp [ExteriorLayout.spike,k]
      · intro j _ hj
        exact if_neg (fun h:i=j.val=>hj (Subtype.ext h.symm))
      · simp
    rw [e]
    simp [ExteriorLayout.spike,hi.2,k,weights]
  · have z (j:D.Other):ExteriorLayout.spike j.val (D.weights j) i=0:=
      if_neg (fun h:i=j.val=>hi (h ▸ j.property))
    simp only [z,Finset.sum_const_zero,add_zero]
    by_cases b:i=D.anchor
    · simp [ExteriorLayout.spike,b]
    · have g: D.w i=0:=le_antisymm (le_of_not_gt (fun v=>hi ⟨v,b⟩)) (D.nonneg i)
      simp [ExteriorLayout.spike,b,g]

theorem anchor_budget : D.w D.anchor+∑j,D.weights j=1:=by
  have e:=D.sum_one
  calc
    _ = ∑i,D.w i:=by
      conv_rhs => enter [2,i];rw [D.decompose i]
      rw [Finset.sum_add_distrib,Finset.sum_comm (f:=fun i j=>ExteriorLayout.spike j.val (D.weights j) i)]
      simp [ExteriorLayout.spike]
    _ = 1:=e
theorem weights_lt_one : ∑j,D.weights j<1:=by linarith [D.anchor_pos,D.anchor_budget]
theorem exact_direction : D.layout.beta D.weights=ExteriorLayout.spike D.apex 1-D.w:=by
  funext i
  have e:=D.anchor_budget
  have a:D.w D.anchor=1-∑j,D.weights j:=by linarith
  change ExteriorLayout.spike D.apex 1 i-ExteriorLayout.spike D.anchor (1-∑j,D.weights j) i-
    ∑j:D.Other,ExteriorLayout.spike j.val (D.weights j) i=ExteriorLayout.spike D.apex 1 i-D.w i
  rw [←a,D.decompose i];ring

end ExteriorData

theorem exterior_charts {β:I→ℝ} (h:β∈exteriorDirections I) :
    ∃D:ExteriorData I, D.layout.beta D.weights=β := by
  obtain ⟨a,ha⟩:=Set.mem_iUnion.mp h
  obtain ⟨w,⟨hw,hz⟩,rfl⟩:=ha
  let D:ExteriorData I:=⟨a,w,hw.1,hw.2,hz⟩
  exact ⟨D,D.exact_direction⟩

end Release007.Harmonic
#print axioms Release007.Harmonic.exterior_charts
