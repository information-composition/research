import Release007.HarmonicResidualLift
/-! # The complete finite descending-height acquisition, on every Cartesian physical occurrence -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] [Fintype N]
variable {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

/-- The current joint maximum includes genuine source-only layers as well as
tied target layers. The algorithm never guesses a common depth across flags. -/
theorem peak_or_exhausted (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y) :
    ((∀x,(S x).dim=0) ∧ (∀y,(T y).dim=0)) ∨
    ∃m,boundedJoint S p m ∧ boundedJoint T q m ∧
    ((∃ (x : X) (hx:0<(S x).dim),jointPeak S p x hx=m) ∨ ∃ (y : Y) (hy:0<(T y).dim),jointPeak T q y hy=m) := by
  classical
  let Z:= {x:X//0<(S x).dim} ⊕ {y:Y//0<(T y).dim}
  let v:Z→ℝ:=Sum.elim (fun x=>jointPeak S p x.val x.property) (fun y=>jointPeak T q y.val y.property)
  by_cases h:Nonempty Z
  · haveI:Nonempty Z:=h
    let A:=Finset.univ.image v
    have hA:A.Nonempty:=Finset.univ_nonempty.image _
    let m:=A.max' hA
    have bnd z:v z≤m:=Finset.le_max' _ _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)
    obtain ⟨z,_,hz⟩:=Finset.mem_image.mp (Finset.max'_mem A hA)
    right
    refine ⟨m,fun x hx=>bnd (Sum.inl ⟨x,hx⟩),fun y hy=>bnd (Sum.inr ⟨y,hy⟩),?_⟩
    rcases z with ⟨x,hx⟩|⟨y,hy⟩
    · exact Or.inl ⟨x,hx,hz⟩
    · exact Or.inr ⟨y,hy,hz⟩
  · left
    constructor
    · intro x
      by_contra he
      exact h ⟨Sum.inl ⟨x,Nat.pos_of_ne_zero he⟩⟩
    · intro y
      by_contra he
      exact h ⟨Sum.inr ⟨y,Nat.pos_of_ne_zero he⟩⟩

private theorem acquire_by_volume (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (v:ℝ) (n:ℕ) :
    ∀ (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u), volume S T=n →
    (∀x,(S x).dim≤d) → (∀y,(T y).dim≤d) → ∀K:PureChannel S T N,Capped K →
    RowEvents (weightedRows S p) (weightedRows T q) K → Induction.heightBelow (anchorDelta S T p q) v →
    LevelRealized S T p q v N := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S T hn hdi hdo K hc he high
    obtain ⟨_,hz⟩|⟨m,bs,bt,att⟩:=peak_or_exhausted S T p q
    · exact empty_target_realized S T p q v (source_above_zero T q hq v fun y hy=>by rw [hz y] at hy;omega)
    · let C:=clipBounded S p hp m bs
      let B:=clipBounded T q hq m bt
      rcases lt_trichotomy m v with below|hit|above
      · exact empty_target_realized S T p q v (source_above_zero T q hq v fun y hy=>(bt y hy).trans_lt below)
      · subst m
        exact attained_comparator hd hu hs S T p q hp hq K hc he v bs hdi hdo C B
      · let S':=fun x=>(S x).residue (C x)
        let T':=fun y=>(T y).residue (B y)
        have e:=high m above
        let L:=frameChannel (fun x=>(C x).tail) (fun y=>(B y).tail) K
        obtain ⟨hc',he'⟩:=residue_comparator hd hu hs S T p q hp hq K hc he m bs C B e
        have lower:volume S' T'<n:=lt_of_lt_of_eq (drops_on_peak S T p q hp hq m C B att) hn
        have hdS (x):(S' x).dim≤d:=(C x).le.trans (hdi x)
        have hdT (y):(T' y).dim≤d:=(B y).le.trans (hdo y)
        have hv:Induction.heightBelow (anchorDelta S' T' p q) v := by
          intro z hz
          change anchorAtom (fun x=>(S x).residue (C x)) p z-anchorAtom (fun y=>(T y).residue (B y)) q z=0
          by_cases hm:z=m
          · subst z;rw [residue_erased_atom S p m C,residue_erased_atom T q m B,sub_self]
          · rw [residue_atom S p hp m z C hm,residue_atom T q hq m z B hm]
            exact high z hz
        have inner:=ih (volume S' T') lower S' T' rfl hdS hdT L hc' he' hv
        exact lift_residue S T p q hp hq m v above.ne C B inner

/-- The actual (not abstractly assumed) quantum comparisons exist at **every
height at or above the highest nonzero signed anchor atom**. When the measure
is identically zero this gives every height. The original rectangular Kraus
list length suffices. Every spectator row is retained and every active
denominator intertwines on the resulting comparison. -/
theorem acquire_all_heights (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (hdi:∀x,(S x).dim≤d) (hdo:∀y,(T y).dim≤d)
    (K:PureChannel S T N) (hc:Capped K) (he:RowEvents (weightedRows S p) (weightedRows T q) K)
    (v:ℝ) (high:Induction.heightBelow (anchorDelta S T p q) v) : LevelRealized S T p q v N :=
  acquire_by_volume hd hu hs p q hp hq v (volume S T) S T rfl hdi hdo K hc he high

end Release007.Harmonic
