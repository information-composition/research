import Release007.Foundations

/-! # Restriction of a classical exact catalytic converter to common letters

For positive physical inputs a stochastic product-return converter cannot leak
out of the common support. Equal physical row masses force all restricted
inequalities to be saturated individually. Normalizing each restricted helper
row then yields a faithful replacement. This formalizes the classical analogue
of the common-face shorting argument, without presupposing a quantum short.
-/
open scoped BigOperators
noncomputable section
namespace Release007

/-- A faithful witness on any nonempty finite alphabet fits the official ordinal encoding. -/
theorem faithfulReplacement_of_witness [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    [Nonempty I] {P : Table I X} {Q : Table I Y} {R : Table I A} {C : (X × A) → (Y × A) → ℝ}
    (hp : Positive P) (hw : ClassicalWitness P Q R C) (hr : Positive R) :
    FaithfulReplacement P Q := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let R' : Table I (Fin (Fintype.card A)) := fun i a => R i (e a)
  let ex := Equiv.prodCongr (Equiv.refl X) e
  let ey := Equiv.prodCongr (Equiv.refl Y) e
  let C' : (X × Fin (Fintype.card A)) → (Y × Fin (Fintype.card A)) → ℝ :=
    fun a b => C (ex a) (ey b)
  have wc : ClassicalWitness P Q R' C' := by
    constructor
    · exact fun i a => hw.nonneg i (e a)
    · intro i
      exact (e.sum_comp (R i)).trans (hw.normalized i)
    · refine ⟨fun x y => hw.capacity.1 _ _,fun x => ?_⟩
      exact (ey.sum_comp (C (ex x))).le.trans (hw.capacity.2 (ex x))
    · intro i y
      exact (Fintype.sum_equiv ex _ (fun x => product P R i x * C x (ey y)) (fun _ => rfl)).trans
        (hw.exactReturn i (ey y))
  have hr' : Positive R' := fun i a => hr i (e a)
  refine ⟨_, Fintype.card_pos, R', C', wc, hr', fun hm => ?_⟩
  let i : I := Classical.arbitrary I
  apply stochastic_of_mass_eq wc.capacity wc.exactReturn i
  · exact fun z => mul_pos (hp i z.1) (hr' i z.2)
  · simpa only [mass_product P wc.normalized, mass_product Q wc.normalized] using hm i

theorem ordinary_to_faithful [Fintype X] [Fintype Y] [Nonempty I] {P : Table I X} {Q : Table I Y}
    {C : X → Y → ℝ} (hp : Positive P) (hc : Substochastic C) (hex : Converts P Q C) :
    FaithfulReplacement P Q := by
  let R : Table I Unit := fun _ _ => 1
  let C' : (X × Unit) → (Y × Unit) → ℝ := fun x y => C x.1 y.1
  apply faithfulReplacement_of_witness (R := R) (C := C') hp _ (fun _ _ => zero_lt_one)
  constructor
  · exact fun _ _ => zero_le_one
  · intro i
    simp [R]
  · refine ⟨fun z w => hc.1 _ _,fun z => ?_⟩
    simpa [Fintype.sum_prod_type, C'] using hc.2 z.1
  · intro i y
    simpa [Fintype.sum_prod_type, product, C', R] using hex i y.1

/-- No positive input letter may flow to any letter missing in that row. -/
theorem noLeak [Fintype X] [Fintype Y] [Fintype A] {P : Table I X} {Q : Table I Y}
    {R : Table I A} {C : (X × A) → (Y × A) → ℝ}
    (hp : Positive P) (hw : ClassicalWitness P Q R C)
    {i : I} {a b : A} (ha : 0 < R i a) (hb : R i b = 0) (x : X) (y : Y) : C (x,a) (y,b) = 0 := by
  classical
  have hzero := hw.exactReturn i (y,b)
  change ∑ xa, product P R i xa * C xa (y,b) = Q i y * R i b at hzero
  rw [hb, mul_zero] at hzero
  have hval := (Finset.sum_eq_zero_iff_of_nonneg (fun z (_ : z ∈ Finset.univ) =>
    mul_nonneg (mul_nonneg (hp i z.1).le (hw.nonneg i z.2)) (hw.capacity.1 z (y,b)))).mp hzero
    (x,a) (Finset.mem_univ _)
  exact (mul_eq_zero.mp hval).resolve_left (mul_pos (hp i x) ha).ne'

def cutKernel (S : Finset A) (C : (X × A) → (Y × A) → ℝ) :
    (X × {a // a ∈ S}) → (Y × {a // a ∈ S}) → ℝ :=
  fun x y => C (x.1,x.2.val) (y.1,y.2.val)

theorem cut_stochastic [Fintype Y] [Fintype A] (S : Finset A) {C : (X × A) → (Y × A) → ℝ}
    (h : Stochastic C) (hc : ∀ x a, a ∈ S → ∀ y b, b ∉ S → C (x,a) (y,b) = 0) :
    Stochastic (cutKernel S C) := by
  classical
  refine ⟨fun x y => h.1 _ _,fun ⟨x,a⟩ => ?_⟩
  calc
    _ = ∑ y, ∑ b ∈ S, C (x,a.val) (y,b) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun y _ => Finset.sum_coe_sort S (fun b => C (x,a.val) (y,b)))
    _ = ∑ y, ∑ b, C (x,a.val) (y,b) := by
      exact Finset.sum_congr rfl (fun y _ => Finset.sum_subset (Finset.subset_univ _)
        (fun b _ hb => hc x a.val a.property y b hb))
    _ = 1 := by simpa only [Fintype.sum_prod_type] using h.2 (x,a.val)

/-- On a closed subset every exact output equation survives restriction, not
only the total mass. Original physical row masses must match. -/
theorem cut_exact [Fintype X] [Fintype Y] [Fintype A] (S : Finset A)
    {P : Table I X} {Q : Table I Y} {R : Table I A} {C : (X × A) → (Y × A) → ℝ}
    (hp : Nonnegative P) (hw : ClassicalWitness P Q R C) (hsto : Stochastic (cutKernel S C))
    (hm : ∀ i, ∑ x, P i x = ∑ y, Q i y) :
    Converts (product P (fun i (a : {a // a ∈ S}) => R i a.val))
      (product Q (fun i (a : {a // a ∈ S}) => R i a.val)) (cutKernel S C) := by
  classical
  intro i z
  let u : Y × S → ℝ := fun y => ∑ x : X × S, P i x.1 * R i x.2.val * cutKernel S C x y
  let t : Y × S → ℝ := fun y => Q i y.1 * R i y.2.val
  have lower (y : Y × S) : u y ≤ t y := by
    calc
      _ = ∑ x, ∑ a ∈ S, P i x * R i a * C (x,a) (y.1,y.2.val) := by
        dsimp [u,cutKernel]
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_coe_sort S (fun a => P i x * R i a * C (x,a) (y.1,y.2.val)))
      _ ≤ ∑ x, ∑ a, P i x * R i a * C (x,a) (y.1,y.2.val) := by
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun a _ _ => mul_nonneg
            (mul_nonneg (hp i x) (hw.nonneg i a)) (hw.capacity.1 _ _))
      _ = t y := by simpa only [Fintype.sum_prod_type, product, t] using hw.exactReturn i (y.1,y.2.val)
  have tot : ∑ y, u y = ∑ y,t y := by
    calc
      _ = ∑ x : X × S, P i x.1 * R i x.2.val := by
        dsimp [u]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hsto.2, mul_one]
      _ = (∑ x, P i x) * ∑ a : S, R i a.val := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, Finset.sum_mul]
      _ = (∑ y, Q i y) * ∑ a : S, R i a.val := by rw [hm]
      _ = ∑ y, t y := by
        rw [Fintype.sum_prod_type]
        simp only [t, ← Finset.mul_sum, Finset.sum_mul]
  have hz : ∑ y, (t y - u y) = 0 := by rw [Finset.sum_sub_distrib, tot, sub_self]
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ Finset.univ) =>
    sub_nonneg.mpr (lower y))).mp hz z (Finset.mem_univ _)
  exact (sub_eq_zero.mp hh).symm

theorem common_face_faithful [Nonempty I] [Fintype X] [Fintype Y] [Fintype A]
    {P : Table I X} {Q : Table I Y} {R : Table I A} {C : (X × A) → (Y × A) → ℝ}
    (hp : Positive P) (hw : ClassicalWitness P Q R C) (hs : Stochastic C)
    (hm : ∀ i, ∑ x, P i x = ∑ y,Q i y) (hcom : ∃ a, ∀ i, 0 < R i a) :
    FaithfulReplacement P Q := by
  classical
  let S : Finset A := Finset.univ.filter fun a => ∀ i, 0 < R i a
  have mem (a : A) : a ∈ S ↔ ∀ i, 0 < R i a := by simp [S]
  obtain ⟨a₀,h₀⟩ := hcom
  haveI : Nonempty S := ⟨⟨a₀,(mem a₀).mpr h₀⟩⟩
  have hclose : ∀ x a, a ∈ S → ∀ y b, b ∉ S → C (x,a) (y,b) = 0 := by
    intro x a ha y b hb
    have hx : ¬ ∀ i, 0 < R i b := fun hall => hb ((mem b).mpr hall)
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    exact noLeak hp hw ((mem a).mp ha i) (le_antisymm hi (hw.nonneg i b)) x y
  have hcut := cut_stochastic S hs hclose
  have hex := cut_exact S (fun i x => (hp i x).le) hw hcut hm
  let m : I → ℝ := fun i => ∑ a : S, R i a.val
  have hmpos (i : I) : 0 < m i := Finset.sum_pos
    (fun a _ => (mem a.val).mp a.property i) Finset.univ_nonempty
  let R' : Table I S := fun i a => R i a.val * (m i)⁻¹
  have hpos : Positive R' := fun i a => mul_pos ((mem a.val).mp a.property i) (inv_pos.mpr (hmpos i))
  apply faithfulReplacement_of_witness (R := R') (C := cutKernel S C) hp _ hpos
  constructor
  · exact fun i a => (hpos i a).le
  · intro i
    change ∑ a : S, R i a.val * (m i)⁻¹ = 1
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (hmpos i).ne'
  · exact sto_substo hcut
  · intro i y
    have he := congrArg (fun a : ℝ => a * (m i)⁻¹) (hex i y)
    simp only [product, Finset.sum_mul] at he
    simpa only [product, R', mul_assoc, mul_comm ((m i)⁻¹), mul_left_comm] using he

end Release007
