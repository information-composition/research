import Release007.Diagonal
import Mathlib.Analysis.Matrix.PosDef

/-! # Positive physical entries force every Kraus branch to preserve each support

The basis change here is made **separately per hypothesis**. No claim that the
states are simultaneously diagonalizable is needed, or follows. This proves
the first substantive implication in §8.2 for *arbitrary noncommuting* helpers.
-/
open scoped BigOperators ComplexOrder Matrix
open Unitary
noncomputable section
namespace Release007

/-- Applying a single star-algebra basis change to every operator preserves
the literal product-return equations. -/
theorem productReturn_basis [Fintype X] [Fintype D] [DecidableEq D] [Fintype V]
    {P : Table I X} {Q : Table I Y} {τ : I → Operator D} {K : Kraus X Y V D}
    (h : ProductReturn P Q τ K) (e : Operator D ≃⋆ₐ[ℂ] Operator D) :
    ProductReturn P Q (fun i => e (τ i)) (fun x y v => e (K x y v)) := by
  intro i y
  have hc := congrArg (fun M => e M) (h i y)
  simpa only [map_sum, map_smul, map_mul, ← Matrix.star_eq_conjTranspose, map_star] using hc

theorem unitary_vec_injective [Fintype D] [DecidableEq D] (U : unitary (Operator D)) :
    Function.Injective (U.val.mulVec) := by
  intro u v h
  have hh := congrArg (fun a => (star U : Operator D) *ᵥ a) h
  simpa only [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec] using hh

theorem unitary_vec_surjective [Fintype D] [DecidableEq D] (U : unitary (Operator D)) :
    Function.Surjective (U.val.mulVec) := by
  intro v
  refine ⟨(star U : Operator D) *ᵥ v,?_⟩
  rw [Matrix.mulVec_mulVec, show U.val * star U.val = 1 from U.property.2, Matrix.one_mulVec]

theorem conjugated_mulVec [Fintype D] [DecidableEq D] (U : unitary (Operator D))
    (M : Operator D) (v : D → ℂ) :
    (conjStarAlgAut ℂ (Operator D) U M) *ᵥ (U.val *ᵥ v) = U.val *ᵥ (M *ᵥ v) := by
  rw [conjStarAlgAut_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc (_ * M),
    Unitary.coe_star_mul_self, mul_one, Matrix.mulVec_mulVec]

theorem support_basis [Fintype D] [DecidableEq D] (U : unitary (Operator D))
    (M : Operator D) (v : D → ℂ) :
    (U.val *ᵥ v) ∈ operatorSupport (conjStarAlgAut ℂ (Operator D) U M) ↔
      v ∈ operatorSupport M := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨z,rfl⟩ := unitary_vec_surjective U w
    rw [Matrix.toLin'_apply, conjugated_mulVec] at hw
    exact ⟨z, (unitary_vec_injective U) hw⟩
  · rintro ⟨z,rfl⟩
    exact ⟨U.val *ᵥ z, by rw [Matrix.toLin'_apply, conjugated_mulVec, Matrix.toLin'_apply]⟩

/-- Diagonal transition cannot flow from a positive coordinate into a zero
coordinate. This statement is per Kraus operator, not just for the sum. -/
theorem kraus_zero_on_forbidden [Fintype X] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {R : Table I D} {K : Kraus X Y V D}
    (hp : Positive P) (hr : Nonnegative R)
    (hex : ProductReturn P Q (fun i => diagState (R i)) K)
    {i : I} {a b : D} (ha : 0 < R i a) (hb : R i b = 0) (x : X) (y : Y) (v : V) :
    K x y v b a = 0 := by
  classical
  have hzero := diagonal_productReturn hex i (y,b)
  change ∑ z, (P i z.1 * R i z.2) * readout K z (y,b) = Q i y * R i b at hzero
  rw [hb, mul_zero] at hzero
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun z (_ : z ∈ Finset.univ) =>
    mul_nonneg (mul_nonneg (hp i z.1).le (hr i z.2)) (readout_nonnegative K z (y,b)))).mp hzero
    (x,a) (Finset.mem_univ _)
  have hread := (mul_eq_zero.mp h).resolve_left (mul_pos (hp i x) ha).ne'
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun w (_ : w ∈ Finset.univ) => Complex.normSq_nonneg (K x y w b a))).mp hread v (Finset.mem_univ _))

theorem diag_kraus_invariant [Fintype X] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {R : Table I D} {K : Kraus X Y V D}
    (hp : Positive P) (hr : Nonnegative R)
    (hex : ProductReturn P Q (fun i => diagState (R i)) K)
    (i : I) (x : X) (y : Y) (v : V) {u : D → ℂ}
    (hu : u ∈ operatorSupport (diagState (R i))) :
    (K x y v) *ᵥ u ∈ operatorSupport (diagState (R i)) := by
  rw [mem_diagSupport_iff] at hu ⊢
  intro b hb
  change ∑ a, K x y v b a * u a = 0
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : R i a = 0
  · simp [hu a h]
  · simp [kraus_zero_on_forbidden hp hr hex (lt_of_le_of_ne (hr i a) (Ne.symm h)) hb x y v]

/-- **§8.2, Kraus invariance** for arbitrary PSD conditional states. Requires
only positivity of the input physical entries and exact output product.
Does not require faithfulness, simultaneous diagonalization, TP, or even TNI. -/
theorem kraus_support_invariant [Fintype X] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {τ : I → Operator D} {K : Kraus X Y V D}
    (hp : Positive P) (hr : ∀ i, (τ i).PosSemidef) (hex : ProductReturn P Q τ K)
    (i : I) (x : X) (y : Y) (v : V) {u : D → ℂ} (hu : u ∈ operatorSupport (τ i)) :
    (K x y v) *ᵥ u ∈ operatorSupport (τ i) := by
  classical
  let U := star (hr i).isHermitian.eigenvectorUnitary
  let e := conjStarAlgAut ℂ (Operator D) U
  let r := (hr i).isHermitian.eigenvalues
  have hdiag : e (τ i) = diagState r := (hr i).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let p : Table Unit X := fun _ => P i
  let q : Table Unit Y := fun _ => Q i
  have heq : ProductReturn p q (fun _ => τ i) K := fun _ yy => hex i yy
  have hh := productReturn_basis heq e
  simp only [hdiag] at hh
  have hu' := (support_basis U (τ i) u).mpr hu
  change _ ∈ operatorSupport (e (τ i)) at hu'
  rw [hdiag] at hu'
  have h := diag_kraus_invariant (fun _ xx => hp i xx)
    (R := fun _ : Unit => r) (fun _ a => (hr i).eigenvalues_nonneg a) hh () x y v hu'
  change e (K x y v) *ᵥ (U.val *ᵥ u) ∈ operatorSupport (diagState r) at h
  rw [← hdiag] at h
  rw [show e (K x y v) *ᵥ (U.val *ᵥ u) = U.val *ᵥ ((K x y v) *ᵥ u) from conjugated_mulVec ..] at h
  exact (support_basis U (τ i) ((K x y v) *ᵥ u)).mp h

/-- Every nerve face intersection is a common invariant subspace. -/
theorem kraus_face_invariant [Fintype X] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {τ : I → Operator D} {K : Kraus X Y V D}
    (hp : Positive P) (hr : ∀ i, (τ i).PosSemidef) (hex : ProductReturn P Q τ K)
    (L : Finset I) (x : X) (y : Y) (v : V) {u : D → ℂ}
    (hu : ∀ i ∈ L, u ∈ operatorSupport (τ i)) :
    ∀ i ∈ L, (K x y v) *ᵥ u ∈ operatorSupport (τ i) :=
  fun i hi => kraus_support_invariant hp hr hex i x y v (hu i hi)

end Release007
