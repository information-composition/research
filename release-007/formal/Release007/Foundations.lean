import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Release 007 — formal statements and basic comparison calculus

Reference: *Finite quantum catalysts give no exact advantage in positive classical
statistical comparison*, Release 007, DOI 10.5281/zenodo.24963138. This namespace
uses complex matrices and real coefficients. Rows index hypotheses; the first
argument of a converter is the input letter. Every operator equation refers to the
**product** in each output letter (not a marginal-return condition).
-/

open scoped BigOperators ComplexOrder Matrix
noncomputable section
namespace Release007

abbrev Table (I X : Type*) := I → X → ℝ

def Nonnegative (P : Table I X) : Prop := ∀ i x, 0 ≤ P i x
def Positive (P : Table I X) : Prop := ∀ i x, 0 < P i x
def Normalized [Fintype X] (P : Table I X) : Prop := ∀ i, ∑ x, P i x = 1

/-- Conditional product. Both factors use the *same* hypothesis. -/
def product (P : Table I X) (R : Table I A) : Table I (X × A) :=
  fun i z => P i z.1 * R i z.2

def Substochastic [Fintype Y] (K : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y ≤ 1

def Stochastic [Fintype Y] (K : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

/-- Equality for each hypothesis and each output letter. -/
def Converts [Fintype X] (P : Table I X) (Q : Table I Y) (K : X → Y → ℝ) : Prop :=
  ∀ i y, ∑ x, P i x * K x y = Q i y

/-- A normalized helper, finite output alphabet and explicit product-return kernel. -/
structure ClassicalWitness [Fintype X] [Fintype Y] [Fintype A]
    (P : Table I X) (Q : Table I Y) (R : Table I A) (K : (X × A) → (Y × A) → ℝ) : Prop where
  nonneg : Nonnegative R
  normalized : Normalized R
  capacity : Substochastic K
  exactReturn : Converts (product P R) (product Q R) K

abbrev Operator (D : Type*) := Matrix D D ℂ

def Density [Fintype D] (M : Operator D) : Prop := M.PosSemidef ∧ M.trace = 1

/-- One common finite Kraus index suffices by padding with zero operators. -/
abbrev Kraus (X Y V D : Type*) := X → Y → V → Operator D

def effect [Fintype Y] [Fintype V] [Fintype D] (K : Kraus X Y V D) (x : X) : Operator D :=
  ∑ y, ∑ v, (K x y v).conjTranspose * K x y v

/-- Capacity in (1) expressed in the Loewner order, **not** entrywise order. -/
def TNI [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D] (K : Kraus X Y V D) : Prop :=
  ∀ x, ((1 : Operator D) - effect K x).PosSemidef

def TP [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D] (K : Kraus X Y V D) : Prop :=
  ∀ x, effect K x = 1

def ProductReturn [Fintype X] [Fintype V] [Fintype D]
    (P : Table I X) (Q : Table I Y) (τ : I → Operator D) (K : Kraus X Y V D) : Prop :=
  ∀ i y, (∑ x, ∑ v, (P i x : ℂ) • (K x y v * τ i * (K x y v).conjTranspose)) =
    (Q i y : ℂ) • τ i

def operatorSupport [Fintype D] [DecidableEq D] (M : Operator D) : Submodule ℂ (D → ℂ) :=
  LinearMap.range (Matrix.toLin' M)

def quantumNerve [Fintype D] [DecidableEq D] (τ : I → Operator D) : Set (Finset I) :=
  {L | L.Nonempty ∧ ∃ u : D → ℂ, u ≠ 0 ∧ ∀ i ∈ L, u ∈ operatorSupport (τ i)}

def classicalNerve (R : Table I A) : Set (Finset I) :=
  {L | L.Nonempty ∧ ∃ a, ∀ i ∈ L, 0 < R i a}

def samePreorder [Fintype D] [DecidableEq D] (τ : I → Operator D) (R : Table I A) : Prop :=
  ∀ i j, operatorSupport (τ i) ≤ operatorSupport (τ j) ↔
    ∀ a, 0 < R i a → 0 < R j a

/-- Predicate, not an established theorem. It expresses the conclusion of Theorem 1. -/
def FaithfulReplacement [Fintype X] [Fintype Y] (P : Table I X) (Q : Table I Y) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∃ (R : Table I (Fin a)) (K : (X × Fin a) → (Y × Fin a) → ℝ),
    ClassicalWitness P Q R K ∧ Positive R ∧
    ((∀ i, ∑ x, P i x = ∑ y, Q i y) → Stochastic K)

/-- Exact target for paper Theorem 1. A named proposition, **not** its proof. -/
def Theorem1Statement : Prop :=
  ∀ (k m n d r : ℕ), 0 < k → 0 < m → 0 < n → 0 < d →
    ∀ (P : Table (Fin k) (Fin m)) (Q : Table (Fin k) (Fin n))
      (τ : Fin k → Operator (Fin d)) (K : Kraus (Fin m) (Fin n) (Fin r) (Fin d)),
      Positive P → Positive Q → (∀ i, Density (τ i)) → (∀ i, (τ i).PosDef) →
      TNI K → ProductReturn P Q τ K → FaithfulReplacement P Q

/-- Exact target for paper Theorem 2, including the separate common-support conclusion.
    Merely well-typed here: this declaration does not claim a proof. -/
def Theorem2Statement : Prop :=
  ∀ (k m n d r : ℕ), 0 < k → 0 < m → 0 < n → 0 < d →
    ∀ (P : Table (Fin k) (Fin m)) (Q : Table (Fin k) (Fin n))
      (τ : Fin k → Operator (Fin d)) (K : Kraus (Fin m) (Fin n) (Fin r) (Fin d)),
      Positive P → Positive Q → Normalized P → Normalized Q → (∀ i, Density (τ i)) →
      TP K → ProductReturn P Q τ K →
      (∃ a : ℕ, 0 < a ∧ ∃ (R : Table (Fin k) (Fin a))
        (C : (Fin m × Fin a) → (Fin n × Fin a) → ℝ),
        ClassicalWitness P Q R C ∧ Stochastic C ∧ classicalNerve R = quantumNerve τ ∧
        samePreorder τ R) ∧
      ((∃ u : Fin d → ℂ, u ≠ 0 ∧ ∀ i, u ∈ operatorSupport (τ i)) → FaithfulReplacement P Q)

theorem sto_substo [Fintype Y] {K : X → Y → ℝ} (h : Stochastic K) : Substochastic K :=
  ⟨h.1, fun x => (h.2 x).le⟩

theorem tp_tni [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D] {K : Kraus X Y V D}
    (h : TP K) : TNI K := by
  intro x
  rw [h x, sub_self]
  exact Matrix.PosSemidef.zero

theorem mass_product [Fintype X] [Fintype A] (P : Table I X) {R : Table I A}
    (hR : Normalized R) (i : I) :
    ∑ z, product P R i z = ∑ x, P i x := by
  rw [Fintype.sum_prod_type]
  simp only [product, ← Finset.mul_sum, hR i, mul_one]

/-- Raw mass balance identity for an exact scalar kernel. -/
theorem capacity_mass [Fintype X] [Fintype Y] {P : Table I X} {Q : Table I Y}
    {K : X → Y → ℝ} (h : Converts P Q K) (i : I) :
    ∑ x, (P i x) * (∑ y, K x y) = ∑ y, Q i y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h i]

/-- Saturating just *one* strictly positive row makes every column of a TNI
converter stochastic. Does not assert faithfulness of unrelated rows. -/
theorem stochastic_of_mass_eq [Fintype X] [Fintype Y] {P : Table I X} {Q : Table I Y}
    {K : X → Y → ℝ} (hsub : Substochastic K) (h : Converts P Q K) (i : I)
    (hpos : ∀ x, 0 < P i x) (hm : ∑ x, P i x = ∑ y, Q i y) : Stochastic K := by
  classical
  refine ⟨hsub.1, fun x => ?_⟩
  have hz : ∑ a, P i a * (1 - ∑ b, K a b) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, capacity_mass h i, hm, sub_self]
  have zero_at := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ Finset.univ) => mul_nonneg (hpos a).le (sub_nonneg.mpr (hsub.2 a)))).mp hz x
    (Finset.mem_univ x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero_at).resolve_left (hpos x).ne')).symm

end Release007
