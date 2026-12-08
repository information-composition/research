import Release007.Foundations
import Release007.InductionSupport
import Release007.InductionAtoms

/-!
# Exact finite heterogeneous-flag model (paper §§1.1, 2, 7)
The named `SelectedGradeStatement n` is a **proposition**, not an axiom or proof.
It uses arbitrary natural rank integral coordinates for the finitely generated
torsion-free grades (choose a lattice isomorphism), arbitrary selected subsets,
full Cartesian occurrence restrictions, genuine rectangular complex Kraus
operators between flag-specific Hilbert dimensions, exact product equations,
and an explicit real grade-mass convolution. Nothing is imposed off the selected set.
-/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise ComplexOrder
open Matrix

abbrev Lattice (r : ℕ) := Fin r → ℤ

/-- Original flag data. Distinct flags may share a grade, with different dimensions. -/
structure Flags (I G : Type*) where
  count : ℕ
  dim : Fin count → ℕ
  dim_pos : ∀ c, 0 < dim c
  grade : Fin count → G
  block : I → (c : Fin count) → Operator (Fin (dim c))
  faithful : ∀ i c, (block i c).PosDef
  normalized : ∀ i, ∑ c, (block i c).trace.re = 1

variable {I G X Y Z W : Type*}

def flagSupport {F : Type*} [Fintype F] [DecidableEq G] (g : F → G) : Finset G :=
  Finset.univ.image g

def flagMass {F : Type*} [Fintype F] (g : F → G) (R : Table I F) (i : I) (t : G) : ℝ :=
  Induction.fiberMass (R i) g t

def traceTable (H : Flags I G) : Table I (Fin H.count) := fun i c => (H.block i c).trace.re

/-- Rectangular homogeneous Kraus operators between the two actual flag dimensions
at each pair of input/output occurrences. A common finite branch bound incurs no
loss: pad the finitely many individual Kraus lists with zeros. -/
abbrev HKraus (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count) (r : ℕ) :=
  (z : Z) → (w : W) → Fin r → Matrix (Fin (H.dim (dst w))) (Fin (H.dim (src z))) ℂ

def hEffect [Fintype W] (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (z : Z) : Operator (Fin (H.dim (src z))) :=
  ∑ w, ∑ j, (K z w j)ᴴ * K z w j

def HTNI [Fintype W] (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) : Prop :=
  ∀ z, ((1 : Operator (Fin (H.dim (src z)))) - hEffect H src dst K z).PosSemidef

def HTP [Fintype W] (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) : Prop :=
  ∀ z, hEffect H src dst K z = 1

def HReturn [Fintype Z] (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r) : Prop :=
  ∀ i w, (∑ z, ∑ j, (p i z : ℂ) • (K z w j * H.block i (src z) * (K z w j)ᴴ)) =
    (q i w : ℂ) • H.block i (dst w)

/-- Eq. (2), including arbitrary finite local incidences, unnormalized physical
masses and raw faithful blocks. Empty source/target types are allowed. -/
def HasRawCP [Fintype Z] [Fintype W] (H : Flags I G)
    (src : Z → Fin H.count) (dst : W → Fin H.count) (p : Table I Z) (q : Table I W) : Prop :=
  ∃ r : ℕ, ∃ K : HKraus H src dst r, HTNI H src dst K ∧ HReturn H src dst p q K

/-- All Cartesian physical/flag pairs, cut only by total grade. -/
abbrev Occ [Add G] {A F : Type*} (a : A → G) (g : F → G) (t : G) :=
  {z : A × F // a z.1 + g z.2=t}

variable [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]

def quantumSector (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G)
    (H : Flags I G) (t : G) : Prop :=
  HasRawCP H (fun z : Occ a H.grade t => z.1.2) (fun w : Occ b H.grade t => w.1.2)
    (fun i z => P i z.1.1) (fun i w => Q i w.1.1)

def classicalSector {F : Type*} [Fintype F] (P : Table I X) (Q : Table I Y)
    (a : X → G) (b : Y → G) (g : F → G) (R : Table I F) (t : G) : Prop :=
  ∃ K : Occ a g t → Occ b g t → ℝ, Substochastic K ∧
    Converts (fun i z => P i z.1.1 * R i z.1.2) (fun i w => Q i w.1.1 * R i w.1.2) K

/-- Finitely supported convolution with a probability supported precisely on B.
Positivity and normalization are specified separately in the replacement. -/
def paddedMass (H : Flags I G) (B : Finset G) (u : Table I {g // g ∈ B}) (i : I) (t : G) : ℝ :=
  ∑ z : {g // g ∈ B}, u i z * flagMass H.grade (traceTable H) i (t-z.val)

def SelectedReplacement (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G)
    (H : Flags I G) (U : Set G) : Prop :=
  ∃ (B : Finset G), B.Nonempty ∧ ∃ (u : Table I {g // g ∈ B}), Positive u ∧ Normalized u ∧
    ∃ (n : ℕ), 0 < n ∧ ∃ (g : Fin n → G) (R : Table I (Fin n)), Positive R ∧ Normalized R ∧
      flagSupport g = flagSupport H.grade + B ∧
      (∀ i t, flagMass g R i t = paddedMass H B u i t) ∧
      ∀ t ∈ Induction.erosion U B, classicalSector P Q a b g R t

/-- Full statement in lattice coordinates. There is deliberately no unconditional
declaration of this proposition for general n, nor a postulated comparison axiom. -/
def SelectedGradeStatement (n : ℕ) : Prop :=
  ∀ (rank m l : ℕ), 0 < m → 0 < l →
    ∀ (P : Table (Fin n) (Fin m)) (Q : Table (Fin n) (Fin l))
      (a : Fin m → Lattice rank) (b : Fin l → Lattice rank)
      (H : Flags (Fin n) (Lattice rank)) (U : Set (Lattice rank)),
      Positive P → Positive Q → (∀ t ∈ U, quantumSector P Q a b H t) →
      SelectedReplacement P Q a b H U

end Release007.Graded