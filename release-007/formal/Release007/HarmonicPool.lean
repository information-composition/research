import Release007.HarmonicTypes
import Release007.HarmonicFiber
import Release007.InductionIrreducible
import Release007.InductionGraded
/-! # Assemble all prefix tuples into one global scale-class pool before any sector is examined -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J R C : Type v} {G : Type}

/-- A global pool of finite positive-dimensional faithful Hermitian relatives. -/
structure PrefixPool (J : Type v) (C : Type v) where
  dim : C→ℕ
  positive : ∀c,0<dim c
  rel : (c:C)→J→Operator (Fin (dim c))
  faithful : ∀c j,(rel c j).PosDef

/-- The construction applies to a real graded heterogeneous flag experiment. -/
abbrev poolOfFlags {J R : Type} (H : Graded.Flags R G) (b : R) (den : J → R) : PrefixPool J (Fin H.count) where
  dim := H.dim
  positive := H.dim_pos
  rel c j := hermitianRelative (H.block b c) (H.block (den j) c)
  faithful c j := hermitianRelative_pd _ _ (H.faithful b c) (H.faithful (den j) c)

def PrefixPool.cover (P : PrefixPool J C) (c : C) : Induction.IrredFrameCover (P.rel c) :=
  Classical.choice (Induction.simultaneous_hermitian (P.dim c) (P.positive c) (P.rel c) (fun j => (P.faithful c j).isHermitian))

abbrev PrefixPool.Atom (P : PrefixPool J C) := (c:C) × (P.cover c).idx

abbrev PrefixPool.family (P : PrefixPool J C) : RawFamily J P.Atom where
  size b := (P.cover b.1).dim b.2
  positive b := (P.cover b.1).dim_pos b.2
  tuple b := Induction.compress ((P.cover b.1).frame b.2) (P.rel b.1)
  pd b j := (P.faithful b.1 j).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective ((P.cover b.1).iso b.2))
  irr b := (P.cover b.1).irred b.2

abbrev PrefixPool.Tag (P : PrefixPool J C) := TupleType P.family.size P.family.normed × (J→ℝ)
def PrefixPool.atomTag (P : PrefixPool J C) (c:C) (b:(P.cover c).idx) : P.Tag := P.family.tag ⟨c,b⟩
abbrev PrefixPool.LocalTag (P : PrefixPool J C) (c : C) := Set.range (P.atomTag c)
abbrev PrefixPool.Multiplicity (P : PrefixPool J C) (c : C) (t : P.LocalTag c) :=
  {b : (P.cover c).idx // P.atomTag c b = t.val}

noncomputable instance localTagFintype (P : PrefixPool J C) (c:C) : Fintype (P.LocalTag c) := Fintype.ofFinite _
noncomputable instance multiplicityFintype (P : PrefixPool J C) (c:C) (t : P.LocalTag c) : Fintype (P.Multiplicity c t) :=
  Fintype.ofFinite _
noncomputable instance multiplicityDecidableEq (P : PrefixPool J C) (c:C) (t : P.LocalTag c) : DecidableEq (P.Multiplicity c t) :=
  Classical.decEq _

lemma multiplicity_nonempty (P : PrefixPool J C) (c:C) (t : P.LocalTag c) : Nonempty (P.Multiplicity c t) := by
  obtain ⟨b,hb⟩ := t.property
  exact ⟨⟨b,hb⟩⟩

abbrev PrefixPool.factorDim (P : PrefixPool J C) (t:P.Tag) := P.family.size t.1.out

/-- The actual aligned isometry from the common reference factor into one
raw block of one prefix, using the earlier global representative. -/
def PrefixPool.alignedFrame (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (b:P.Multiplicity c t) :
    Matrix (Fin (P.dim c)) (Fin (P.factorDim t.val)) ℂ :=
  (P.cover c).frame b.val * (alignTo P.family.size P.family.normed t.val.1 ⟨c,b.val⟩ (congrArg Prod.fst b.property)).map

theorem PrefixPool.aligned_iso (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (b:P.Multiplicity c t) :
    (P.alignedFrame c t b)ᴴ * P.alignedFrame c t b = 1 := by
  let e := alignTo P.family.size P.family.normed t.val.1 ⟨c,b.val⟩ (congrArg Prod.fst b.property)
  change (((P.cover c).frame b.val)*e.map)ᴴ*(((P.cover c).frame b.val)*e.map)=1
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc ((P.cover c).frame b.val)ᴴ _ _,(P.cover c).iso,Matrix.one_mul,e.left_inv]

theorem PrefixPool.aligned_orth (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (b a:P.Multiplicity c t) (hne:b≠a) :
    (P.alignedFrame c t b)ᴴ * P.alignedFrame c t a = 0 := by
  let e := alignTo P.family.size P.family.normed t.val.1 ⟨c,b.val⟩ (congrArg Prod.fst b.property)
  let f := alignTo P.family.size P.family.normed t.val.1 ⟨c,a.val⟩ (congrArg Prod.fst a.property)
  change (((P.cover c).frame b.val)*e.map)ᴴ*(((P.cover c).frame a.val)*f.map)=0
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc ((P.cover c).frame b.val)ᴴ _ _,
    (P.cover c).orth _ _ (fun he => hne (Subtype.ext he)), Matrix.zero_mul,Matrix.mul_zero]

def PrefixPool.sliceFrame (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (l:Fin (P.factorDim t.val)) :
    Matrix (Fin (P.dim c)) (P.Multiplicity c t) ℂ := factorSlice (P.alignedFrame c t) l

theorem PrefixPool.slice_iso (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (l:Fin (P.factorDim t.val)) :
    (P.sliceFrame c t l)ᴴ*P.sliceFrame c t l=1 := by
  apply factorSlice_isometry
  intro b a
  by_cases he:b=a
  · subst a;simpa using P.aligned_iso c t b
  · simpa [he] using P.aligned_orth c t b a he

end Release007.Harmonic
