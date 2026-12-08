import Release007.HarmonicRawBlocks
/-! # A single globally aligned normalized representative for every irreducible scale class -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v w
variable {J : Type v}

structure UnitaryEquiv {n m : ℕ} (P : J→Operator (Fin n)) (Q : J→Operator (Fin m)) where
  map : Matrix (Fin m) (Fin n) ℂ
  left_inv : mapᴴ*map=1
  right_inv : map*mapᴴ=1
  conjugates : ∀j,Q j=map*P j*mapᴴ

def UnitaryEquiv.refl {n} (P : J→Operator (Fin n)) : UnitaryEquiv P P :=
  ⟨1,by simp,by simp,fun _ => by simp⟩
def UnitaryEquiv.symm {n m} {P : J→Operator (Fin n)} {Q : J→Operator (Fin m)}
    (e : UnitaryEquiv P Q) : UnitaryEquiv Q P where
  map := e.mapᴴ
  left_inv := by simpa only [Matrix.conjTranspose_conjTranspose] using e.right_inv
  right_inv := by simpa only [Matrix.conjTranspose_conjTranspose] using e.left_inv
  conjugates j := by
    rw [e.conjugates j,Matrix.conjTranspose_conjTranspose,←Matrix.mul_assoc e.mapᴴ _ _,←Matrix.mul_assoc e.mapᴴ e.map,e.left_inv,
      Matrix.one_mul,Matrix.mul_assoc,e.left_inv,Matrix.mul_one]

def UnitaryEquiv.trans {n m k} {P : J→Operator (Fin n)} {Q : J→Operator (Fin m)} {R : J→Operator (Fin k)}
    (e : UnitaryEquiv P Q) (f : UnitaryEquiv Q R) : UnitaryEquiv P R where
  map := f.map*e.map
  left_inv := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc f.mapᴴ f.map,f.left_inv,Matrix.one_mul,e.left_inv]
  right_inv := by rw [Matrix.conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc f.map e.map,e.right_inv,Matrix.mul_one,f.right_inv]
  conjugates j := by rw [f.conjugates,e.conjugates];simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- One global equivalence relation on an arbitrarily indexed, heterogeneously
sized family of tuples (in use the trace-normalized raw blocks from all prefixes). -/
def tupleSetoid {F : Type w} (n : F→ℕ) (P : (b:F)→J→Operator (Fin (n b))) : Setoid F where
  r a b := Nonempty (UnitaryEquiv (P a) (P b))
  iseqv := ⟨fun a => ⟨UnitaryEquiv.refl (P a)⟩,fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev TupleType {F : Type w} (n : F→ℕ) (P : (b:F)→J→Operator (Fin (n b))) := Quotient (tupleSetoid n P)
def tupleType {F : Type w} (n : F→ℕ) (P : (b:F)→J→Operator (Fin (n b))) (b:F) : TupleType n P :=
  Quotient.mk (tupleSetoid n P) b

/-- For each class α, every individual block b in that class can be
unitarily aligned to *one fixed reference tuple* without reference to any
particular actual comparison or grade sector. -/
def alignTo {F : Type w} (n : F→ℕ) (P : (b:F)→J→Operator (Fin (n b)))
    (α : TupleType n P) (b:F) (hb : tupleType n P b=α) : UnitaryEquiv (P α.out) (P b) := by
  apply Classical.choice
  have he : Quotient.mk (tupleSetoid n P) α.out = Quotient.mk (tupleSetoid n P) b := (Quotient.out_eq α).trans hb.symm
  exact Quotient.exact he

/-- If aligned tuples have a common irreducible representative, an ordinary
intertwiner has a scalar identity as its actual coordinate matrix there. -/
theorem aligned_scalar {n m k : ℕ} [Nonempty (Fin k)] {P : J→Operator (Fin n)} {Q : J→Operator (Fin m)}
    (R : J→Operator (Fin k)) (hirr : Analytic.Schur.Irreducible R)
    (e : UnitaryEquiv R P) (f : UnitaryEquiv R Q) (L : Matrix (Fin m) (Fin n) ℂ)
    (hL : ∀j,L*P j=Q j*L) : ∃c:ℂ,f.mapᴴ*L*e.map=c • (1 : Operator (Fin k)) := by
  apply Analytic.Schur.scalar_commutant R hirr
  intro j
  have he : P j*e.map=e.map*R j := by
    rw [e.conjugates,Matrix.mul_assoc,e.left_inv,Matrix.mul_one]
  have hf : f.mapᴴ*Q j=R j*f.mapᴴ := by
    rw [f.conjugates,←Matrix.mul_assoc _ _ f.mapᴴ,←Matrix.mul_assoc f.mapᴴ f.map,f.left_inv,Matrix.one_mul]
  calc
    _ = f.mapᴴ * (L*(e.map*R j)) := by simp only [Matrix.mul_assoc]
    _ = f.mapᴴ * (L*(P j*e.map)) := congrArg (fun Z => f.mapᴴ*(L*Z)) he.symm
    _ = (f.mapᴴ*Q j)*(L*e.map) := by rw [←Matrix.mul_assoc L (P j),hL];simp only [Matrix.mul_assoc]
    _ = _ := by rw [hf];simp only [Matrix.mul_assoc]

/-- A forced trace ratio exactly cancels the physical ratio in the
intertwining equation for trace-normalized tuples. -/
theorem normalized_intertwining {n m} [Nonempty (Fin m)] (P : J→Operator (Fin n)) (Q : J→Operator (Fin m))
    (hq : ∀j,(Q j).PosDef) (s : J→ℝ) (hs : ∀j,0<s j) (L : Matrix (Fin m) (Fin n) ℂ)
    (hlink : ∀j,L*P j = (s j:ℂ) • (Q j*L)) (htr : ∀j,meanTrace (P j)=s j*meanTrace (Q j)) :
    ∀j,L*traceNormalized (P j)=traceNormalized (Q j)*L := by
  intro j
  simp only [traceNormalized,Matrix.mul_smul,Matrix.smul_mul,hlink,htr,smul_smul]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (hs j).ne',Complex.ofReal_ne_zero.mpr (meanTrace_pos (hq j)).ne']

end Release007.Harmonic
