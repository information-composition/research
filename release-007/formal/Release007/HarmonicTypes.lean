import Release007.HarmonicAlignment
/-! # Global type and scale tags and a shared scalar factor on every aligned copy -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v w
variable {J : Type v} {F : Type w}

/-- All irreducible raw members across the prefix flags simultaneously. A
member's identity is the occurrence in the list, not its normalized type. -/
structure RawFamily (J : Type v) (F : Type w) where
  size : F→ℕ
  positive : ∀b,0<size b
  tuple : (b:F)→J→Operator (Fin (size b))
  pd : ∀b j,(tuple b j).PosDef
  irr : ∀b,Analytic.Schur.Irreducible (tuple b)

def RawFamily.normed (f : RawFamily J F) (b:F) (j:J) := traceNormalized (f.tuple b j)
def RawFamily.scale (f : RawFamily J F) (b:F) (j:J) := meanTrace (f.tuple b j)
def RawFamily.kind (f : RawFamily J F) (b:F) := tupleType f.size f.normed b
def RawFamily.tag (f : RawFamily J F) (b:F) := (f.kind b,f.scale b)

theorem RawFamily.scale_pos (f : RawFamily J F) (b:F) (j:J) : 0<f.scale b j := by
  haveI : Nonempty (Fin (f.size b)) := ⟨⟨0,f.positive b⟩⟩
  exact meanTrace_pos (f.pd b j)

theorem RawFamily.norm_irr (f : RawFamily J F) (b:F) : Analytic.Schur.Irreducible (f.normed b) := by
  exact irreducible_scaled (f.tuple b) (f.irr b) _ (fun j => inv_ne_zero (Complex.ofReal_ne_zero.mpr (f.scale_pos b j).ne'))

/-- The normalized kind and scale vector together give the raw type. A branch
with fixed positive gamma has at most ONE destination raw tag for its source
tag, regardless of equivalent multiplicity copies. -/
theorem RawFamily.nonzero_tag (f : RawFamily J F) (b c:F)
    (L : Matrix (Fin (f.size c)) (Fin (f.size b)) ℂ)
    (s : J→ℝ) (hs : ∀j,0<s j) (hlink : ∀j,L*f.tuple b j=(s j:ℂ) • (f.tuple c j*L)) (hn : L≠0) :
    f.tag c=(f.kind b,fun j => f.scale b j / s j) := by
  haveI : Nonempty (Fin (f.size b)) := ⟨⟨0,f.positive b⟩⟩
  haveI : Nonempty (Fin (f.size c)) := ⟨⟨0,f.positive c⟩⟩
  obtain ⟨_,_,U,_,_,hU,hV,htr,hN⟩ := scaled_irreducible_intertwiner _ _ (f.pd b) (f.pd c)
    (f.irr b) (f.irr c) s hs L hn hlink
  apply Prod.ext
  · apply Quotient.sound
    exact ⟨(UnitaryEquiv.symm (⟨U,hU,hV,hN⟩ : UnitaryEquiv (f.normed b) (f.normed c)))⟩
  · funext j
    change meanTrace (f.tuple c j)=meanTrace (f.tuple b j)/s j
    rw [htr]
    field_simp [(hs j).ne']

/-- The two fixed bases were chosen by kind *before* looking at the branch.
After that one choice each comparison has a scalar identity in the common
factor basis, including the zero branch. -/
theorem RawFamily.aligned_entry (f : RawFamily J F) (α : TupleType f.size f.normed) (b c:F)
    (hb : f.kind b=α) (hc : f.kind c=α) (L : Matrix (Fin (f.size c)) (Fin (f.size b)) ℂ)
    (s : J→ℝ) (hs : ∀j,0<s j) (hlink : ∀j,L*f.tuple b j=(s j:ℂ) • (f.tuple c j*L)) :
    ∃z:ℂ,(alignTo f.size f.normed α c hc).mapᴴ*L*(alignTo f.size f.normed α b hb).map =
      z • (1:Operator (Fin (f.size α.out))) := by
  classical
  haveI : Nonempty (Fin (f.size α.out)) := ⟨⟨0,f.positive _⟩⟩
  haveI : Nonempty (Fin (f.size c)) := ⟨⟨0,f.positive c⟩⟩
  by_cases hn : L=0
  · exact ⟨0,by rw [hn,Matrix.mul_zero,Matrix.zero_mul,zero_smul]⟩
  have ht := f.nonzero_tag b c L s hs hlink hn
  have htr (j) : meanTrace (f.tuple b j)=s j * meanTrace (f.tuple c j) := by
    have h := congrFun (congrArg Prod.snd ht) j
    change meanTrace (f.tuple c j)=meanTrace (f.tuple b j)/s j at h
    rw [h]
    field_simp [(hs j).ne']
  exact aligned_scalar _ (f.norm_irr _) _ _ L (normalized_intertwining _ _ (f.pd c) s hs L hlink htr)

end Release007.Harmonic
