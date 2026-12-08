import Release007.HarmonicPoolAdjoint
/-! # Orthogonal factor incidences and uniqueness of every nonzero raw metric transition -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J C:Type v}
abbrev PrefixPool.Key (P:PrefixPool J C) := (α:TupleType P.family.size P.family.normed) × Fin (P.family.size α.out)
def PrefixPool.key (P:PrefixPool J C) (t:P.Tag) (l:Fin (P.factorDim t)) : P.Key := ⟨t.1,l⟩

theorem PrefixPool.sliceAt_cross_tag (P:PrefixPool J C) (c:C) (t r:P.Tag)
    (k:Fin (P.factorDim t)) (l:Fin (P.factorDim r)) (hn:t≠r) :
    (P.sliceAt c t k)ᴴ*P.sliceAt c r l=0 := by
  classical
  ext a b
  have hne:a.val≠b.val := fun h => hn (a.property.symm.trans ((congrArg (P.atomTag c) h).trans b.property))
  have h : (P.frameAt c t a)ᴴ*P.frameAt c r b=0 := by
    calc
      _ = (P.unitAt c t a).mapᴴ*(((P.cover c).frame a.val)ᴴ*(P.cover c).frame b.val)*(P.unitAt c r b).map := by
        simp only [PrefixPool.frameAt,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [(P.cover c).orth a.val b.val hne,Matrix.mul_zero,Matrix.zero_mul]
  change ((P.frameAt c t a)ᴴ*P.frameAt c r b) k l=0
  rw [h];rfl

theorem PrefixPool.sliceAt_cross_factor (P:PrefixPool J C) (c:C) (t:P.Tag)
    (k l:Fin (P.factorDim t)) (hn:k≠l) : (P.sliceAt c t k)ᴴ*P.sliceAt c t l=0 := by
  classical
  ext a b
  change ((P.frameAt c t a)ᴴ*P.frameAt c t b) k l=0
  have h : (P.frameAt c t a)ᴴ*P.frameAt c t b=
      (P.unitAt c t a).mapᴴ*(((P.cover c).frame a.val)ᴴ*(P.cover c).frame b.val)*(P.unitAt c t b).map := by
    simp only [PrefixPool.frameAt,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [h]
  by_cases he:a=b
  · subst b;rw [(P.cover c).iso,Matrix.mul_one,(P.unitAt c t a).left_inv,Matrix.one_apply,if_neg hn]
  · rw [(P.cover c).orth _ _ (fun e => he (Subtype.ext e)),Matrix.mul_zero,Matrix.zero_mul];rfl

/-- Nonzero overlap forces the full raw scale profile AND the same individual
global factor basis label. This necessary condition is strong enough to prove
both per-source and per-target uniqueness of refined Kraus transitions. -/
theorem PrefixPool.nonzero_slice_key (P:PrefixPool J C) (c o:C) (t r:P.Tag)
    (l:Fin (P.factorDim t)) (k:Fin (P.factorDim r))
    (s:J→ℝ) (hs:∀j,0<s j) (Z:Matrix (Fin (P.dim o)) (Fin (P.dim c)) ℂ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel o j*Z))
    (hn:(P.sliceAt o r k)ᴴ*Z*P.sliceAt c t l≠0) :
    r=nextTag P s t ∧ P.key r k=P.key t l := by
  obtain ⟨L,hL⟩ := P.actual_factor_transport c o t s hs Z hZ
  have hg:(P.sliceAt o r k)ᴴ*P.sliceAt o (nextTag P s t) l≠0 := by
    intro he;apply hn
    rw [Matrix.mul_assoc,hL l,←Matrix.mul_assoc,he,Matrix.zero_mul]
  have htag:r=nextTag P s t := by
    by_contra he
    exact hg (P.sliceAt_cross_tag o r (nextTag P s t) k l he)
  refine ⟨htag,?_⟩
  subst r
  have hkl : k=l := by
    by_contra he
    exact hg (P.sliceAt_cross_factor _ _ _ _ he)
  subst k
  rfl

/-- The tag transport is injective in either direction (even on absent raw
groups). It does not merge two nonidentical scale vectors. -/
theorem PrefixPool.nextTag_inj (P:PrefixPool J C) (s:J→ℝ) (hs:∀j,0<s j) :
    Function.Injective (nextTag P s) := by
  rintro ⟨α,f⟩ ⟨β,g⟩ h
  apply Prod.ext
  · have he : (nextTag P s (α,f)).1=(nextTag P s (β,g)).1 := congrArg Prod.fst h
    exact he
  · funext j
    have h' := congrFun (congrArg Prod.snd h) j
    exact (div_left_inj' (hs j).ne').mp h'

end Release007.Harmonic
