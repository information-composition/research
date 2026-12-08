import Release007.HarmonicPoolResolution
/-! # Actual multiplicity transport (I_factor ⊗ D) for every globally chosen factor slice -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J C : Type v}

abbrev PrefixPool.Group (P : PrefixPool J C) (c:C) (t:P.Tag) := {a : (P.cover c).idx // P.atomTag c a=t}
noncomputable instance groupFintype (P : PrefixPool J C) (c:C) (t:P.Tag) : Fintype (P.Group c t) := Fintype.ofFinite _

/-- Defined even for groups absent in this prefix (then the multiplicity
space has zero coordinates). This avoids creating fictitious positive flags. -/
abbrev PrefixPool.unitAt (P : PrefixPool J C) (c:C) (t:P.Tag) (a:P.Group c t) :=
  alignTo P.family.size P.family.normed t.1 ⟨c,a.val⟩ (congrArg Prod.fst a.property)
def PrefixPool.frameAt (P : PrefixPool J C) (c:C) (t:P.Tag) (a:P.Group c t) : Matrix (Fin (P.dim c)) (Fin (P.factorDim t)) ℂ :=
  (P.cover c).frame a.val*(P.unitAt c t a).map
def PrefixPool.sliceAt (P : PrefixPool J C) (c:C) (t:P.Tag) (l:Fin (P.factorDim t)) :
    Matrix (Fin (P.dim c)) (P.Group c t) ℂ := factorSlice (P.frameAt c t) l

def PrefixPool.atomBlock (P : PrefixPool J C) (c:C) (a:(P.cover c).idx) : RawBlock (P.dim c) (P.rel c) where
  size := (P.cover c).dim a
  positive := (P.cover c).dim_pos a
  frame := (P.cover c).frame a
  isometry := (P.cover c).iso a
  invariant j := (P.cover c).intertwine j a
  irreducible := (P.cover c).irred a

def PrefixPool.entry (P : PrefixPool J C) (c k:C) (a:(P.cover c).idx) (b:(P.cover k).idx) (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ) :
    Matrix (Fin (P.family.size ⟨k,b⟩)) (Fin (P.family.size ⟨c,a⟩)) ℂ := ((P.cover k).frame b)ᴴ*Z*((P.cover c).frame a)

theorem PrefixPool.entry_intertwines (P : PrefixPool J C) (c k:C)
    (a:(P.cover c).idx) (b:(P.cover k).idx) (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ) (s:J→ℝ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z)) (j:J) :
    P.entry c k a b Z * P.family.tuple ⟨c,a⟩ j =
      (s j:ℂ) • (P.family.tuple ⟨k,b⟩ j*P.entry c k a b Z) :=
  block_intertwines (P.atomBlock c a) (P.atomBlock k b) (P.faithful k) Z s hZ j

def nextTag (P : PrefixPool J C) (s:J→ℝ) (t:P.Tag) : P.Tag := (t.1,fun j => t.2 j/s j)

theorem PrefixPool.entry_zero_off_tag (P : PrefixPool J C) (c k:C) (t:P.Tag) (a:P.Group c t) (b:(P.cover k).idx)
    (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ) (s:J→ℝ) (hs:∀j,0<s j)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z)) (hbad : P.atomTag k b ≠ nextTag P s t) :
    P.entry c k a.val b Z=0 := by
  by_contra hn
  have h := P.family.nonzero_tag ⟨c,a.val⟩ ⟨k,b⟩ _ s hs (P.entry_intertwines _ _ _ _ Z s hZ) hn
  apply hbad
  change P.family.tag ⟨k,b⟩=_
  exact h.trans (congrArg (nextTag P s) a.property)

theorem PrefixPool.aligned_entries_scalar (P : PrefixPool J C) (c k:C) (t:P.Tag)
    (s:J→ℝ) (hs:∀j,0<s j) (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z))
    (a:P.Group c t) (b:P.Group k (nextTag P s t)) :
    ∃z:ℂ,(P.unitAt k (nextTag P s t) b).mapᴴ*P.entry c k a.val b.val Z*(P.unitAt c t a).map =
      z • (1:Operator (Fin (P.factorDim t))) :=
  P.family.aligned_entry t.1 ⟨c,a.val⟩ ⟨k,b.val⟩ (congrArg Prod.fst a.property) (congrArg Prod.fst b.property) _ s hs
    (P.entry_intertwines _ _ _ _ Z s hZ)

/-- After simultaneously choosing all raw representatives, the original
rectangular intertwiner maps each selected multiplicity slice to exactly its
corresponding destination slice, via one common matrix for every factor label.
If the destination tag does not exist, that matrix has zero rows. -/
theorem PrefixPool.actual_factor_transport (P : PrefixPool J C) (c k:C) (t:P.Tag)
    (s:J→ℝ) (hs:∀j,0<s j) (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z)) :
    ∃L : Matrix (P.Group k (nextTag P s t)) (P.Group c t) ℂ,
      ∀l:Fin (P.factorDim t),Z*P.sliceAt c t l=P.sliceAt k (nextTag P s t) l*L := by
  classical
  let T := nextTag P s t
  have he (b:P.Group k T) (a:P.Group c t) := P.aligned_entries_scalar c k t s hs Z hZ a b
  choose L hL using he
  refine ⟨L,?_⟩
  have inside (a:P.Group c t) (b:P.Group k T) :
      (P.cover k).frame b.val * (P.entry c k a.val b.val Z*(P.unitAt c t a).map) =
      L b a • P.frameAt k T b := by
    let U := (P.unitAt k T b).map
    have hU : U*Uᴴ=1 := (P.unitAt k T b).right_inv
    have step := congrArg (fun X => U*X) (hL b a)
    change U*(Uᴴ*P.entry c k a.val b.val Z*(P.unitAt c t a).map)=U*(L b a • 1) at step
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc U Uᴴ,hU,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at step
    rw [step,Matrix.mul_smul]
    rfl
  have expand (a:P.Group c t) : Z * P.frameAt c t a = ∑b:P.Group k T,L b a • P.frameAt k T b := by
    let term := fun b => (P.cover k).frame b*(P.entry c k a.val b Z*(P.unitAt c t a).map)
    have hall : Z*P.frameAt c t a=∑b,term b := by
      calc
        _ = (∑b,(P.cover k).frame b*((P.cover k).frame b)ᴴ)*(Z*P.frameAt c t a) := by rw [(P.cover k).resolve,Matrix.one_mul]
        _ = _ := by rw [Matrix.sum_mul];apply Finset.sum_congr rfl;intro b _;simp only [term,PrefixPool.frameAt,PrefixPool.entry,Matrix.mul_assoc]
    rw [hall]
    have ht : ∑b,term b = ∑b:P.Group k T,term b.val := by
      let q := fun b => P.atomTag k b=T
      have z : ∑b:{b // ¬q b},term b.val=0 := Finset.sum_eq_zero (fun b _ => by
        simp only [term,P.entry_zero_off_tag c k t a b.val Z s hs hZ b.property,Matrix.zero_mul,Matrix.mul_zero])
      have h := Fintype.sum_subtype_add_sum_subtype q term
      rw [z,add_zero] at h
      rw [Subsingleton.elim (groupFintype P k T) (Subtype.fintype q)]
      exact h.symm
    rw [ht]
    exact Finset.sum_congr rfl (fun b _ => inside a b)
  intro l
  ext e a
  have eq := congrFun (congrFun (expand a) e) l
  simpa only [PrefixPool.sliceAt,factorSlice,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using eq

end Release007.Harmonic
