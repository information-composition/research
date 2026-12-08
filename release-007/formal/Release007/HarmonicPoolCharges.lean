import Release007.HarmonicPoolTransport
/-! # Compute each metric denominator and its log charge on the actual, globally aligned flags -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J C : Type v}

lemma RawFamily.raw_eq_scale {F : Type*} (f : RawFamily J F) (b:F) (j:J) :
    f.tuple b j=(f.scale b j:ℂ) • f.normed b j := by
  change _=(f.scale b j : ℂ) • ((f.scale b j:ℂ)⁻¹ • f.tuple b j)
  rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (f.scale_pos b j).ne'),one_smul]

lemma RawFamily.normed_pd {F : Type*} (f : RawFamily J F) (b:F) (j:J) : (f.normed b j).PosDef := by
  apply (f.pd b j).smul
  simpa only [←Complex.ofReal_inv,Complex.zero_lt_real] using inv_pos.mpr (f.scale_pos b j)

theorem PrefixPool.charge_scale_pos (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (j:J) : 0<t.val.2 j := by
  obtain ⟨b,hb⟩ := t.property
  have e := congrFun (congrArg Prod.snd hb) j
  exact e ▸ P.family.scale_pos ⟨c,b⟩ j

/-- Unitary alignment preserves the whole tuple on the common reference
factor; the remaining scalar is the stated raw trace scale of this tag. -/
theorem PrefixPool.aligned_relation (P : PrefixPool J C) (c:C) (t:P.LocalTag c)
    (b:P.Multiplicity c t) (j:J) :
    P.rel c j*P.alignedFrame c t b=(t.val.2 j:ℂ) •
      (P.alignedFrame c t b*P.family.normed t.val.1.out j) := by
  let A := P.family.tuple ⟨c,b.val⟩ j
  let U := P.unitAt c t.val b
  let V := (P.cover c).frame b.val
  have h₁ : P.rel c j*V=V*A := (P.cover c).intertwine j b.val
  have hμ : P.family.scale ⟨c,b.val⟩ j=t.val.2 j := congrFun (congrArg Prod.snd b.property) j
  have h₂ : A*U.map=(t.val.2 j:ℂ) • (U.map*P.family.normed t.val.1.out j) := by
    change P.family.tuple _ j*U.map=_
    rw [P.family.raw_eq_scale,hμ,Matrix.smul_mul,U.conjugates,Matrix.mul_assoc,U.left_inv,Matrix.mul_one]
  change P.rel c j*(V*U.map)=(t.val.2 j:ℂ) • ((V*U.map)*_)
  rw [←Matrix.mul_assoc,h₁,Matrix.mul_assoc,h₂,Matrix.mul_smul,Matrix.mul_assoc]

theorem rectangular_inverse_link {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (A:Operator D) (B:Operator E) (ha:A.PosDef) (hb:B.PosDef) (U:Matrix D E ℂ) (m:ℂ) (hm:m≠0)
    (h : A*U=m • (U*B)) : A⁻¹*U=m⁻¹ • (U*B⁻¹) := by
  have q := congrArg (fun X : Matrix D E ℂ => A⁻¹*X*B⁻¹) h
  change A⁻¹*(A*U)*B⁻¹=A⁻¹*(m • (U*B))*B⁻¹ at q
  rw [←Matrix.mul_assoc A⁻¹ A,left_inv_of_pd _ ha,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc A⁻¹ _ B⁻¹,Matrix.mul_assoc U B B⁻¹,right_inv_of_pd _ hb,Matrix.mul_one] at q
  rw [q,smul_smul,inv_mul_cancel₀ hm,one_smul]

abbrev PrefixPool.repInverse (P : PrefixPool J C) (t:P.Tag) (j:J) := (P.family.normed t.1.out j)⁻¹
def PrefixPool.basisWeight (P : PrefixPool J C) (t:P.Tag) (l:Fin (P.factorDim t)) (j:J) : ℝ :=
  (P.repInverse t j l l).re
def PrefixPool.charge (P : PrefixPool J C) (t:P.Tag) (l:Fin (P.factorDim t)) (j:J) :=
  P.basisWeight t l j/t.2 j

lemma PrefixPool.weight_pos (P : PrefixPool J C) (t:P.Tag) (l:Fin (P.factorDim t)) (j:J) :
    0<P.basisWeight t l j := (Complex.pos_iff.mp ((P.family.normed_pd _ j).inv.diag_pos (i:=l))).1

lemma PrefixPool.charge_pos (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (l:Fin (P.factorDim t.val)) (j:J) :
    0<P.charge t.val l j := div_pos (P.weight_pos _ l j) (P.charge_scale_pos c t j)

/-- Eq. (25) without a scalar-compression hypothesis. The relative,
grouping, representative and multiplicity slices are the actual ones. -/
theorem PrefixPool.inverse_compression (P : PrefixPool J C) (c:C) (t:P.LocalTag c)
    (l:Fin (P.factorDim t.val)) (j:J) :
    (P.sliceFrame c t l)ᴴ*(P.rel c j)⁻¹*P.sliceFrame c t l =
      (P.charge t.val l j:ℂ) • (1:Operator (P.Multiplicity c t)) := by
  classical
  let A := P.repInverse t.val j
  let m : ℂ := t.val.2 j
  have hn : m≠0 := Complex.ofReal_ne_zero.mpr (P.charge_scale_pos c t j).ne'
  have hk (a b:P.Multiplicity c t) : (P.alignedFrame c t a)ᴴ*(P.rel c j)⁻¹*P.alignedFrame c t b=
      if a=b then m⁻¹ • A else 0 := by
    rw [Matrix.mul_assoc,rectangular_inverse_link _ _ (P.faithful c j) (P.family.normed_pd _ j)
      _ m hn (P.aligned_relation c t b j),Matrix.mul_smul,←Matrix.mul_assoc]
    by_cases he:a=b
    · subst b; rw [if_pos rfl,P.aligned_iso,Matrix.one_mul]
    · rw [if_neg he,P.aligned_orth _ _ _ _ he,Matrix.zero_mul,smul_zero]
  have hc := factorSlice_scalar (P.alignedFrame c t) (P.rel c j)⁻¹ (m⁻¹ • A) hk l
  have hpos : 0<A l l := (P.family.normed_pd _ j).inv.diag_pos
  have hreal : A l l=((P.basisWeight t.val l j:ℝ):ℂ) := Complex.eq_re_of_ofReal_le hpos.le
  simpa only [PrefixPool.sliceFrame,Matrix.smul_apply,smul_eq_mul,hreal,PrefixPool.charge,
    Complex.ofReal_div,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,mul_comm,m] using hc

/-- The metric denominator state for a genuine flag from a genuine graded
problem is the computed positive weight times its anchor, with no
commutativity or simultaneous diagonalization assumption. -/
theorem computed_metric_denominator {J I G : Type} (H:Graded.Flags I G) (anchor:I) (den:J→I)
    (c:Fin H.count) (t:(poolOfFlags H anchor den).LocalTag c)
    (l:Fin ((poolOfFlags H anchor den).factorDim t.val)) (j:J) :
    let P := poolOfFlags H anchor den
    metricState (H.block anchor c) (P.sliceFrame c t l) (H.block (den j) c)=
      (P.charge t.val l j:ℂ) • metricState (H.block anchor c) (P.sliceFrame c t l) (H.block anchor c) :=
  metric_charged_state _ _ (H.faithful _ c) (H.faithful _ c) _ ((poolOfFlags H anchor den).slice_iso c t l)
    _ ((poolOfFlags H anchor den).inverse_compression c t l j)

end Release007.Harmonic

