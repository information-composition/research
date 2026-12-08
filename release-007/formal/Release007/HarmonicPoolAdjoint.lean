import Release007.HarmonicPoolCharges
/-! # Paired forward and adjoint multiplicity transports, including missing tags -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J C : Type v}

noncomputable instance groupDecidableEq (P:PrefixPool J C) (c:C) (t:P.Tag) : DecidableEq (P.Group c t) := Classical.decEq _

theorem PrefixPool.sliceAt_iso (P : PrefixPool J C) (c:C) (t:P.Tag) (l:Fin (P.factorDim t)) :
    (P.sliceAt c t l)ᴴ*P.sliceAt c t l=1 := by
  classical
  apply factorSlice_isometry
  intro a b
  have h (a b:P.Group c t) :
      (P.frameAt c t a)ᴴ*P.frameAt c t b=
      (P.unitAt c t a).mapᴴ * (((P.cover c).frame a.val)ᴴ*(P.cover c).frame b.val) * (P.unitAt c t b).map := by
    simp only [PrefixPool.frameAt,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [h]
  by_cases he:a=b
  · subst b;rw [if_pos rfl,(P.cover c).iso,Matrix.mul_one,(P.unitAt c t a).left_inv]
  · rw [if_neg he,(P.cover c).orth _ _ (fun e => he (Subtype.ext e)),Matrix.mul_zero,Matrix.zero_mul]

theorem PrefixPool.adjoint_scales (P : PrefixPool J C) (c k:C) (s:J→ℝ) (hs:∀j,0<s j)
    (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z)) :
    ∀j,Zᴴ*P.rel k j=((s j)⁻¹:ℂ) • (P.rel c j*Zᴴ) := by
  intro j
  have h := congrArg Matrix.conjTranspose (hZ j)
  simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.conjTranspose_mul,(P.faithful c j).isHermitian.eq,(P.faithful k j).isHermitian.eq] at h
  rw [h,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hs j).ne'),one_smul]

/-- Both group indices have the same reference kind, hence exactly the same
basis-vector labels, without a dependent cast of their multiplicity spaces. -/
theorem PrefixPool.factor_transport_between (P : PrefixPool J C) (c k:C)
    (α:TupleType P.family.size P.family.normed) (ρ τ:J→ℝ)
    (s:J→ℝ) (hs:∀j,0<s j) (hτ:∀j,τ j=ρ j/s j)
    (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z)) :
    ∃L:Matrix (P.Group k (α,τ)) (P.Group c (α,ρ)) ℂ,
      ∀l:Fin (P.family.size α.out),Z*P.sliceAt c (α,ρ) l=P.sliceAt k (α,τ) l*L := by
  have h : τ=fun j => ρ j/s j := funext hτ
  subst τ
  exact P.actual_factor_transport c k (α,ρ) s hs Z hZ

/-- The same matrix that lifts a rectangular map on all slices lifts its
adjoint in the reverse direction. This includes the case when a tag does
not occur at the physical endpoint: its whole slice has dimension zero. -/
theorem PrefixPool.two_sided_transport (P : PrefixPool J C) (c k:C)
    (α:TupleType P.family.size P.family.normed) (ρ τ:J→ℝ)
    (s:J→ℝ) (hs:∀j,0<s j) (hτ:∀j,τ j=ρ j/s j)
    (Z:Matrix (Fin (P.dim k)) (Fin (P.dim c)) ℂ)
    (hZ:∀j,Z*P.rel c j=(s j:ℂ) • (P.rel k j*Z)) :
    ∃L:Matrix (P.Group k (α,τ)) (P.Group c (α,ρ)) ℂ,
      ∀l:Fin (P.family.size α.out),
      Z*P.sliceAt c (α,ρ) l=P.sliceAt k (α,τ) l*L ∧
      Zᴴ*P.sliceAt k (α,τ) l=P.sliceAt c (α,ρ) l*Lᴴ := by
  classical
  obtain ⟨L,hL⟩ := P.factor_transport_between c k α ρ τ s hs hτ Z hZ
  have hρ (j) : ρ j=τ j/(s j)⁻¹ := by rw [hτ j];field_simp [(hs j).ne']
  have hB (j) : Zᴴ*P.rel k j=(((s j)⁻¹:ℝ):ℂ) • (P.rel c j*Zᴴ) := by
    simpa only [Complex.ofReal_inv] using P.adjoint_scales c k s hs Z hZ j
  obtain ⟨R,hR⟩ := P.factor_transport_between k c α τ ρ (fun j => (s j)⁻¹) (fun j => inv_pos.mpr (hs j)) hρ Zᴴ hB
  let l:Fin (P.family.size α.out) := ⟨0,P.family.positive _⟩
  let X := P.sliceAt c (α,ρ) l
  let Y := P.sliceAt k (α,τ) l
  have hx:Xᴴ*X=1 := P.sliceAt_iso _ _ _
  have hy:Yᴴ*Y=1 := P.sliceAt_iso _ _ _
  have hl:Z*X=Y*L := hL l
  have hr:Zᴴ*Y=X*R := hR l
  have e:R=Lᴴ := calc
    R = Xᴴ*(Zᴴ*Y) := by rw [hr,←Matrix.mul_assoc,hx,Matrix.one_mul]
    _ = (Z*X)ᴴ*Y := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = Lᴴ := by rw [hl,Matrix.conjTranspose_mul,Matrix.mul_assoc,hy,Matrix.mul_one]
  exact ⟨L,fun i => ⟨hL i,e ▸ hR i⟩⟩

end Release007.Harmonic

