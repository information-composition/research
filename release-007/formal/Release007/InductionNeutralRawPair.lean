import Release007.InductionNeutralConservation

/-! Exact neutral-pair transport for raw faithful blocks on arbitrary finite
flag dimensions, including rank zero. It can therefore be applied *after*
compression even if a component has no portion of a previously occupied
flag. No artificial positive letter, trace reweighting, or recovery axiom. -/
noncomputable section
namespace Release007.Induction.Quadratic
open Matrix Oblique
open scoped BigOperators MatrixOrder ComplexOrder
variable {C Z W V:Type*} {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
variable [Fintype Z] [Fintype W] [Fintype V]

def scaled {J:Type*} (s:J→C) (A:(c:C)→Operator (D c)) (p:J→ℝ) (x:J) := (p x:ℂ) • A (s x)

theorem ratio_raw_row {J:Type*} (s:J→C) (A B:(c:C)→Operator (D c)) (hb:∀c,(B c).PosDef)
    (p q:J→ℝ) (hq:∀x,0<q x) (x:J) :
    scaled s (fun c=>A c*(B c)⁻¹) (fun x=>p x/q x) x * scaled s B q x=scaled s A p x := by
  have e:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hb (s x)).isUnit)
  simp only [scaled,Matrix.mul_smul,Matrix.smul_mul,smul_smul,←Complex.ofReal_mul,Matrix.mul_assoc,e,Matrix.mul_one]
  congr 2; field_simp [(hq x).ne']

theorem ratio_raw_balanced {J:Type*} (s:J→C) (A B:(c:C)→Operator (D c)) (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef)
    (p q:J→ℝ) (hp:∀x,0<p x) (hq:∀x,0<q x) (x:J) :
    scaled s (fun c=>A c*(B c)⁻¹) (fun x=>p x/q x) x * scaled s B q x=
    scaled s B q x*(scaled s (fun c=>A c*(B c)⁻¹) (fun x=>p x/q x) x)ᴴ := by
  have ha':(scaled s A p x).IsHermitian:=((ha (s x)).smul (Complex.zero_lt_real.mpr (hp x))).isHermitian
  have hb':(scaled s B q x).IsHermitian:=((hb (s x)).smul (Complex.zero_lt_real.mpr (hq x))).isHermitian
  have h:=congrArg Matrix.conjTranspose (ratio_raw_row s A B hb p q hq x)
  rw [Matrix.conjTranspose_mul,ha'.eq,hb'.eq] at h
  exact (ratio_raw_row s A B hb p q hq x).trans h.symm

theorem ratio_raw_diagnostic {J:Type*} (s:J→C) (A B:(c:C)→Operator (D c)) (hb:∀c,(B c).PosDef)
    (p q:J→ℝ) (hp:∀x,0<p x) (hq:∀x,0<q x) (x:J) :
    (scaled s (fun c=>A c*(B c)⁻¹) (fun x=>p x/q x) x * scaled s B q x *
    (scaled s (fun c=>A c*(B c)⁻¹) (fun x=>p x/q x) x)ᴴ).trace.re=
      (Real.exp (logRatio p q x)*(A (s x)*(A (s x)*(B (s x))⁻¹)ᴴ).trace.re)*p x := by
  rw [ratio_raw_row s A B hb p q hq x]
  simp only [scaled,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    logRatio,Real.exp_log (div_pos (hp x) (hq x))]
  ring

def rawTest (s:Z→C) (t:W→C) (p q:Z→ℝ) (r u:W→ℝ) := ∀f:C→ℝ→ℝ,
  (∑z,f (s z) (logRatio p q z)*p z)=(∑w,f (t w) (logRatio r u w)*r w)

theorem raw_pair_neutral (s:Z→C) (t:W→C) (A B:(c:C)→Operator (D c)) (ha:∀c,(A c).PosDef) (hb:∀c,(B c).PosDef)
    (p q:Z→ℝ) (r u:W→ℝ) (hp:∀z,0<p z) (hq:∀z,0<q z) (hr:∀w,0<r w) (hu:∀w,0<u w)
    (K:KFamily (fun z=>D (s z)) (fun w=>D (t w)) V) (ht:tpFamily K)
    (hA:∀w,mapped K (scaled s A p) w=scaled t A r w) (hB:∀w,mapped K (scaled s B q) w=scaled t B u w)
    (hn:rawTest s t p q r u) (S:(c:C)→Resolution (D c) (A c*(B c)⁻¹)) :
    (∀z w k,(A (t w)*(B (t w))⁻¹)*K z w k=(Real.exp (logRatio p q z-logRatio r u w):ℂ) •
      (K z w k*(A (s z)*(B (s z))⁻¹))) ∧
      (∀z w k,Oblique.effect (S (t w))*K z w k=K z w k*Oblique.effect (S (s z))) := by
  let H:=fun c=>A c*(B c)⁻¹
  have hmap (w:W):mapped K (fun z=>scaled s H (fun z=>p z/q z) z*scaled s B q z) w=
      scaled t H (fun w=>r w/u w) w*scaled t B u w := by
    simp only [H,ratio_raw_row s A B hb p q hq,ratio_raw_row t A B hb r u hu,hA]
  have dia:=hn (fun c v=>Real.exp v*(A c*(H c)ᴴ).trace.re)
  have inter:=quadratic_equality_intertwines K ht (scaled s B q) (scaled s H (fun z=>p z/q z))
    (scaled t B u) (scaled t H (fun w=>r w/u w))
    (fun z=>(hb (s z)).smul (Complex.zero_lt_real.mpr (hq z))) (ratio_raw_balanced s A B ha hb p q hp hq)
    hB hmap (ratio_raw_balanced t A B ha hb r u hr hu)
    (by simpa only [H,ratio_raw_diagnostic s A B hb p q hp hq,ratio_raw_diagnostic t A B hb r u hr hu] using dia)
  have shift (z w k):H (t w)*K z w k=(Real.exp (logRatio p q z-logRatio r u w):ℂ) • (K z w k*H (s z)) := by
    have e:=inter z w k
    simp only [scaled,Matrix.smul_mul,Matrix.mul_smul] at e
    have hy:(r w/u w)≠0:=(div_pos (hr w) (hu w)).ne'
    have e':=congrArg (fun T=>(((r w/u w)⁻¹:ℝ):ℂ) • T) e
    simp only [smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ hy,Complex.ofReal_one,one_smul] at e'
    rw [Real.exp_sub,logRatio,logRatio,Real.exp_log (div_pos (hp z) (hq z)),Real.exp_log (div_pos (hr w) (hu w))]
    simpa only [div_eq_inv_mul] using e'
  refine ⟨shift,?_⟩
  let F:=fun c=>Oblique.effect (S c)
  have hf:=harmonic_effect K ht (fun z=>H (s z)) (fun w=>H (t w)) (fun z=>S (s z)) (fun w=>S (t w))
    (fun z w _=>logRatio p q z-logRatio r u w) shift
  have test:=hn (fun c _=>(F c*F c*A c).trace.re)
  apply local_harmonic_conserved K ht (fun z=>F (s z)) (scaled s A p) (fun w=>F (t w)) (scaled t A r)
    (fun z=>effect_hermitian (S (s z))) (fun w=>effect_hermitian (S (t w)))
    (fun z=>(ha (s z)).smul (Complex.zero_lt_real.mpr (hp z))) hf hA
  simpa only [scaled,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_comm] using test
end Release007.Induction.Quadratic
#print axioms Release007.Induction.Quadratic.raw_pair_neutral