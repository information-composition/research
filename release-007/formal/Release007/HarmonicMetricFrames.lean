import Release007.HarmonicBiorthogonal
import Release007.HarmonicNormalizedFlags
/-! # Actual globally aligned metric frames satisfy the required one-to-one physical routing -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J C:Type}

abbrev PrefixPool.Local (P:PrefixPool J C) (c:C) := (t:P.LocalTag c) × Fin (P.factorDim t.val)

theorem metric_resolution_term {D F:Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (B:Operator D) (hb:B.PosDef) (X:Matrix D F ℂ) (hx:Xᴴ*X=1) :
    metricIso B X * metricRead B X=root B*(X*Xᴴ)*(root B)⁻¹ := by
  have hn:=root_pd _ (metricN_pd B hb X hx)
  simp only [metricIso,metricRead,metricW,metricV,Matrix.conjTranspose_mul,(root_pd B hb).inv.isHermitian.eq,
    Matrix.mul_assoc, ←Matrix.mul_assoc (root (metricN B X))⁻¹ (root (metricN B X)),
    left_inv_of_pd _ hn,Matrix.one_mul]

def PrefixPool.metricFrames (P:PrefixPool J C) (c:C) (B:Operator (Fin (P.dim c))) (hb:B.PosDef) :
    SplitFrames (Fin (P.dim c)) where
  idx := P.Local c
  coord z := P.Multiplicity c z.1
  embed z := metricIso B (P.sliceFrame c z.1 z.2)
  read z := metricRead B (P.sliceFrame c z.1 z.2)
  iso z := metricIso_isometry B hb _ (P.slice_iso _ _ _)
  resolve := by
    simp only [PrefixPool.Local,Fintype.sum_sigma]
    simp_rw [metric_resolution_term B hb _ (P.slice_iso _ _ _)]
    simp only [←Matrix.sum_mul,←Matrix.mul_sum,P.slice_complete,Matrix.mul_one,right_inv_of_pd _ (root_pd _ hb)]

theorem PrefixPool.local_ext (P:PrefixPool J C) (c:C) (f g:P.Local c)
    (ht:f.1.val=g.1.val) (hk:P.key f.1.val f.2=P.key g.1.val g.2) : f=g := by
  rcases f with ⟨⟨t,ht'⟩,l⟩
  rcases g with ⟨⟨r,hr'⟩,k⟩
  change t=r at ht
  subst r
  have eq:l=k := eq_of_heq (Sigma.mk.inj hk).2
  subst k
  rfl

/-- The genuine coordinate map has this exact formula. In particular we use
the physical reading at the destination, never the adjoint of its generally
nonorthogonal range inclusion. -/
theorem PrefixPool.coef_formula (P:PrefixPool J C) (c o:C)
    (A:Operator (Fin (P.dim c))) (B:Operator (Fin (P.dim o))) (ha:A.PosDef) (hb:B.PosDef)
    (K:Matrix (Fin (P.dim o)) (Fin (P.dim c)) ℂ) (a:P.Local c) (b:P.Local o) :
    let X:=P.sliceFrame c a.1 a.2; let Y:=P.sliceFrame o b.1 b.2
    (P.metricFrames c A ha).coef (P.metricFrames o B hb) K a b =
      root (metricN B Y)*(Yᴴ*((root B)⁻¹*K*root A)*X)*(root (metricN A X))⁻¹ := by
  simp only [SplitFrames.coef,PrefixPool.metricFrames,metricRead,metricIso,metricV,metricW,
    Matrix.conjTranspose_mul,(root_pd _ hb).inv.isHermitian.eq,Matrix.mul_assoc]

theorem PrefixPool.coef_profile (P:PrefixPool J C) (c o:C)
    (A:Operator (Fin (P.dim c))) (B:Operator (Fin (P.dim o))) (ha:A.PosDef) (hb:B.PosDef)
    (K:Matrix (Fin (P.dim o)) (Fin (P.dim c)) ℂ) (s:J→ℝ) (hs:∀j,0<s j)
    (h:∀j,((root B)⁻¹*K*root A)*P.rel c j=(s j:ℂ) • (P.rel o j*((root B)⁻¹*K*root A)))
    (a:P.Local c) (b:P.Local o) (hn:(P.metricFrames c A ha).coef (P.metricFrames o B hb) K a b≠0) :
    b.1.val=nextTag P s a.1.val ∧ P.key b.1.val b.2=P.key a.1.val a.2 := by
  apply P.nonzero_slice_key _ _ _ _ _ _ s hs _ h
  intro he
  apply hn
  rw [P.coef_formula]
  change root _*((P.sliceAt o b.1.val b.2)ᴴ*((root B)⁻¹*K*root A)*P.sliceAt c a.1.val a.2)*_ = 0
  rw [he,Matrix.mul_zero,Matrix.zero_mul]

/-- This derives both directions of per-branch uniqueness from the actual
positive physical scale relation; no routing oracle is used. -/
theorem PrefixPool.physical_routing (P:PrefixPool J C) (c o:C)
    (A:Operator (Fin (P.dim c))) (B:Operator (Fin (P.dim o))) (ha:A.PosDef) (hb:B.PosDef)
    (K:Matrix (Fin (P.dim o)) (Fin (P.dim c)) ℂ) (s:J→ℝ) (hs:∀j,0<s j)
    (h:∀j,((root B)⁻¹*K*root A)*P.rel c j=(s j:ℂ) • (P.rel o j*((root B)⁻¹*K*root A))) :
    Routing (P.metricFrames c A ha) (P.metricFrames o B hb) K := by
  constructor
  · intro a b f h₁ h₂
    obtain ⟨e,q⟩:=P.coef_profile c o A B ha hb K s hs h a b h₁
    obtain ⟨e',q'⟩:=P.coef_profile c o A B ha hb K s hs h a f h₂
    exact P.local_ext o b f (e.trans e'.symm) (q.trans q'.symm)
  · intro b a f h₁ h₂
    obtain ⟨e,q⟩:=P.coef_profile c o A B ha hb K s hs h a b h₁
    obtain ⟨e',q'⟩:=P.coef_profile c o A B ha hb K s hs h f b h₂
    exact P.local_ext c a f (P.nextTag_inj s hs (e.symm.trans e')) (q.symm.trans q')

end Release007.Harmonic
