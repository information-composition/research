import Release007.HarmonicGluingResidual
import Release007.HarmonicGluingFactor
/-! # Common normalized Bernstein denominator and true corrected positive bulk on every physical flag
Given raw numerator rows with the pre-normalized denominator mass (as delivered by
the Bernstein theorem), tensor the carrier with them and divide both numerator and
denominator by the same row masses. All identities refer to actual finite labels. -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C F:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype F] [Nonempty F]
def recipMass (S:Table I F) (i:I):ℝ:=(mass S i)⁻¹
theorem recip_pos (S:Table I F) (hs:Positive S) (i:I):0<recipMass S i:=
  inv_pos.mpr (Finset.sum_pos (fun f _=>hs i f) Finset.univ_nonempty)
def commonSpectator (S:Table I F):Table I F:=scale (recipMass S) S
theorem common_pos (S:Table I F) (hs:Positive S):Positive (commonSpectator S):=pos_scale _ _ (recip_pos S hs) hs
theorem common_norm (S:Table I F) (hs:Positive S):Normalized (commonSpectator S):=by
  intro i;change mass (scale (recipMass S) S) i=1
  rw [mass_scale];exact inv_mul_cancel₀ (ne_of_gt (Finset.sum_pos (fun f _=>hs i f) Finset.univ_nonempty))

def correctedBulk (B N:RawFlagTable I C) (S:Table I F) (hs:Positive S):RawFlagTable I C where
  label c:=B.label c×N.label c
  row c:=product (B.row c) (scale (recipMass S) (N.row c))
  pos c i x:=mul_pos (B.pos _ _ _) (pos_scale _ _ (recip_pos S hs) (N.pos c) i x.2)

theorem correctedBulk_mass (B N:RawFlagTable I C) (S:Table I F) (hs:Positive S)
    (hN:∀c i,mass (N.row c) i=mass S i) (c:C) (i:I):
    mass ((correctedBulk B N S hs).row c) i=mass (B.row c) i:=by
  change mass (product (B.row c) (scale (recipMass S) (N.row c))) i=_
  rw [StrictRaw.mass_product,mass_scale,hN]
  have h:=common_norm S hs i
  change mass (scale (recipMass S) S) i=1 at h
  rw [mass_scale] at h;rw [h,mul_one]

theorem correctedBulk_ratio (B N:RawFlagTable I C) (S:Table I F) (hs:Positive S) (c:C) (α:I→ℝ):
    Analytic.moment ((correctedBulk B N S hs).row c) α / Analytic.moment (commonSpectator S) α=
    Analytic.moment (B.row c) α*(Analytic.moment (N.row c) α/Analytic.moment S α):=by
  change Analytic.moment (product (B.row c) (scale (recipMass S) (N.row c))) α /
    Analytic.moment (scale (recipMass S) S) α=_
  rw [moment_product _ _ (B.pos c) (pos_scale _ _ (recip_pos S hs) (N.pos c)),
      moment_scale _ _ (recip_pos S hs) (N.pos c),moment_scale _ _ (recip_pos S hs) hs]
  field_simp [(Analytic.moment_pos S α).ne',(Real.exp_pos _).ne']
  
/-- Crude carrier: a single faithful label stores the entire per-flag row budget. -/
def single (h:Table I C) (hp:Positive h):RawFlagTable I C where
  label _:=Unit
  row c i _:=h i c
  pos c i _:=hp i c
theorem single_mass (h:Table I C) (hp:Positive h) (c:C) (i:I):
    mass ((single h hp).row c) i=h i c:=by simp [mass,single]
theorem single_moment (h:Table I C) (hp:Positive h) (c:C) (α:I→ℝ):
    Analytic.moment ((single h hp).row c) α=Real.exp (score α h c):=by simp [Analytic.moment,score,single]

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.correctedBulk_ratio
