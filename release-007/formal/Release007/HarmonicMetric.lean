import Release007.HarmonicScaledSchur
import Release007.InductionFrames
/-! # The actual dual-coordinate metric flags of §5.4, not a projective measurement -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Harmonic
variable {D F E G : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

abbrev root (A : Operator D) : Operator D := CFC.sqrt A

lemma root_pd (A : Operator D) (ha : A.PosDef) : (root A).PosDef := ha.isStrictlyPositive.sqrt.posDef

lemma root_sq (A : Operator D) (ha : A.PosDef) : root A*root A=A := by
  simpa only [sq] using (CFC.sq_sqrt A (ha:=ha.posSemidef.nonneg))

lemma left_inv_of_pd (A : Operator D) (ha : A.PosDef) : A⁻¹*A=1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

lemma right_inv_of_pd (A : Operator D) (ha : A.PosDef) : A*A⁻¹=1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit)

def metricV (B : Operator D) (E : Matrix D F ℂ) : Matrix D F ℂ := (root B)⁻¹ * E
def metricW (B : Operator D) (E : Matrix D F ℂ) : Matrix D F ℂ := root B * E
def metricN (B : Operator D) (E : Matrix D F ℂ) : Operator F := (metricW B E)ᴴ * metricW B E
def metricIso (B : Operator D) (E : Matrix D F ℂ) : Matrix D F ℂ := metricW B E * (root (metricN B E))⁻¹
def metricState (B : Operator D) (E : Matrix D F ℂ) (H : Operator D) : Operator F :=
  root (metricN B E) * ((metricV B E)ᴴ * H * metricV B E) * root (metricN B E)

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
theorem metric_dual (B : Operator D) (hb : B.PosDef) (E : Matrix D F ℂ) (E' : Matrix D G ℂ) :
    (metricV B E)ᴴ * metricW B E' = Eᴴ*E' := by
  have h := root_pd B hb
  simp only [metricV,metricW,Matrix.conjTranspose_mul,h.inv.isHermitian.eq]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (root B)⁻¹ (root B),left_inv_of_pd _ h,Matrix.one_mul]

theorem metricN_pd (B : Operator D) (hb : B.PosDef) (E : Matrix D F ℂ) (he : Eᴴ*E=1) :
    (metricN B E).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y h
  apply Release007.Induction.isoFrame_injective he
  apply Matrix.mulVec_injective_of_isUnit (root_pd B hb).isUnit
  simpa only [metricW,Matrix.mulVec_mulVec] using h

theorem metricIso_isometry (B : Operator D) (hb : B.PosDef) (E : Matrix D F ℂ) (he : Eᴴ*E=1) :
    (metricIso B E)ᴴ * metricIso B E=1 := by
  have h := root_pd _ (metricN_pd B hb E he)
  calc
    _ = (root (metricN B E))⁻¹ * metricN B E * (root (metricN B E))⁻¹ := by
      rw [metricIso,Matrix.conjTranspose_mul,h.inv.isHermitian.eq]
      simp only [metricN,Matrix.mul_assoc]
    _ = 1 := by
      nth_rw 2 [← root_sq _ (metricN_pd B hb E he)]
      rw [← Matrix.mul_assoc _ (root (metricN B E)),left_inv_of_pd _ h,Matrix.one_mul,right_inv_of_pd _ h]

theorem metricV_inj (B : Operator D) (hb : B.PosDef) (E : Matrix D F ℂ) (he : Eᴴ*E=1) :
    Function.Injective (metricV B E).mulVec := by
  intro x y h
  apply Release007.Induction.isoFrame_injective he
  apply Matrix.mulVec_injective_of_isUnit (root_pd B hb).inv.isUnit
  simpa only [metricV,Matrix.mulVec_mulVec] using h

theorem metricState_pd (B : Operator D) (hb : B.PosDef) (E : Matrix D F ℂ) (he : Eᴴ*E=1)
    (H : Operator D) (hH : H.PosDef) : (metricState B E H).PosDef := by
  have hN := root_pd _ (metricN_pd B hb E he)
  have hV := hH.conjTranspose_mul_mul_same (metricV_inj B hb E he)
  simpa only [metricState,hN.isHermitian.eq] using
    hV.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hN.isUnit)

theorem metric_anchor (B : Operator D) (hb : B.PosDef) (E : Matrix D F ℂ) (he : Eᴴ*E=1) :
    metricState B E B = metricN B E := by
  have h := root_pd _ hb
  have hG : B * metricV B E = metricW B E := by
    calc
      _ = (root B * root B) * ((root B)⁻¹ * E) := congrArg (fun C => C * ((root B)⁻¹*E)) (root_sq B hb).symm
      _ = _ := by simp only [Matrix.mul_assoc,←Matrix.mul_assoc (root B) (root B)⁻¹,right_inv_of_pd _ h,Matrix.one_mul,metricW]
  unfold metricState
  rw [Matrix.mul_assoc (metricV B E)ᴴ B, hG,metric_dual B hb E E,he,Matrix.mul_one,root_sq _ (metricN_pd B hb E he)]

/-- The aggregate anchor is preserved by all the metric flags, even though
their dual ranges need not be mutually orthogonal in physical coordinates. -/
theorem metric_trace_complete {I : Type*} [Fintype I] {F : I → Type*} [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]
    (B : Operator D) (hb : B.PosDef) (E : (i:I) → Matrix D (F i) ℂ)
    (he : ∀ i,(E i)ᴴ*E i=1) (hpart : ∑ i,E i*(E i)ᴴ=1) :
    ∑ i,(metricState B (E i) B).trace = B.trace := by
  simp_rw [metric_anchor B hb _ (he _)]
  have q (i) : (metricN B (E i)).trace = (E i*(E i)ᴴ*B).trace := by
    unfold metricN metricW
    simp only [Matrix.conjTranspose_mul,(root_pd _ hb).isHermitian.eq]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (root B) (root B),root_sq B hb,← Matrix.mul_assoc,Matrix.trace_mul_cycle (E i)ᴴ B (E i)]
  simp_rw [q]
  rw [←Matrix.trace_sum,←Matrix.sum_mul,hpart,Matrix.one_mul]
end Release007.Harmonic
