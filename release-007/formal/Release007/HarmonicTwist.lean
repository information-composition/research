import Release007.HarmonicMetric
/-! # Similarity to Hermitian relatives and exact metric denominator weights -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Harmonic
variable {D E F : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def hermitianRelative (B A : Operator D) : Operator D := root B * A⁻¹ * root B

theorem hermitianRelative_pd (B A : Operator D) (hb : B.PosDef) (ha : A.PosDef) :
    (hermitianRelative B A).PosDef := by
  have h := root_pd _ hb
  simpa only [hermitianRelative,h.isHermitian.eq] using
    ha.inv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit h.isUnit)

theorem hermitianRelative_inv (B A : Operator D) (ha : A.PosDef) :
    (hermitianRelative B A)⁻¹ = (root B)⁻¹*A*(root B)⁻¹ := by
  haveI : Invertible A := ha.isUnit.invertible
  simp only [hermitianRelative,Matrix.mul_inv_rev,Matrix.inv_inv_of_invertible,Matrix.mul_assoc]

theorem relative_similarity (B A : Operator D) (hb : B.PosDef) :
    hermitianRelative B A * root B = root B * (A⁻¹ * B) := by
  simp only [hermitianRelative,Matrix.mul_assoc,root_sq B hb]

theorem relative_similarity_inv (B A : Operator D) (hb : B.PosDef) :
    (root B)⁻¹ * hermitianRelative B A = (A⁻¹*B) * (root B)⁻¹ := by
  have h := root_pd B hb
  calc
    _ = A⁻¹*root B := by
      simp only [hermitianRelative,←Matrix.mul_assoc,left_inv_of_pd _ h,Matrix.one_mul]
    _ = _ := by
      nth_rw 2 [←root_sq B hb]
      simp only [Matrix.mul_assoc,right_inv_of_pd _ h,Matrix.mul_one]

/-- Similarity transports a genuine physical ratio to the exact same
positive scaling between two selfadjoint relative matrices. -/
theorem twist_intertwiner (B A : Operator D) (C T : Operator E) (hb : B.PosDef) (hc : C.PosDef)
    (L : Matrix D E ℂ) (s : ℂ) (h : L*(T⁻¹*C)=s • ((A⁻¹*B)*L)) :
    (root B*L*(root C)⁻¹) * hermitianRelative C T = s • (hermitianRelative B A * (root B*L*(root C)⁻¹)) := by
  calc
    _ = (root B * (L*(T⁻¹*C))) * (root C)⁻¹ := by
      simp only [Matrix.mul_assoc,relative_similarity_inv C T hc]
    _ = s • (root B * ((A⁻¹*B)*L) * (root C)⁻¹) := by rw [h,Matrix.mul_smul,Matrix.smul_mul]
    _ = _ := by
      rw [←Matrix.mul_assoc (root B) (A⁻¹*B),←relative_similarity B A hb]
      simp only [Matrix.mul_assoc]

/-- The raw compressed denominator equals the selected compression of the
inverse Hermitian relative, without any commutativity assumption. -/
theorem metric_denominator (B A : Operator D) (hb : B.PosDef) (ha : A.PosDef) (X : Matrix D F ℂ) :
    (metricV B X)ᴴ*A*metricV B X=Xᴴ*(hermitianRelative B A)⁻¹*X := by
  simp only [metricV,Matrix.conjTranspose_mul,(root_pd _ hb).inv.isHermitian.eq,
    hermitianRelative_inv B A ha,Matrix.mul_assoc]

/-- A raw multiplicity block whose inverse relative is scalar after selecting
one factor vector gives the corresponding scalar times the actual anchor
state in metric coordinates, Eq. (25). -/
theorem metric_charged_state (B A : Operator D) (hb : B.PosDef) (ha : A.PosDef) (X : Matrix D F ℂ)
    (hx : Xᴴ*X=1) (κ : ℝ) (ht : Xᴴ*(hermitianRelative B A)⁻¹*X=(κ:ℂ) • (1:Operator F)) :
    metricState B X A = (κ:ℂ) • metricState B X B := by
  rw [metric_anchor B hb X hx,metricState,metric_denominator B A hb ha X,ht,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,root_sq _ (metricN_pd B hb X hx)]

/-- A common positive basis weight and the forced trace ratio give the
conserved logarithmic grade (26), with all four physical scalars explicit. -/
theorem physical_log_grade (pi pb qi qb μi μo b : ℝ)
    (hp : 0<pi) (hpb : 0<pb) (hq : 0<qi) (hqb : 0<qb)
    (hmu : 0<μi) (hb : 0<b) (he : μo = ((qi/qb)/(pi/pb))*μi) :
    Real.log (pi/pb) + Real.log (b/μi) = Real.log (qi/qb) + Real.log (b/μo) := by
  have hmo : 0<μo := he ▸ mul_pos (div_pos (div_pos hq hqb) (div_pos hp hpb)) hmu
  rw [← Real.log_mul (div_pos hp hpb).ne' (div_pos hb hmu).ne',←Real.log_mul (div_pos hq hqb).ne' (div_pos hb hmo).ne',he]
  congr 1
  field_simp [hp.ne',hpb.ne',hq.ne',hqb.ne',hmu.ne']

end Release007.Harmonic
