import Release007.InductionRelativeSpectral

/-! Compatible spectral presentations of scalar multiples, needed to identify
actual product-sector measures as convolutions without selecting compatible
eigenvectors from a black-box spectral algorithm. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

theorem diag_scale (v:D→ℝ) (p:ℝ) : diag (fun i=>p*v i)=p • diag v := by
  ext i j;by_cases h:i=j <;> simp [diag,Matrix.diagonal_apply,h]

theorem diag_offset (v:D→ℝ) (p:ℝ) : diag (fun i=>p+v i)=p • (1:Operator D)+diag v := by
  ext i j;by_cases h:i=j <;> simp [diag,Matrix.diagonal_apply,Matrix.one_apply,h]

def scaled (a:Spec A) (ha:A.PosDef) (p:ℝ) (hp:0<p):Spec (p • A) where
  val i:=p*a.val i
  pos i:=mul_pos hp (a.pos i)
  U:=a.U
  leftU:=a.leftU
  rightU:=a.rightU
  dec:=by rw [diag_scale,Matrix.mul_smul,Matrix.smul_mul,←a.dec]
  logdec:=by
    rw [CFC.log_smul' A hp ha.isStrictlyPositive,Algebra.algebraMap_eq_smul_one]
    simp only [Real.log_mul hp.ne' (a.pos _).ne',diag_offset,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,a.rightU,a.logdec]

theorem loc_scaled (a:Spec A) (b:Spec B) (ha:A.PosDef) (hb:B.PosDef)
    (p q:ℝ) (hp:0<p) (hq:0<q) (i j:D) :
    loc (scaled a ha p hp) (scaled b hb q hq) i j=Real.log (p/q)+loc a b i j := by
  change Real.log (p*a.val i/(q*b.val j))=Real.log (p/q)+Real.log (a.val i/b.val j)
  rw [mul_div_mul_comm,Real.log_mul (div_pos hp hq).ne' (div_pos (a.pos i) (b.pos j)).ne']

theorem weight_scaled (a:Spec A) (b:Spec B) (ha:A.PosDef) (hb:B.PosDef)
    (p q:ℝ) (hp:0<p) (hq:0<q) (i j:D) :
    weight (scaled a ha p hp) (scaled b hb q hq) i j=q*weight a b i j := by
  simp only [weight,scaled,mul_assoc]

end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.loc_scaled