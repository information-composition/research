import Release007.InductionPetzResidues
import Release007.InductionPetzSquares

/-! Spectral modular multiplier at exponent 1/2 yields the exact square-root
intertwiner used by the explicit Petz map. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {N:Type*} [Fintype N] [DecidableEq N] {A B:Operator N}

def functional (a:Spec A) (f:ℝ→ℝ):Operator N:=a.U*diag (fun i=>f (a.val i))*a.Uᴴ

theorem functional_mul (a:Spec A) (f g:ℝ→ℝ):functional a f*functional a g=functional a (fun x=>f x*g x) := by
  calc _=a.U*(diag (fun i=>f (a.val i))*diag (fun i=>g (a.val i)))*a.Uᴴ := by
          simp only [functional,Matrix.mul_assoc,←Matrix.mul_assoc a.Uᴴ a.U _,a.leftU,Matrix.one_mul]
       _=_:=by simp only [functional,diag,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

theorem functional_sa (a:Spec A) (f:ℝ→ℝ):(functional a f).IsHermitian := by
  change (functional a f)ᴴ=_
  simp only [functional,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.diagonal_conjTranspose,diag,
    Pi.star_def,Complex.star_def,Complex.conj_ofReal,Matrix.mul_assoc]

theorem functional_one (a:Spec A):functional a (fun _=>1)=1 := by
  simp only [functional,diag,Complex.ofReal_one,Matrix.diagonal_one,Matrix.mul_one,a.rightU]

theorem functional_congr (a:Spec A) (f g:ℝ→ℝ) (h:∀i,f (a.val i)=g (a.val i)):functional a f=functional a g:=by
  simp only [functional,h]

def sqrtS (a:Spec A):Operator N:=functional a Real.sqrt
def invS (a:Spec A):Operator N:=functional a (fun x=>(Real.sqrt x)⁻¹)

theorem sqrtS_sa (a:Spec A):(sqrtS a).IsHermitian:=functional_sa ..
theorem invS_sa (a:Spec A):(invS a).IsHermitian:=functional_sa ..
theorem sqrtS_sq (a:Spec A):sqrtS a*sqrtS a=A := by
  rw [sqrtS,functional_mul]
  calc _=functional a id:=functional_congr _ _ _ (fun i=>Real.mul_self_sqrt (a.pos i).le)
       _=A:=a.dec.symm
theorem sqrtS_invS (a:Spec A):sqrtS a*invS a=1 := by
  rw [sqrtS,invS,functional_mul,←functional_one a]
  exact functional_congr _ _ _ (fun i=>mul_inv_cancel₀ (Real.sqrt_pos.mpr (a.pos i)).ne')
theorem invS_sqrtS (a:Spec A):invS a*sqrtS a=1 := by
  rw [sqrtS,invS,functional_mul,←functional_one a]
  exact functional_congr _ _ _ (fun i=>inv_mul_cancel₀ (Real.sqrt_pos.mpr (a.pos i)).ne')

theorem invS_raw (a:Spec A):invS a*A*invS a=1 := by
  calc _=invS a*(sqrtS a*sqrtS a)*invS a := congrArg (fun M:Operator N=>invS a*M*invS a) (sqrtS_sq a).symm
       _=(invS a*sqrtS a)*(sqrtS a*invS a):=by simp only [Matrix.mul_assoc]
       _=1:=by rw [invS_sqrtS,sqrtS_invS,Matrix.one_mul]

theorem multiplier_half (a:Spec A) (b:Spec B):multiplier a b (fun x=>Real.exp (x/2))=sqrtS a*invS b := by
  have h(i j:N):Real.exp (loc a b i j/2)=Real.sqrt (a.val i)/Real.sqrt (b.val j):=by
    rw [Real.exp_half,loc,ratio,Real.exp_log (div_pos (a.pos i) (b.pos j)),Real.sqrt_div (a.pos i).le]
  have e:(Matrix.of (fun i j=>(Real.exp (loc a b i j/2):ℂ)*(a.Uᴴ*b.U) i j):Operator N)=
      diag (fun i=>Real.sqrt (a.val i))*(a.Uᴴ*b.U)*diag (fun j=>(Real.sqrt (b.val j))⁻¹) := by
    ext i j;simp only [Matrix.of_apply,diag,Matrix.diagonal_mul,Matrix.mul_diagonal,h,Complex.ofReal_div,Complex.ofReal_inv];ring
  simp only [multiplier,uncoords,e,sqrtS,invS,functional,Matrix.mul_assoc]

section Families
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {M:Z→Type*} {N:W→Type*}
  [∀z,Fintype (M z)] [∀w,Fintype (N w)] [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]

theorem modular_lift (K:KFamily M N V) (ht:tpFamily K) (A B:(z:Z)→Operator (M z)) (C D:(w:W)→Operator (N w))
    (ha:∀z,(A z).PosDef) (hb:∀z,(B z).PosDef) (hd:∀w,(D w).PosDef) (hA:∀w,mapped K A w=C w) (hB:∀w,mapped K B w=D w)
    (a:(z:Z)→Spec (A z)) (b:(z:Z)→Spec (B z)) (c:(w:W)→Spec (C w)) (d:(w:W)→Spec (D w))
    (h:(∑z,Graded.rawKL (B z) (A z))=∑w,Graded.rawKL (D w) (C w)) (f:ℝ→ℝ) :
    ∀z w k,multiplier (c w) (d w) f*K z w k=K z w k*multiplier (a z) (b z) f := by
  have e:=(kl_dpi_and_rigidity K ht A B C D ha hb hd hA hB a b c d).2.mp h
  have r(s:ℝ):(∑z,spValue (a z) (b z) s)=∑w,spValue (c w) (d w) s := by
    have hh:=congrArg (test (fun x=>1/(s+Real.exp x))) e
    simpa only [map_sum,law_resolvent] using hh
  intro z w k
  rw [multiplier_pieces,multiplier_pieces,Matrix.sum_mul,Matrix.mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul]
  apply matrix_separates
  intro s hs
  have hh:=equality_intertwines_opt K ht A B C D ha hb hA hB a b c d s hs (r s) z w k
  rw [←multiplier_opt,←multiplier_opt,multiplier_pieces,multiplier_pieces,Matrix.sum_mul,Matrix.mul_sum] at hh
  simpa only [Matrix.smul_mul,Matrix.mul_smul] using hh

end Families
end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.modular_lift