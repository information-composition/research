import Release007.InductionRelativeScore
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compatible pair of actual spectral frames for strictly positive complex
matrices yields a positive finite modular-ratio measure. No simultaneous
diagonalization is assumed. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 750000
variable {D:Type*} [Fintype D] [DecidableEq D]

def diag (v:D→ℝ) : Operator D := Matrix.diagonal (fun i=>(v i:ℂ))

structure Spec (A:Operator D) where
  val : D→ℝ
  pos : ∀i,0<val i
  U : Operator D
  leftU : Uᴴ*U=1
  rightU : U*Uᴴ=1
  dec : A=U*diag val*Uᴴ
  logdec : CFC.log A=U*diag (fun i=>Real.log (val i))*Uᴴ

def canonical (A:Operator D) (h:A.PosDef) : Spec A where
  val:=h.isHermitian.eigenvalues
  pos:=h.eigenvalues_pos
  U:=h.isHermitian.eigenvectorUnitary
  leftU:=Unitary.coe_star_mul_self _
  rightU:=Unitary.coe_mul_star_self _
  dec:=by simpa only [diag,Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_eq_conjTranspose,Function.comp_def] using h.isHermitian.spectral_theorem
  logdec:=by rw [CFC.log,h.isHermitian.cfc_eq];rfl

variable {A B:Operator D}

def coords (a:Spec A) (b:Spec B) (X:Operator D):Operator D:=a.Uᴴ*X*b.U
def uncoords (a:Spec A) (b:Spec B) (X:Operator D):Operator D:=a.U*X*b.Uᴴ

theorem coords_uncoords (a:Spec A) (b:Spec B) (X:Operator D):coords a b (uncoords a b X)=X := by
  calc _=(a.Uᴴ*a.U)*X*(b.Uᴴ*b.U):=by simp only [coords,uncoords,Matrix.mul_assoc]
       _=X:=by rw [a.leftU,b.leftU,Matrix.one_mul,Matrix.mul_one]

theorem uncoords_coords (a:Spec A) (b:Spec B) (X:Operator D):uncoords a b (coords a b X)=X := by
  calc _=(a.U*a.Uᴴ)*X*(b.U*b.Uᴴ):=by simp only [coords,uncoords,Matrix.mul_assoc]
       _=X:=by rw [a.rightU,b.rightU,Matrix.one_mul,Matrix.mul_one]

theorem pair_coords (a:Spec A) (b:Spec B) (X Y:Operator D):ip (coords a b X) (coords a b Y)=ip X Y := by
  unfold ip coords
  simp only [conjTranspose_mul,conjTranspose_conjTranspose]
  have eq:b.Uᴴ*(Xᴴ*a.U)*(a.Uᴴ*Y*b.U)=b.Uᴴ*(Xᴴ*Y)*b.U := by
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc a.U a.Uᴴ _,a.rightU,Matrix.one_mul]
  rw [eq,Matrix.trace_mul_comm]
  simp only [←Matrix.mul_assoc,b.rightU,Matrix.one_mul]

theorem coords_left (a:Spec A) (b:Spec B) (X:Operator D) : coords a b (A*X)=diag a.val*coords a b X := by
  unfold coords
  calc _=a.Uᴴ*((a.U*diag a.val*a.Uᴴ)*X)*b.U := congrArg (fun M:Operator D=>a.Uᴴ*(M*X)*b.U) a.dec
       _=_ := by simp only [Matrix.mul_assoc,←Matrix.mul_assoc a.Uᴴ a.U _,a.leftU,Matrix.one_mul]
theorem coords_right (a:Spec A) (b:Spec B) (X:Operator D) : coords a b (X*B)=coords a b X*diag b.val := by
  unfold coords
  calc _=a.Uᴴ*(X*(b.U*diag b.val*b.Uᴴ))*b.U := congrArg (fun M:Operator D=>a.Uᴴ*(X*M)*b.U) b.dec
       _=_ := by simp only [Matrix.mul_assoc,b.leftU,Matrix.mul_one]
theorem coords_log_left (a:Spec A) (b:Spec B) : coords a b (CFC.log A)=diag (fun i=>Real.log (a.val i))*(a.Uᴴ*b.U) := by
  unfold coords
  rw [a.logdec]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc a.Uᴴ a.U _,a.leftU,Matrix.one_mul]
theorem coords_log_right (a:Spec A) (b:Spec B) : coords a b (CFC.log B)=(a.Uᴴ*b.U)*diag (fun i=>Real.log (b.val i)) := by
  unfold coords
  rw [b.logdec]
  simp only [Matrix.mul_assoc,b.leftU,Matrix.mul_one]
theorem coords_second (a:Spec A) (b:Spec B) : coords a b B=(a.Uᴴ*b.U)*diag b.val := by
  simpa only [Matrix.one_mul,coords,Matrix.mul_one] using coords_right a b (1:Operator D)

theorem coords_linear (a:Spec A) (b:Spec B) (X Y:Operator D) (s:ℝ):
    coords a b (X+(s:ℂ) • Y)=coords a b X+(s:ℂ) • coords a b Y := by
  simp only [coords,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem ip_sum (X Y:Operator D):ip X Y=∑j,∑i,(star (X i j)*Y i j).re := by
  simp only [ip,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]

theorem elem (v:ℂ) (p q:ℝ):(star ((p:ℂ)*v)*((q:ℂ)*v)).re=p*q*Complex.normSq v := by
  have eq:star ((p:ℂ)*v)*((q:ℂ)*v)=((p*q:ℝ):ℂ)*(star v*v):=by
    simp only [star_mul',Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [eq,Complex.star_def,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,Complex.ofReal_re]

def ratio (a:Spec A) (b:Spec B) (i j:D):ℝ:=a.val i/b.val j
def weight (a:Spec A) (b:Spec B) (i j:D):ℝ:=b.val j*Complex.normSq ((a.Uᴴ*b.U) i j)
def loc (a:Spec A) (b:Spec B) (i j:D):ℝ:=Real.log (ratio a b i j)
theorem logratio (a:Spec A) (b:Spec B) (i j:D):loc a b i j=Real.log (a.val i)-Real.log (b.val j):=
  Real.log_div (a.pos i).ne' (b.pos j).ne'

theorem rawKL_sum (a:Spec A) (b:Spec B) (hb:B.IsHermitian) :
    Graded.rawKL B A=∑j,∑i,weight a b i j*(-loc a b i j) := by
  unfold Graded.rawKL
  change _=_
  have he:(B*(CFC.log B-CFC.log A)).trace.re=ip B (CFC.log B)-ip B (CFC.log A) := by
    simp only [ip,hb.eq,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  rw [he,←pair_coords a b B (CFC.log B),←pair_coords a b B (CFC.log A),coords_second,coords_log_left,coords_log_right,ip_sum,ip_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _
  rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _
  simp only [diag,Matrix.mul_diagonal,Matrix.diagonal_mul,weight,logratio]
  rw [mul_comm ((a.Uᴴ*b.U) i j) (b.val j:ℂ),mul_comm ((a.Uᴴ*b.U) i j) (Real.log (b.val j):ℂ),elem,elem]
  ring

theorem mass_sum (a:Spec A) (b:Spec B):B.trace.re=∑j,∑i,weight a b i j := by
  have he:ip (1:Operator D) B=B.trace.re:=by simp [ip]
  rw [←he,←pair_coords a b (1:Operator D) B,coords_second,ip_sum]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  simp only [coords,Matrix.mul_one,diag,Matrix.mul_diagonal,weight]
  have h:=elem ((a.Uᴴ*b.U) i j) 1 (b.val j)
  simpa only [Complex.ofReal_one,one_mul,mul_comm ((a.Uᴴ*b.U) i j) (b.val j:ℂ)] using h

end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.rawKL_sum
#print axioms Release007.Induction.Relative.mass_sum