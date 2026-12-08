import Release007.InductionRelativeRigidity
import Mathlib.Data.Matrix.Basis

/-! Finite residues reconstruct every real spectral multiplier from equality
of the positive-real-axis Stieltjes transforms, entry by entry over ℂ. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 750000

theorem real_separates {X Y:Type*} [Fintype X] [Fintype Y] (x u:X→ℝ) (y v:Y→ℝ)
    (h:∀s:ℝ,0<s→(∑k,u k*(1/(s+Real.exp (x k))))=∑k,v k*(1/(s+Real.exp (y k)))) (f:ℝ→ℝ) :
    (∑k,u k*f (x k))=∑k,v k*f (y k) := by
  classical
  let e:ℝ→₀ℝ:=(∑k,Finsupp.single (x k) (u k))-(∑k,Finsupp.single (y k) (v k))
  have ev(g:ℝ→ℝ):test g e=(∑k,u k*g (x k))-(∑k,v k*g (y k)):=by simp only [e,test,map_sub,map_sum,Finsupp.linearCombination_single,smul_eq_mul]
  have en:e=0:=by
    by_contra he
    obtain ⟨s,hs,hn⟩:=Stieltjes.separates e he
    exact hn (by rw [test_resolvent,ev,h s hs,sub_self])
  exact sub_eq_zero.mp ((ev f).symm.trans (by rw [en,map_zero]))

theorem matrix_separates {X Y m n:Type*} [Fintype X] [Fintype Y] (x:X→ℝ) (u:X→Matrix m n ℂ) (y:Y→ℝ) (v:Y→Matrix m n ℂ)
    (h:∀s:ℝ,0<s→(∑k,(1/(s+Real.exp (x k))) • u k)=∑k,(1/(s+Real.exp (y k))) • v k)
    (f:ℝ→ℝ) : (∑k,f (x k) • u k)=∑k,f (y k) • v k := by
  classical
  ext i j
  apply Complex.ext
  · simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.re_sum,Complex.smul_re,smul_eq_mul]
    have hh(s:ℝ)(hs:0<s):=congrArg (fun U:Matrix m n ℂ=>(U i j).re) (h s hs)
    have q:=real_separates x (fun k=>(u k i j).re) y (fun k=>(v k i j).re) (fun s hs=>by
      simpa only [Matrix.sum_apply,Matrix.smul_apply,Complex.re_sum,Complex.smul_re,smul_eq_mul,mul_comm] using hh s hs) f
    simpa only [mul_comm] using q
  · simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.im_sum,Complex.smul_im,smul_eq_mul]
    have hh(s:ℝ)(hs:0<s):=congrArg (fun U:Matrix m n ℂ=>(U i j).im) (h s hs)
    have q:=real_separates x (fun k=>(u k i j).im) y (fun k=>(v k i j).im) (fun s hs=>by
      simpa only [Matrix.sum_apply,Matrix.smul_apply,Complex.im_sum,Complex.smul_im,smul_eq_mul,mul_comm] using hh s hs) f
    simpa only [mul_comm] using q

variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def piece (a:Spec A) (b:Spec B) (z:D×D):Operator D:=uncoords a b (Matrix.single z.1 z.2 ((a.Uᴴ*b.U) z.1 z.2))
def multiplier (a:Spec A) (b:Spec B) (f:ℝ→ℝ):Operator D:=
  uncoords a b (Matrix.of fun i j=>(f (loc a b i j):ℂ)*(a.Uᴴ*b.U) i j)

theorem multiplier_pieces (a:Spec A) (b:Spec B) (f:ℝ→ℝ):
    multiplier a b f=∑z:D×D,f (loc a b z.1 z.2) • piece a b z := by
  classical
  have ee:(Matrix.of (fun i j=>(f (loc a b i j):ℂ)*(a.Uᴴ*b.U) i j):Operator D)=
      ∑z:D×D,f (loc a b z.1 z.2) • Matrix.single z.1 z.2 ((a.Uᴴ*b.U) z.1 z.2) := by
    ext i j
    simp only [Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply]
    rw [Finset.sum_eq_single (i,j)]
    · rw [Matrix.single_apply_same];rfl
    · intro z _ h
      rw [Matrix.single_apply_of_ne z.1 z.2 _ i j (fun hz=>h (Prod.ext hz.1 hz.2)),smul_zero]
    · simp
  unfold multiplier
  rw [ee]
  simp only [uncoords,piece,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem multiplier_opt (a:Spec A) (b:Spec B) (s:ℝ):multiplier a b (fun x=>1/(s+Real.exp x))=opt a b s := by
  have h(i j:D):Real.exp (loc a b i j)=ratio a b i j:=Real.exp_log (div_pos (a.pos i) (b.pos j))
  simp only [multiplier,opt,optCoords,h]

end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.matrix_separates
#print axioms Release007.Induction.Relative.multiplier_pieces