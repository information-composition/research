import Release007.InductionRelativeScore
import Mathlib.Tactic.Abel

/-! Matrix data processing for the variational relative resolvent, for
rectangular Kraus blocks and heterogeneous dimensions. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 750000
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {D:Z→Type*} {E:W→Type*}
  [∀z,Fintype (D z)] [∀w,Fintype (E w)] [∀z,DecidableEq (D z)] [∀w,DecidableEq (E w)]

theorem pulled_star (K:KFamily D E V) (Y:(w:W)→Operator (E w)) (z:Z):
    (pulled K Y z)ᴴ=pulled K (fun w=>(Y w)ᴴ) z := by
  simp only [pulled,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem schwarz (K:KFamily D E V) (ht:tpFamily K) (Y:(w:W)→Operator (E w)) (z:Z):
    (pulled K (fun w=>(Y w)ᴴ*Y w) z-(pulled K Y z)ᴴ*pulled K Y z).PosSemidef := by
  let X:=pulled K Y z
  let F:=fun (w:W) (k:V)=>Y w*K z w k-K z w k*X
  have expan (w:W) (k:V) : (F w k)ᴴ*F w k=
      (K z w k)ᴴ*((Y w)ᴴ*Y w)*K z w k-
      (K z w k)ᴴ*(Y w)ᴴ*K z w k*X - Xᴴ*((K z w k)ᴴ*Y w*K z w k)+Xᴴ*((K z w k)ᴴ*K z w k)*X := by
    simp only [F,conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  have iden:(∑w,∑k,(F w k)ᴴ*F w k)=pulled K (fun w=>(Y w)ᴴ*Y w) z-Xᴴ*X := by
    simp_rw [expan]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp_rw [←Matrix.sum_mul,←Matrix.mul_sum]
    change pulled K (fun w=>(Y w)ᴴ*Y w) z - pulled K (fun w=>(Y w)ᴴ) z*X - Xᴴ*X+
      Xᴴ*(∑w,∑k,(K z w k)ᴴ*K z w k)*X=_
    rw [←pulled_star,ht,Matrix.mul_one];change _= _-Xᴴ*X;dsimp only [X];abel
  rw [←iden]
  exact Matrix.posSemidef_sum Finset.univ fun w _=>Matrix.posSemidef_sum Finset.univ fun k _=>posSemidef_conjTranspose_mul_self _

theorem trace_bound (K:KFamily D E V) (ht:tpFamily K) (Y:(w:W)→Operator (E w))
    (A:(z:Z)→Operator (D z)) (ha:∀z,(A z).PosSemidef):
    (∑z,((pulled K Y z)ᴴ*pulled K Y z*A z).trace.re) ≤
      ∑w,((Y w)ᴴ*Y w*mapped K A w).trace.re := by
  rw [←trace_re_dual]
  apply Finset.sum_le_sum
  intro z _
  have h:0≤((pulled K (fun w=>(Y w)ᴴ*Y w) z-(pulled K Y z)ᴴ*pulled K Y z)*A z).trace.re:=
    (Complex.nonneg_iff.mp (traceProduct_nonneg (ha z) (schwarz K ht Y z))).1
  simpa only [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,sub_nonneg] using h

theorem ip_pull (K:KFamily D E V) (Y:(w:W)→Operator (E w)) (B:(z:Z)→Operator (D z)):
    (∑z,ip (pulled K Y z) (B z))=∑w,ip (Y w) (mapped K B w) := by
  simp only [ip,pulled_star,trace_re_dual]

theorem cost_eq {N:Type*} [Fintype N] [DecidableEq N] (A B X:Operator N) (s:ℝ):
    cost A B s X X=(X*Xᴴ*A).trace.re+s*(Xᴴ*X*B).trace.re := by
  unfold cost ip
  rw [←Matrix.mul_assoc (Xᴴ) X B]
  have he := Matrix.trace_mul_comm (Xᴴ*A) X
  simpa only [Matrix.mul_assoc] using congrArg (fun v:ℂ=>v.re+s*(Xᴴ*X*B).trace.re) he

theorem score_pull (K:KFamily D E V) (ht:tpFamily K) (A B:(z:Z)→Operator (D z))
    (ha:∀z,(A z).PosSemidef) (hb:∀z,(B z).PosSemidef) (s:ℝ) (hs:0≤s)
    (Y:(w:W)→Operator (E w)):
    (∑w,score (mapped K A w) (mapped K B w) s (Y w)) ≤
      ∑z,score (A z) (B z) s (pulled K Y z) := by
  have h1:=trace_bound K ht (fun w=>(Y w)ᴴ) A ha
  simp only [←pulled_star,conjTranspose_conjTranspose] at h1
  have h2:=mul_le_mul_of_nonneg_left (trace_bound K ht Y B hb) hs
  simp only [score,cost_eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ip_pull]
  linarith

end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.score_pull