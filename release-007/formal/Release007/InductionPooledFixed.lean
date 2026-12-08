import Release007.Mass
import Mathlib.Tactic.Abel

/-! §7.3 pooled TP channel, faithful stationary state. The full complex
Heisenberg fixed space equals the simultaneous Kraus/star commutant: no
Hermitian-only restriction, irreducibility, unital Schrödinger action, or
assumption on individual Kraus weights. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

variable {D N : Type*} [Fintype D] [Fintype N] [DecidableEq D]

def pooledPush (K : N→Operator D) (W : Operator D) := ∑ n,K n*W*(K n)ᴴ
def pooledPull (K : N→Operator D) (B : Operator D) := ∑ n,(K n)ᴴ*B*K n
def pooledTP (K : N→Operator D) : Prop := (∑ n,(K n)ᴴ*K n) = 1

theorem pooled_pull_trace (K : N→Operator D) (B W : Operator D) :
    (pooledPull K B * W).trace = (B * pooledPush K W).trace := by
  simp only [pooledPull,pooledPush,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ((K n)ᴴ*(B*(K n*W))).trace := by simp only [Matrix.mul_assoc]
    _ = ((B*(K n*W))*(K n)ᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem pooled_pull_star (K : N→Operator D) (B : Operator D) : (pooledPull K B)ᴴ = pooledPull K Bᴴ := by
  simp only [pooledPull,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem pooled_variance (K : N→Operator D) (htp : pooledTP K) (B : Operator D)
    (hb : pooledPull K B=B) :
    (∑n,(B*K n-K n*B)ᴴ*(B*K n-K n*B)) = pooledPull K (Bᴴ*B)-Bᴴ*B := by
  have hb' : pooledPull K Bᴴ=Bᴴ := (pooled_pull_star K B).symm.trans (congrArg Matrix.conjTranspose hb)
  have expand (n:N) : (B*K n-K n*B)ᴴ*(B*K n-K n*B) =
      (K n)ᴴ*(Bᴴ*B)*K n - ((K n)ᴴ*Bᴴ*K n)*B -
        Bᴴ*((K n)ᴴ*B*K n) + (Bᴴ*((K n)ᴴ*K n))*B := by
    simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  simp_rw [expand]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Matrix.sum_mul,←Matrix.mul_sum,←Matrix.sum_mul,←Matrix.mul_sum]
  change pooledPull K (Bᴴ*B)-pooledPull K Bᴴ*B-Bᴴ*pooledPull K B+Bᴴ*(∑n,(K n)ᴴ*K n)*B = _
  rw [hb',hb,htp,Matrix.mul_one]
  abel

/-- Every stationary faithful weight detects all nonnegative summands of the
variance vanishing, independently of its minimum eigenvalue. -/
theorem pooled_fixed_commutes (K : N→Operator D) (htp : pooledTP K) (W : Operator D)
    (hw : W.PosDef) (hstat : pooledPush K W=W) (B : Operator D) (hb : pooledPull K B=B) :
    ∀ n,B*K n=K n*B := by
  let C := fun n => B*K n-K n*B
  have hz : ((∑n,(C n)ᴴ*C n)*W).trace.re=0 := by
    rw [show (∑n,(C n)ᴴ*C n)=pooledPull K (Bᴴ*B)-Bᴴ*B from pooled_variance K htp B hb,
      Matrix.sub_mul,Matrix.trace_sub,pooled_pull_trace,hstat,sub_self,Complex.zero_re]
  simp only [Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum] at hz
  have hp (n:N) := Matrix.posSemidef_conjTranspose_mul_self (C n)
  have hnn (n:N) : 0≤((C n)ᴴ*C n*W).trace.re := (Complex.nonneg_iff.mp (traceProduct_nonneg hw.posSemidef (hp n))).1
  intro n
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hz n (Finset.mem_univ _)
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp ((re_traceProduct_zero_iff hw (hp n)).mp hterm))

theorem pooled_fixed_iff_commutant (K : N→Operator D) (htp : pooledTP K) (W : Operator D)
    (hw : W.PosDef) (hstat : pooledPush K W=W) (B : Operator D) :
    pooledPull K B=B ↔ ∀ n,B*K n=K n*B ∧ B*(K n)ᴴ=(K n)ᴴ*B := by
  constructor
  · intro h n
    have hs : pooledPull K Bᴴ=Bᴴ := (pooled_pull_star K B).symm.trans (congrArg Matrix.conjTranspose h)
    have ha := pooled_fixed_commutes K htp W hw hstat Bᴴ hs n
    refine ⟨pooled_fixed_commutes K htp W hw hstat B h n,?_⟩
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using (congrArg Matrix.conjTranspose ha).symm
  · intro h
    unfold pooledPull
    calc
      _= ∑ n,((K n)ᴴ*K n)*B := by
        apply Finset.sum_congr rfl
        intro n _
        simp only [Matrix.mul_assoc,(h n).1]
      _=B := by rw [←Matrix.sum_mul,htp,Matrix.one_mul]

end Release007.Induction
#print axioms Release007.Induction.pooled_variance
#print axioms Release007.Induction.pooled_fixed_iff_commutant
