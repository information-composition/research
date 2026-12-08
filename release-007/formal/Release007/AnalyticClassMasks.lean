import Release007.AnalyticSignComponents
import Release007.AnalyticScaleLabels
/-! # Projecting the whole comparison to a single scale class (§3.2)
Computes the honest orthogonal class-mask projections. Vanishing of the
off-label rectangular blocks forces the mask projections themselves to
intertwine the original Kraus map. Class and effective scale separation thus
gives exact identities of full physical quantities, not numerical cancellations. -/
noncomputable section
open Matrix Release007.Induction
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {D E N M : Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
  {P : N→Operator D} {Q : M→Operator E} (C : IrredFrameCover P) (B : IrredFrameCover Q)

def mask (chosen : C.idx→Bool) : Mat D :=
  ∑i,if chosen i then C.frame i*(C.frame i)ᴴ else 0

theorem mask_hermitian (chosen : C.idx→Bool) : (mask C chosen).IsHermitian := by
  change (mask C chosen)ᴴ=mask C chosen
  rw [mask,Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [Matrix.conjTranspose_mul]

theorem mask_frame (chosen : C.idx→Bool) (j : C.idx) :
    mask C chosen*C.frame j=if chosen j then C.frame j else 0 := by
  classical
  rw [mask,Matrix.sum_mul,Finset.sum_eq_single j]
  · split <;> simp [Matrix.mul_assoc,C.iso]
  · intro i _ h
    split <;> simp [Matrix.mul_assoc,C.orth i j h]
  · simp

theorem frame_mask (chosen : C.idx→Bool) (j : C.idx) :
    (C.frame j)ᴴ*mask C chosen=if chosen j then (C.frame j)ᴴ else 0 := by
  have h := congrArg Matrix.conjTranspose (mask_frame C chosen j)
  cases he : chosen j <;> simpa [he,Matrix.conjTranspose_mul,(mask_hermitian C chosen).eq] using h

private theorem frame_cols_ext {O : Type*} (A H : Matrix O D ℂ)
    (h : ∀i,A*C.frame i=H*C.frame i) : A=H := by
  calc
    A = A*(∑i,C.frame i*(C.frame i)ᴴ) := by rw [C.resolve,Matrix.mul_one]
    _ = ∑i,(H*C.frame i)*(C.frame i)ᴴ := by simp only [Matrix.mul_sum,←Matrix.mul_assoc,h]
    _ = _ := by simp only [Matrix.mul_assoc,←Matrix.mul_sum,C.resolve,Matrix.mul_one]

private theorem frame_rows_ext {O : Type*} (A H : Matrix D O ℂ)
    (h : ∀i,(C.frame i)ᴴ*A=(C.frame i)ᴴ*H) : A=H := by
  calc
    A = (∑i,C.frame i*(C.frame i)ᴴ)*A := by rw [C.resolve,Matrix.one_mul]
    _ = ∑i,C.frame i*((C.frame i)ᴴ*H) := by simp only [Matrix.sum_mul,Matrix.mul_assoc,h]
    _ = _ := by simp only [←Matrix.mul_assoc,←Matrix.sum_mul,C.resolve,Matrix.one_mul]

theorem mask_intertwines (s : C.idx→Bool) (w : B.idx→Bool) (K : Matrix E D ℂ)
    (h : ∀i j,s i≠w j→(B.frame j)ᴴ*K*C.frame i=0) :
    mask B w*K=K*mask C s := by
  classical
  apply frame_cols_ext C
  intro i
  apply frame_rows_ext B
  intro j
  calc
    _ = ((B.frame j)ᴴ*mask B w)*K*C.frame i := by simp only [Matrix.mul_assoc]
    _ = (B.frame j)ᴴ*K*(mask C s*C.frame i) := by
      rw [frame_mask,mask_frame]
      cases hs : s i <;> cases hw : w j <;> simp only [Bool.false_eq_true,if_false,if_true,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_assoc]
      · simpa only [Matrix.mul_assoc] using (h i j (by simp [hs,hw]))
      · simpa only [Matrix.mul_assoc] using (h i j (by simp [hs,hw])).symm
    _ = _ := by simp only [Matrix.mul_assoc]

theorem adjoint_intertwining (n : N) (hP : (P n).IsHermitian) (j : C.idx) :
    (C.frame j)ᴴ*P n=compress (C.frame j) P n*(C.frame j)ᴴ := by
  have h := congrArg Matrix.conjTranspose (C.intertwine n j)
  have hp : (compress (C.frame j) P n).IsHermitian := isHermitian_conjTranspose_mul_mul _ hP
  simpa only [conjTranspose_mul,hP.eq,hp.eq] using h

/-- Each irreducible rectangular subblock still intertwines both compressed
families. No assumption that a Kraus block is unitary is needed. -/
theorem compressed_intertwining (n : N) (m : M) (hQ : (Q m).IsHermitian) (K : Matrix E D ℂ)
    (h : Q m*K=K*P n) (i : C.idx) (j : B.idx) :
    compress (B.frame j) Q m*((B.frame j)ᴴ*K*C.frame i)
      = ((B.frame j)ᴴ*K*C.frame i)*compress (C.frame i) P n := by
  calc
    _ = ((B.frame j)ᴴ*Q m)*K*C.frame i := by rw [adjoint_intertwining B m hQ j];simp only [Matrix.mul_assoc]
    _ = (B.frame j)ᴴ*(K*P n)*C.frame i := by rw [←h];simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc,C.intertwine]

theorem mask_trace (s : C.idx→Bool) (n : N) (hP : (P n).IsHermitian) (X : Mat D) :
    ((mask C s*P n)*X).trace.re =
      ∑i, if s i then (compress (C.frame i) P n*((C.frame i)ᴴ*X*C.frame i)).trace.re else 0 := by
  rw [mask]
  simp only [Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · calc
      _ = ((C.frame i)*(compress (C.frame i) P n*((C.frame i)ᴴ*X))).trace.re := by
        congr 2
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc (C.frame i)ᴴ,adjoint_intertwining C n hP i,Matrix.mul_assoc]
      _ = ((compress (C.frame i) P n*((C.frame i)ᴴ*X))*C.frame i).trace.re :=
        congrArg Complex.re (Matrix.trace_mul_comm _ _)
      _ = _ := by simp only [Matrix.mul_assoc]
  · simp

#print axioms mask_intertwines
#print axioms compressed_intertwining
#print axioms mask_trace
end Release007.Analytic.QuantumHinge
