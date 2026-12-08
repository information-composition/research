import Release007.InductionIrreducible
import Release007.AnalyticKrausEquality
/-! # The noncommuting compression and sign assertion (6)
A positive-pencilled projector is reducible by the chosen frames. The pencil
itself need NOT preserve their ranges. Nevertheless the compressed projectors
are exactly the genuine positive projectors of the compressed pencils, even
across multiplicity copies. Variational attainment and uniqueness in the
original nonsingular pencil avoid assuming compression is multiplicative. -/
noncomputable section
open Matrix Release007.Induction
open scoped BigOperators ComplexOrder MatrixOrder
namespace Release007.Analytic.QuantumHinge
variable {D N : Type*} [Fintype D] [DecidableEq D]
  {P : N→Operator D} (C : IrredFrameCover P)

private def framesK (j : C.idx) := (C.frame j)ᴴ
private def blockOp (X : Mat D) (j : C.idx) := (C.frame j)ᴴ*X*C.frame j

theorem block_hermitian {X : Mat D} (hX : X.IsHermitian) (j : C.idx) :
    (blockOp C X j).IsHermitian := isHermitian_conjTranspose_mul_mul _ hX

theorem block_faithful {X : Mat D} (hX : X.PosDef) (j : C.idx) : (blockOp C X j).PosDef := by
  apply hX.conjTranspose_mul_mul_same
  intro x y h
  have h' := congrArg (fun v => (C.frame j)ᴴ *ᵥ v) h
  simpa only [mulVec_mulVec,C.iso j,Matrix.one_mulVec] using h'

private theorem frame_capacity : ((1:Mat D)-totalK (framesK C)).PosSemidef := by
  simpa only [totalK,framesK,conjTranspose_conjTranspose,C.resolve,sub_self] using
     (Matrix.PosSemidef.zero : (0:Mat D).PosSemidef)

private theorem compress_effect (E : Mat D) (hE : Effect E) (j : C.idx) :
    Effect (blockOp C E j) := by
  refine ⟨hE.1.conjTranspose_mul_mul_same _,?_⟩
  have H := hE.2.conjTranspose_mul_mul_same (C.frame j)
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,C.iso j,blockOp] using H

private theorem pull_blocks (n : N) :
    pull (framesK C) (fun j => compress (C.frame j) P n) =P n := by
  simp only [pull,framesK,conjTranspose_conjTranspose,←C.intertwine,Matrix.mul_assoc,←Matrix.mul_sum,C.resolve,Matrix.mul_one]

private theorem isolate_block (Q : (j:C.idx)→Mat (Fin (C.dim j))) (j : C.idx) :
    blockOp C (pull (framesK C) Q) j=Q j := by
  classical
  simp only [blockOp,pull,framesK,conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_eq_single j]
  · calc
      _ = ((C.frame j)ᴴ*C.frame j)*Q j*((C.frame j)ᴴ*C.frame j) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.iso j,Matrix.one_mul,Matrix.mul_one]
  · intro k hk hkj
    calc
      _ = ((C.frame j)ᴴ*C.frame k)*Q k*((C.frame k)ᴴ*C.frame j) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.orth j k hkj.symm,Matrix.zero_mul,Matrix.zero_mul]
  · simp

/-- Equation (6) and exact positive-projector correspondence on every
irreducible summand. Nonsingularity is required only of the ORIGINAL pencil. -/
theorem sign_components (n : N) (X : Mat D) (hX : X.IsHermitian)
    (hP : P n=positiveProjector hX) (hn : ∀i,hX.eigenvalues i≠0) :
    positiveTrace hX = ∑j,positiveTrace (block_hermitian C hX j) ∧
    ∀j,compress (C.frame j) P n=positiveProjector (block_hermitian C hX j) := by
  classical
  let q (j) := compress (C.frame j) P n
  let best (j) := positiveProjector (block_hermitian C hX j)
  have he (j) : Effect (q j) := by
    change Effect (blockOp C (P n) j)
    rw [hP];exact compress_effect C _ (projector_attains hX).1 j
  have hb (j) : Effect (best j) := (projector_attains (block_hermitian C hX j)).1
  have tr (E : (j:C.idx)→Mat (Fin (C.dim j))) :
      ((pull (framesK C) E)*X).trace.re=∑j,(E j*blockOp C X j).trace.re := by
    rw [pull_trace,Complex.re_sum]
    simp only [framesK,blockOp,conjTranspose_conjTranspose]
  have hq : (∑j,(q j*blockOp C X j).trace.re)=positiveTrace hX := by
    rw [←tr,pull_blocks,hP];exact (projector_attains hX).2.2
  have bestval (j) : ((best j)*blockOp C X j).trace.re=positiveTrace (block_hermitian C hX j) :=
    (projector_attains (block_hermitian C hX j)).2.2
  have heff := pull_effect (framesK C) best (frame_capacity C) hb
  have leq : positiveTrace hX ≤ ∑ j,positiveTrace (block_hermitian C hX j) := by
    rw [←hq]
    exact Finset.sum_le_sum (fun j _ => true_positive_trace (block_hermitian C hX j) _ (he j))
  have geq := true_positive_trace hX _ heff
  rw [tr] at geq
  simp_rw [bestval] at geq
  have eq := le_antisymm leq geq
  have H : pull (framesK C) best=positiveProjector hX := by
    apply unique_maximizer hX heff hn
    rw [tr];simp only [bestval];exact eq.symm
  refine ⟨eq,?_⟩
  intro j
  change blockOp C (P n) j=best j
  rw [hP,←H,isolate_block]

#print axioms block_faithful
#print axioms sign_components
end Release007.Analytic.QuantumHinge
