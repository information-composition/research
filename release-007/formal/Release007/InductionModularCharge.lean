import Release007.InductionFixedDual

/-! §7.3 from Eq. (40) to commuting *all* stationary hypotheses in an
irreducible block. Algebraic, without differentiating a second time, exponentiating
the generator, or assuming the commutator is itself a state: the derivation
commutes with the Schrödinger map and has zero trace. -/
noncomputable section
namespace Release007.Induction
open Matrix
open scoped BigOperators ComplexOrder

variable {D J N : Type*} [Fintype D] [Fintype J] [Fintype N] [DecidableEq D]

/-- The derivation intertwines even for a rectangular Kraus operator of nonzero
real charge, since the two charge terms cancel in the conjugation. -/
theorem charge_derivation {L : Operator D} {M : Operator J} (hL : L.IsHermitian) (hM : M.IsHermitian)
    (K : Matrix J D ℂ) (d : ℝ) (hc : M*K-K*L=(d:ℂ) • K) (B : Operator D) :
    M*(K*B*Kᴴ)-(K*B*Kᴴ)*M = K*(L*B-B*L)*Kᴴ := by
  have h1 : M*K=(d:ℂ) • K+K*L := sub_eq_iff_eq_add.mp hc
  have ha := congrArg Matrix.conjTranspose hc
  have ha' : Kᴴ*M-L*Kᴴ=(d:ℂ) • Kᴴ := by
    simpa only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,
      hL.eq,hM.eq,Complex.star_def,Complex.conj_ofReal] using ha
  have h2 := sub_eq_iff_eq_add.mp ha'
  calc
    _ = (M*K)*B*Kᴴ-K*B*(Kᴴ*M) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h1,h2]
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_assoc]
      abel

theorem pooled_charge_covariant (K : N→Operator D) (L : Operator D) (hL : L.IsHermitian) (d : N→ℝ)
    (hc : ∀n,L*K n-K n*L=(d n:ℂ) • K n) (B : Operator D) :
    L*pooledPush K B - pooledPush K B*L = pooledPush K (L*B-B*L) := by
  simp only [pooledPush,Matrix.mul_sum,Matrix.sum_mul,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => charge_derivation hL hL (K n) (d n) (hc n) B

/-- If the pooled reduced channel's adjoint commutant is scalar, every faithful
normalized stationary matrix commutes with its charge generator. The proof also
works if the raw channel was obtained from independent heterogeneous sectors. -/
theorem stationary_commutes_charge [Nonempty D] (K : N→Operator D) (htp : pooledTP K)
    (W : Operator D) (hw : W.PosDef) (hs : pooledPush K W=W) (htr : W.trace=1)
    (hirr : ∀ B:Operator D,(∀n,B*K n=K n*B ∧ B*(K n)ᴴ=(K n)ᴴ*B) → ∃c:ℂ,c • (1:Operator D)=B)
    (L : Operator D) (hL : L.IsHermitian) (d : N→ℝ) (hc : ∀n,L*K n-K n*L=(d n:ℂ) • K n) :
    L*W=W*L := by
  let B := L*W-W*L
  have hB : pooledPush K B=B := by simpa only [B,hs] using (pooled_charge_covariant K L hL d hc W).symm
  have h0 : B.trace=0 := by simp only [B,Matrix.trace_sub,Matrix.trace_mul_comm L W,sub_self]
  have hs' : pooledPush K (W+B)=W+B := by
    calc
      _ = pooledPush K W + pooledPush K B := (pooledPushL K).map_add W B
      _ = _ := by rw [hs,hB]
  have ht' : (W+B).trace=1 := by rw [Matrix.trace_add,htr,h0,add_zero]
  have hsum := pooled_unique_stationary K htp W hw hs htr hirr hs' ht'
  exact sub_eq_zero.mp ((add_right_inj W).mp (hsum.trans (add_zero W).symm))

end Release007.Induction
#print axioms Release007.Induction.charge_derivation
#print axioms Release007.Induction.stationary_commutes_charge