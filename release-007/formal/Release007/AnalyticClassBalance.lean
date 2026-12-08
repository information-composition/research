import Release007.AnalyticClassMasks
import Release007.InductionPencils
/-! # Separate class/scale identities from a total saturated physical comparison
Given actual Eq. (2) Kraus matrices, aggregate saturation is enough: the full
pullback of every output sign projector is the corresponding input sign
projector. Every compatible class mask then satisfies a separate TRACE IDENTITY.
Neither per-branch nor per-class equality is assumed. -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Graded
open Release007.Analytic.QuantumHinge
variable {I G Z W : Type*} [Fintype Z] [Fintype W]
  (H : Flags I G) (src : Z→Fin H.count) (dst : W→Fin H.count)
  {r : ℕ} (K : HKraus H src dst r)

private def physicalPull (Q : (w:W)→Operator (Fin (H.dim (dst w)))) (z : Z) :
    Operator (Fin (H.dim (src z))) :=
  ∑w,∑j,(K z w j)ᴴ*Q w*K z w j

private theorem physical_pairing (X : (z:Z)→Operator (Fin (H.dim (src z))))
    (Y Q : (w:W)→Operator (Fin (H.dim (dst w)))) (hm : HMaps H src dst K X Y) :
    (∑z,(physicalPull H src dst K Q z*X z).trace.re) = ∑w,(Q w*Y w).trace.re := by
  simp only [physicalPull,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [←hm w]
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ((K z w j)ᴴ*(Q w*(K z w j*X z))).trace.re := by simp only [Matrix.mul_assoc]
    _ = ((Q w*(K z w j*X z))*(K z w j)ᴴ).trace.re := congrArg Complex.re (Matrix.trace_mul_comm _ _)
    _ = _ := by simp only [Matrix.mul_assoc]

omit [Fintype Z] in
private theorem physical_pull_effect (Q : (w:W)→Operator (Fin (H.dim (dst w))))
    (ht : HTNI H src dst K) (hQ : ∀w,Effect (Q w)) (z : Z) :
    Effect (physicalPull H src dst K Q z) := by
  let k (v : W×Fin r) := K z v.1 v.2
  have hT : ((1:Operator (Fin (H.dim (src z))))-totalK k).PosSemidef := by
    simpa only [k,totalK,Fintype.sum_prod_type,hEffect] using ht z
  simpa only [k,physicalPull,pull,Fintype.sum_prod_type] using
     (pull_effect k (fun v => Q v.1) hT (fun v => hQ v.1))

/-- Classwise identity for any Hermitian class masks. In application the
required mask intertwining follows from the proved rectangular all-branch
zero pattern through `mask_intertwines`. -/
theorem selected_hinge_balance
    (X : (z:Z)→Operator (Fin (H.dim (src z)))) (Y : (w:W)→Operator (Fin (H.dim (dst w))))
    (hX : ∀z,(X z).IsHermitian) (hY : ∀w,(Y w).IsHermitian)
    (ht : HTNI H src dst K) (hm : HMaps H src dst K X Y)
    (hn : ∀z i,(hX z).eigenvalues i≠0)
    (total : (∑w,positiveTrace (hY w))=∑z,positiveTrace (hX z))
    (A : (z:Z)→Operator (Fin (H.dim (src z)))) (B : (w:W)→Operator (Fin (H.dim (dst w))))
    (hA : ∀z,(A z).IsHermitian) (hB : ∀w,(B w).IsHermitian)
    (hmask : ∀z w j,B w*K z w j=K z w j*A z) :
    (∑z,(A z*positiveProjector (hX z)*X z).trace.re)=
    ∑w,(B w*positiveProjector (hY w)*Y w).trace.re := by
  classical
  let Q (w) := positiveProjector (hY w)
  let V (z) := physicalPull H src dst K Q z
  have hV (z) : Effect (V z) := physical_pull_effect H src dst K Q ht (fun w => (projector_attains (hY w)).1) z
  have val (w) : (Q w*Y w).trace.re=positiveTrace (hY w) := (projector_attains (hY w)).2.2
  have leq (z) := true_positive_trace (hX z) _ (hV z)
  have equal : (∑z,(V z*X z).trace.re)=∑z,positiveTrace (hX z) := by
    rw [show (∑z,(V z*X z).trace.re)=∑w,(Q w*Y w).trace.re from physical_pairing H src dst K X Y Q hm]
    simpa only [val] using total
  have gap : (∑z,(positiveTrace (hX z)-(V z*X z).trace.re))=0 := by rw [Finset.sum_sub_distrib,equal,sub_self]
  have hpull (z) : V z=positiveProjector (hX z) := by
    apply unique_maximizer (hX z) (hV z) (hn z)
    exact (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.2 (leq k))).1
        gap z (Finset.mem_univ _))).symm
  have fact (z) : physicalPull H src dst K (fun w => B w*Q w) z=A z*V z := by
    simp only [V,physicalPull,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro j _
    have adj : (K z w j)ᴴ*B w=A z*(K z w j)ᴴ := by
      simpa only [conjTranspose_mul,(hA z).eq,(hB w).eq] using congrArg Matrix.conjTranspose (hmask z w j)
    calc
      _ = ((K z w j)ᴴ*B w)*Q w*K z w j := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [adj];simp only [Matrix.mul_assoc]
  have e := physical_pairing H src dst K X Y (fun w => B w*Q w) hm
  simpa only [fact,hpull,Q] using e

#print axioms selected_hinge_balance
end Release007.Graded
