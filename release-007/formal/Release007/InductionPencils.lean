import Release007.InductionGraded
import Release007.AnalyticKrausEquality

/-! §3 Eq. (5) for all *actual* finite incidence patterns in Eq. (2).
There may be many distinct source/target flags, with unrelated dimensions.
Equality of the *total* hinge implies branchwise spectral-projector
intertwining, without supposing a comparison between each pair separately. -/
noncomputable section
namespace Release007.Graded
open Matrix Release007.Analytic.QuantumHinge
open scoped ComplexOrder BigOperators

variable {I G Z W : Type*} [Fintype Z] [Fintype W]

def HMaps (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (X : (z:Z) → Operator (Fin (H.dim (src z))))
    (Y : (w:W) → Operator (Fin (H.dim (dst w)))) : Prop :=
  ∀ w, (∑ z, ∑ j,K z w j*X z*(K z w j)ᴴ) = Y w

private def packed {H : Flags I G} {src : Z → Fin H.count} {dst : W → Fin H.count}
    {r : ℕ} (K : HKraus H src dst r) (z : Z) (v : W × Fin r) :
    Matrix (Fin (H.dim (dst v.1))) (Fin (H.dim (src z))) ℂ := K z v.1 v.2

private theorem packed_budget (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (ht : HTNI H src dst K) (z : Z) :
    ((1:Operator (Fin (H.dim (src z)))) - totalK (packed K z)).PosSemidef := by
  simpa only [totalK,packed,Fintype.sum_prod_type,hEffect] using ht z

private theorem heterogeneous_pair (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (X : (z:Z) → Operator (Fin (H.dim (src z))))
    (Y Q : (w:W) → Operator (Fin (H.dim (dst w)))) (hm : HMaps H src dst K X Y) :
    (∑ z, ((pull (packed K z) (fun v => Q v.1))*X z).trace.re) =
      ∑ w, ((Q w)*(Y w)).trace.re := by
  simp only [pull_trace,Complex.re_sum,Fintype.sum_prod_type,packed]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← hm w]
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

/-- Every direct-sum signed Hermitian pencil contracts tr(·)₊ under the *one*
common heterogeneous CP TNI map. Applying to its negative gives the minus test. -/
theorem heterogeneous_hinge_contraction (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (ht : HTNI H src dst K)
    (X : (z:Z) → Operator (Fin (H.dim (src z)))) (Y : (w:W) → Operator (Fin (H.dim (dst w))))
    (hX : ∀ z,(X z).IsHermitian) (hY : ∀ w,(Y w).IsHermitian) (hm : HMaps H src dst K X Y) :
    (∑ w, positiveTrace (hY w)) ≤ ∑ z, positiveTrace (hX z) := by
  let Q := fun w => positiveProjector (hY w)
  have hQ (w) : Effect (Q w) := (projector_attains (hY w)).1
  have hmax (w) : (Q w*Y w).trace.re=positiveTrace (hY w) := (projector_attains (hY w)).2.2
  simp_rw [← hmax]
  rw [← heterogeneous_pair H src dst K X Y Q hm]
  exact Finset.sum_le_sum (fun z _ => true_positive_trace (hX z) _
    (pull_effect (packed K z) (fun v => Q v.1) (packed_budget H src dst K ht z) (fun v => hQ v.1)))

/-- On a tight total pencil, nonsingularity of the *input* pencils forces every
actual original branch to intertwine the selected positive spectral projectors.
Target pencils are allowed to be singular. -/
theorem heterogeneous_hinge_intertwine (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    {r : ℕ} (K : HKraus H src dst r) (ht : HTNI H src dst K)
    (X : (z:Z) → Operator (Fin (H.dim (src z)))) (Y : (w:W) → Operator (Fin (H.dim (dst w))))
    (hX : ∀ z,(X z).IsHermitian) (hY : ∀ w,(Y w).IsHermitian) (hm : HMaps H src dst K X Y)
    (hn : ∀ z i,(hX z).eigenvalues i≠0)
    (he : (∑ w,positiveTrace (hY w))=∑ z,positiveTrace (hX z)) :
    ∀ z w j,positiveProjector (hY w)*K z w j=K z w j*positiveProjector (hX z) := by
  let Q := fun w => positiveProjector (hY w)
  let val := fun z => ((pull (packed K z) (fun v => Q v.1))*X z).trace.re
  have hQ (w) : Effect (Q w) := (projector_attains (hY w)).1
  have hmax (w) : (Q w*Y w).trace.re=positiveTrace (hY w) := (projector_attains (hY w)).2.2
  have hloc (z) : val z ≤ positiveTrace (hX z) :=
    true_positive_trace (hX z) _ (pull_effect (packed K z) _ (packed_budget H src dst K ht z) (fun v => hQ v.1))
  have hsum : (∑ z,val z) = ∑ z,positiveTrace (hX z) := by
    change (∑ z,((pull (packed K z) (fun v => Q v.1))*X z).trace.re) = _
    rw [heterogeneous_pair H src dst K X Y Q hm]
    simpa only [hmax] using he
  have hz : (∑ z,(positiveTrace (hX z)-val z)) = 0 := by rw [Finset.sum_sub_distrib,hsum,sub_self]
  intro z w j
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sub_nonneg.mpr (hloc z))).mp hz z (Finset.mem_univ _)
  have hh : ((∑ a, ((Q a.1) * ((packed K z a)*X z*(packed K z a)ᴴ)).trace):ℂ).re=positiveTrace (hX z) := by
    rw [← pull_trace]
    exact (sub_eq_zero.mp hv).symm
  exact equality_intertwines (packed K z) (fun a => Q a.1) (hX z) (hn z) (packed_budget H src dst K ht z)
    (fun a => hQ a.1) (fun a => (projector_attains (hY a.1)).2.1) hh (w,j)

def rawBlock (H : Flags I G) (src : Z → Fin H.count) (p : Table I Z)
    (i : I) (z : Z) : Operator (Fin (H.dim (src z))) := (p i z:ℂ) • H.block i (src z)

theorem signed_pencil_maps (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r) (he : HReturn H src dst p q K)
    (i j : I) (s : ℝ) : HMaps H src dst K
    (fun z => rawBlock H src p i z - (s:ℂ) • rawBlock H src p j z)
    (fun w => rawBlock H dst q i w - (s:ℂ) • rawBlock H dst q j w) := by
  intro w
  have h1 := he i w
  have h2 := he j w
  simp only [← Finset.smul_sum] at h1 h2
  simp only [rawBlock,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.sum_sub_distrib,← Finset.smul_sum,h1,h2]

private theorem rawBlock_hermitian (H : Flags I G) (src : Z → Fin H.count) (p : Table I Z) (i : I) (z : Z) :
    (rawBlock H src p i z).IsHermitian := by
  change ((p i z:ℂ) • H.block i (src z))ᴴ = _
  simp [conjTranspose_smul,(H.faithful i (src z)).isHermitian.eq,rawBlock]

theorem signed_pencil_hermitian (H : Flags I G) (src : Z → Fin H.count) (p : Table I Z) (i j : I)
    (s : ℝ) (z : Z) : (rawBlock H src p i z - (s:ℂ) • rawBlock H src p j z).IsHermitian := by
  change (_-_)ᴴ = _
  simp [conjTranspose_sub,conjTranspose_smul,(rawBlock_hermitian H src p i z).eq,
    (rawBlock_hermitian H src p j z).eq]

/-- Forward orientation of the actual paper Eq. (5); swapping i,j and scaling
or negating the signed pencil supplies the reverse oriented test. -/
theorem raw_binary_positive_contraction (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r) (ht : HTNI H src dst K)
    (he : HReturn H src dst p q K) (i j : I) (s : ℝ) :
    (∑w,positiveTrace (signed_pencil_hermitian H dst q i j s w)) ≤
      ∑z,positiveTrace (signed_pencil_hermitian H src p i j s z) :=
  heterogeneous_hinge_contraction H src dst K ht _ _ _ _ (signed_pencil_maps H src dst p q K he i j s)

/-- The negative part `tr(X)₋` is `tr(-X)₊`. This gives the second inequality in
Eq. (5) at exactly the same order, without division by that order. -/
theorem raw_binary_negative_contraction (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) {r : ℕ} (K : HKraus H src dst r) (ht : HTNI H src dst K)
    (he : HReturn H src dst p q K) (i j : I) (s : ℝ) :
    (∑w,positiveTrace (signed_pencil_hermitian H dst q i j s w).neg) ≤
      ∑z,positiveTrace (signed_pencil_hermitian H src p i j s z).neg := by
  apply heterogeneous_hinge_contraction H src dst K ht
  intro w
  simpa only [Matrix.mul_neg,Matrix.neg_mul,Finset.sum_neg_distrib] using
    congrArg Neg.neg (signed_pencil_maps H src dst p q K he i j s w)

end Release007.Graded
#print axioms Release007.Graded.raw_binary_positive_contraction
#print axioms Release007.Graded.heterogeneous_hinge_intertwine