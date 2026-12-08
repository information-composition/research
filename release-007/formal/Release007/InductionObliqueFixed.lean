import Release007.InductionOblique
import Release007.Mass

/-! §7.3 stationary positive rows split over the LOG-RATIO grades even if
their oblique projectors are not Hermitian. This uses irreducibility of the
pooled channel, positivity, and idempotence, not trace preservation of the
pinch. -/
noncomputable section
namespace Release007.Induction.Oblique
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
variable {D N : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype N] {A:Operator D}

theorem pinch_ne_zero (S:Resolution D A) (W:Operator D) (hw:W.PosDef) : pinch S W≠0 := by
  intro hh
  have hn (x:ℝ) : 0≤((S.proj x)ᴴ*S.proj x*W).trace.re :=
    (Complex.nonneg_iff.mp (traceProduct_nonneg hw.posSemidef (posSemidef_conjTranspose_mul_self _))).1
  have hz : (∑x∈S.supp,((S.proj x)ᴴ*S.proj x*W).trace.re)=0 := by
    have hh' := congrArg (fun B:Operator D=>B.trace.re) hh
    simpa only [pinch,Matrix.trace_sum,Complex.re_sum,Matrix.trace_mul_cycle (S.proj _) W _,Matrix.trace_zero,
      Complex.zero_re] using hh'
  have h0 (x:ℝ) (hx:x∈S.supp) : S.proj x=0 :=
    Matrix.conjTranspose_mul_self_eq_zero.mp ((re_traceProduct_zero_iff hw (posSemidef_conjTranspose_mul_self _)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hn i)).mp hz x hx))
  exact one_ne_zero <| S.total.symm.trans (Finset.sum_eq_zero h0)

theorem pooled_pinch (S : Resolution D A) (K:N→Operator D) (c:N→ℝ)
    (hc:∀ n,A*K n=(Real.exp (c n):ℂ) • (K n*A)) (W:Operator D) :
    pooledPush K (pinch S W)=pinch S (pooledPush K W) := by
  unfold pooledPush
  rw [pinch_sum]
  exact Finset.sum_congr rfl (fun n _=>(pinch_rect S S (K n) (c n) (hc n) W).symm)

/-- Every faithful stationary state of the irreducible pooled channel splits
into its own *positive* oblique grade summands. -/
theorem stationary_splits (S : Resolution D A) (K:N→Operator D) (c:N→ℝ)
    (hc:∀ n,A*K n=(Real.exp (c n):ℂ) • (K n*A))
    (htp:pooledTP K) (W:Operator D) (hw:W.PosDef) (hs:pooledPush K W=W) (ht:W.trace=1)
    (hirr : ∀ B:Operator D,(∀ n,B*K n=K n*B ∧ B*(K n)ᴴ=(K n)ᴴ*B) → ∃r:ℂ,r • (1:Operator D)=B) :
    pinch S W=W := by
  let V:=pinch S W
  let t:=V.trace
  have hv : pooledPush K V=V := by dsimp only [V]; rw [pooled_pinch S K c hc,hs]
  have hstat : pooledPush K (V+(1-t) • W)=V+(1-t) • W := by
    change pooledPushL K (V+(1-t) • W)=_
    rw [map_add,map_smul]
    change pooledPush K V+(1-t) • pooledPush K W=_
    rw [hv, hs]
  have htr : (V+(1-t) • W).trace=1 := by simp [t,Matrix.trace_add,Matrix.trace_smul,ht]
  have he := pooled_unique_stationary K htp W hw hs ht hirr hstat htr
  have he' : V=t • W := by
    rw [sub_smul,one_smul] at he
    calc V = (V+(W-t • W))-(W-t • W) := by abel
         _ = _ := by rw [he]; abel
  have hp : V=t • V := by
    calc V=pinch S V := (pinch_idempotent S W).symm
         _=pinch S (t • W) := congrArg (pinch S) he'
         _=_ := pinch_smul S t W
  have hz : (1-t) • V=0 := by rw [sub_smul,one_smul,←hp,sub_self]
  have ht' : t=1 := (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (pinch_ne_zero S W hw))).symm
  simpa only [ht',one_smul] using he'

/-- On each common spectral letter, the separated pair is now a scalar
multiple, whether or not the two original matrices commute. -/
theorem piece_ratio (S:Resolution D A) (V W:Operator D) (hv:A*W=V) (x:ℝ) :
    S.proj x*V*(S.proj x)ᴴ=(Real.exp x:ℂ) • (S.proj x*W*(S.proj x)ᴴ) := by
  rw [←hv,←Matrix.mul_assoc,S.rightEig,Matrix.smul_mul,Matrix.smul_mul]
end Release007.Induction.Oblique
#print axioms Release007.Induction.Oblique.stationary_splits
#print axioms Release007.Induction.Oblique.piece_ratio