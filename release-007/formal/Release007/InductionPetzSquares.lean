import Release007.InductionRelativeRigidity

/-! Equality in the variational scalar resolvent forces the *actual*
rectangular Kraus branches to intertwine the generally non-Hermitian
Sylvester optimizers, with no assumed multiplicative-domain theorem. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

theorem cost_strict_zero (ha:A.PosDef) (hb:B.PosSemidef) {s:ℝ} (hs:0≤s) (Z:Operator D)
    (he:cost A B s Z Z=0) : Z=0 := by
  have l:=Complex.nonneg_iff.mp (traceProduct_nonneg ha.posSemidef (posSemidef_self_mul_conjTranspose Z)) |>.1
  have r:=Complex.nonneg_iff.mp (traceProduct_nonneg hb (posSemidef_conjTranspose_mul_self Z)) |>.1
  rw [cost_eq] at he
  have eq:(Z*Zᴴ*A).trace.re=0:=by linarith [mul_nonneg hs r]
  exact Matrix.self_mul_conjTranspose_eq_zero.mp ((re_traceProduct_zero_iff ha (posSemidef_self_mul_conjTranspose Z)).mp eq)

theorem optimizer_unique (a:Spec A) (b:Spec B) (ha:A.PosDef) (hb:B.PosSemidef) {s:ℝ} (hs:0≤s) (X:Operator D)
    (he:score A B s X=spValue a b s) : X=opt a b s := by
  let U:=opt a b s
  have hu:A*U+(s:ℂ) • (U*B)=B:=opt_eq a b hs
  have hr (Z:Operator D):cost A B s Z U=ip Z B:=by
    have hh:=congrArg (ip Z) hu;simpa only [cost,ip_add,ip_rsmul] using hh
  have eq:cost A B s (X-U) (X-U)=0 := by
    rw [cost_sub_left,cost_sub,cost_sub,cost_symmetric A B ha.isHermitian hb.isHermitian s U X,hr X,hr U]
    have hi:ip U B=spValue a b s:=ip_opt a b s
    unfold score at he;linarith
  exact sub_eq_zero.mp (cost_strict_zero ha hb hs _ eq)

section Families
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {M:Z→Type*} {N:W→Type*}
  [∀z,Fintype (M z)] [∀w,Fintype (N w)] [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]

theorem square_identity (K:KFamily M N V) (ht:tpFamily K) (Y:(w:W)→Operator (N w)) (z:Z) :
    (∑w,∑k,(Y w*K z w k-K z w k*pulled K Y z)ᴴ*(Y w*K z w k-K z w k*pulled K Y z))=
      pulled K (fun w=>(Y w)ᴴ*Y w) z-(pulled K Y z)ᴴ*pulled K Y z := by
  let X:=pulled K Y z
  have ee(w:W)(k:V):(Y w*K z w k-K z w k*X)ᴴ*(Y w*K z w k-K z w k*X)=
      (K z w k)ᴴ*((Y w)ᴴ*Y w)*K z w k-(K z w k)ᴴ*(Y w)ᴴ*K z w k*X - Xᴴ*((K z w k)ᴴ*Y w*K z w k)+Xᴴ*((K z w k)ᴴ*K z w k)*X := by
    simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc];abel
  change (∑w,∑k,(Y w*K z w k-K z w k*X)ᴴ*(Y w*K z w k-K z w k*X))=_
  simp_rw [ee]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [←Matrix.sum_mul,←Matrix.mul_sum]
  change pulled K (fun w=>(Y w)ᴴ*Y w) z - pulled K (fun w=>(Y w)ᴴ) z*X - Xᴴ*X+
    Xᴴ*(∑w,∑k,(K z w k)ᴴ*K z w k)*X=_
  rw [←pulled_star,ht,Matrix.mul_one];dsimp only [X];abel

theorem zero_right_gap (K:KFamily M N V) (ht:tpFamily K) (Y:(w:W)→Operator (N w))
    (B:(z:Z)→Operator (M z)) (hb:∀z,(B z).PosDef)
    (h:(∑z,((pulled K Y z)ᴴ*pulled K Y z*B z).trace.re)=∑w,((Y w)ᴴ*Y w*mapped K B w).trace.re) :
    ∀ z w k,Y w*K z w k=K z w k*pulled K Y z := by
  let F:=fun (z:Z)(w:W)(k:V)=>Y w*K z w k-K z w k*pulled K Y z
  let g:=fun z w k=>((F z w k)ᴴ*F z w k*B z).trace.re
  have hg(z w k):0≤g z w k:=(Complex.nonneg_iff.mp (traceProduct_nonneg (hb z).posSemidef (posSemidef_conjTranspose_mul_self _))).1
  have eq(z:Z):(∑w,∑k,g z w k)=(pulled K (fun w=>(Y w)ᴴ*Y w) z*B z).trace.re-((pulled K Y z)ᴴ*pulled K Y z*B z).trace.re := by
    have x:=congrArg (fun T:Operator (M z)=>(T*B z).trace.re) (square_identity K ht Y z)
    simpa only [g,F,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] using x
  have hz:(∑z,∑w,∑k,g z w k)=0 := by simp_rw [eq];rw [Finset.sum_sub_distrib,trace_re_dual,h,sub_self]
  have g2(z w:_):0≤∑k,g z w k:=Finset.sum_nonneg fun k _=>hg z w k
  have g1(z:Z):0≤∑w,∑k,g z w k:=Finset.sum_nonneg fun w _=>g2 z w
  intro z w k
  have z0:=(Finset.sum_eq_zero_iff_of_nonneg (fun z _=>g1 z)).mp hz z (Finset.mem_univ _)
  have w0:=(Finset.sum_eq_zero_iff_of_nonneg (fun w _=>g2 z w)).mp z0 w (Finset.mem_univ _)
  have k0:=(Finset.sum_eq_zero_iff_of_nonneg (fun k _=>hg z w k)).mp w0 k (Finset.mem_univ _)
  exact sub_eq_zero.mp <| Matrix.conjTranspose_mul_self_eq_zero.mp <| (re_traceProduct_zero_iff (hb z) (posSemidef_conjTranspose_mul_self _)).mp k0

theorem equality_intertwines_opt (K:KFamily M N V) (ht:tpFamily K) (A B:(z:Z)→Operator (M z))
    (C D:(w:W)→Operator (N w)) (ha:∀z,(A z).PosDef) (hb:∀z,(B z).PosDef)
    (hA:∀w,mapped K A w=C w) (hB:∀w,mapped K B w=D w)
    (a:(z:Z)→Spec (A z)) (b:(z:Z)→Spec (B z)) (c:(w:W)→Spec (C w)) (d:(w:W)→Spec (D w))
    (s:ℝ) (hs:0<s) (h:(∑z,spValue (a z) (b z) s)=∑w,spValue (c w) (d w) s) :
    ∀z w k,opt (c w) (d w) s*K z w k=K z w k*opt (a z) (b z) s := by
  let Y:=fun w=>opt (c w) (d w) s
  let X:=pulled K Y
  have hOut:(∑w,score (mapped K A w) (mapped K B w) s (Y w))=(∑z,spValue (a z) (b z) s):=by simp only [Y,hA,hB,attained _ _ hs.le,h]
  have hPull:=score_pull K ht A B (fun z=>(ha z).posSemidef) (fun z=>(hb z).posSemidef) s hs.le Y
  have hle(z):score (A z) (B z) s (X z)≤spValue (a z) (b z) s:=optimum _ _ (ha z).posSemidef (hb z).posSemidef hs.le _
  have he:(∑z,score (A z) (B z) s (X z))=∑z,spValue (a z) (b z) s:=le_antisymm (Finset.sum_le_sum (fun z _=>hle z)) (hOut ▸ hPull)
  have def0:(∑z,(spValue (a z) (b z) s-score (A z) (B z) s (X z)))=0:=by rw [Finset.sum_sub_distrib,he,sub_self]
  have xu(z):X z=opt (a z) (b z) s:=optimizer_unique _ _ (ha z) (hb z).posSemidef hs.le _ (sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun z _=>sub_nonneg.mpr (hle z))).mp def0 z (Finset.mem_univ _))).symm
  have heq:=hOut.trans he.symm
  have hleft:=trace_bound K ht (fun w=>(Y w)ᴴ) A (fun z=>(ha z).posSemidef)
  simp only [←pulled_star,conjTranspose_conjTranspose] at hleft
  have hright:=trace_bound K ht Y B (fun z=>(hb z).posSemidef)
  have hr:(∑z,((X z)ᴴ*X z*B z).trace.re)=∑w,((Y w)ᴴ*Y w*mapped K B w).trace.re := by
    simp only [score,cost_eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,X,ip_pull] at heq
    apply le_antisymm hright
    by_contra! hn
    have ht':=mul_lt_mul_of_pos_left hn hs
    linarith
  have ir:=zero_right_gap K ht Y B hb hr
  intro z w k
  exact (ir z w k).trans (congrArg (K z w k * ·) (xu z))

end Families
end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.equality_intertwines_opt