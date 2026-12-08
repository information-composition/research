import Release007.InductionPetzHalf

/-! Recovery in equality of finite-dimensional Umegaki DPI. The same
explicit TP Kraus family works for every active state when the first
argument B of D(B || A) is a common faithful reference. No recovery map,
modular equality, or Petz sufficiency theorem is assumed. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 850000
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {M:Z→Type*} {N:W→Type*}
  [∀z,Fintype (M z)] [∀w,Fintype (N w)] [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]
variable {B:(z:Z)→Operator (M z)} {D:(w:W)→Operator (N w)}

def recovery (K:KFamily M N V) (b:(z:Z)→Spec (B z)) (d:(w:W)→Spec (D w)) : KFamily N M V :=
  fun w z k=>sqrtS (b z)*(K z w k)ᴴ*invS (d w)

theorem recovery_tp (K:KFamily M N V) (b:(z:Z)→Spec (B z)) (d:(w:W)→Spec (D w))
    (hb:∀w,mapped K B w=D w):tpFamily (recovery K b d) := by
  intro w
  have term(z:Z)(k:V) : (recovery K b d w z k)ᴴ*recovery K b d w z k=
      invS (d w)*(K z w k*B z*(K z w k)ᴴ)*invS (d w) := by
    calc _=invS (d w)*(K z w k*(sqrtS (b z)*sqrtS (b z))*(K z w k)ᴴ)*invS (d w) := by
            simp only [recovery,conjTranspose_mul,conjTranspose_conjTranspose,(sqrtS_sa _).eq,(invS_sa _).eq,Matrix.mul_assoc]
         _=_:=by rw [sqrtS_sq]
  simp_rw [term]
  simp_rw [←Matrix.sum_mul,←Matrix.mul_sum]
  change invS (d w)*mapped K B w*invS (d w)=1
  rw [hb,invS_raw]

theorem recover_square (K:KFamily M N V) (ht:tpFamily K) (b:(z:Z)→Spec (B z)) (d:(w:W)→Spec (D w))
    {A:(z:Z)→Operator (M z)} {C:(w:W)→Operator (N w)} (a:(z:Z)→Spec (A z)) (c:(w:W)→Spec (C w))
    (h:∀z w k,sqrtS (c w)*invS (d w)*K z w k=K z w k*(sqrtS (a z)*invS (b z))) :
    ∀z,mapped (recovery K b d) C z=A z := by
  intro z
  let L:=sqrtS (a z)*invS (b z)
  have term(w:W)(k:V) : recovery K b d w z k*C w*(recovery K b d w z k)ᴴ =
      sqrtS (b z)*(Lᴴ*((K z w k)ᴴ*K z w k)*L)*sqrtS (b z) := by
    calc _=sqrtS (b z)*((sqrtS (c w)*invS (d w)*K z w k)ᴴ*(sqrtS (c w)*invS (d w)*K z w k))*sqrtS (b z) := by
            have eq:=congrArg (fun T:Operator (N w)=>recovery K b d w z k*T*(recovery K b d w z k)ᴴ) (sqrtS_sq (c w)).symm
            apply eq.trans
            simp only [recovery,conjTranspose_mul,conjTranspose_conjTranspose,(sqrtS_sa _).eq,(invS_sa _).eq,Matrix.mul_assoc]
         _=_:=by rw [h];simp only [L,conjTranspose_mul,Matrix.mul_assoc]
  unfold mapped
  simp_rw [term]
  simp_rw [←Matrix.sum_mul,←Matrix.mul_sum]
  have inner:(∑w,∑k,Lᴴ*((K z w k)ᴴ*K z w k)*L)=Lᴴ*(∑w,∑k,(K z w k)ᴴ*K z w k)*L:=by simp only [Matrix.sum_mul,Matrix.mul_sum]
  rw [inner,ht,Matrix.mul_one]
  calc _=(sqrtS (b z)*invS (b z))*(sqrtS (a z)*sqrtS (a z))*(invS (b z)*sqrtS (b z)):=by
          simp only [L,conjTranspose_mul,(sqrtS_sa _).eq,(invS_sa _).eq,Matrix.mul_assoc]
       _=A z:=by rw [sqrtS_invS,invS_sqrtS,sqrtS_sq,Matrix.one_mul,Matrix.mul_one]

theorem recover_reference (K:KFamily M N V) (ht:tpFamily K) (b:(z:Z)→Spec (B z)) (d:(w:W)→Spec (D w)):
    ∀z,mapped (recovery K b d) D z=B z := recover_square K ht b d b d (by
      intro z w k;simp only [sqrtS_invS,Matrix.one_mul,Matrix.mul_one])

/-- Equality in D(B || A), with B fixed, yields recovery of A by the fixed
reference map, not a separate state-specific recovery. -/
theorem recover_target (K:KFamily M N V) (ht:tpFamily K) {A:(z:Z)→Operator (M z)} {C:(w:W)→Operator (N w)}
    (ha:∀z,(A z).PosDef) (hb:∀z,(B z).PosDef) (hd:∀w,(D w).PosDef) (hA:∀w,mapped K A w=C w) (hB:∀w,mapped K B w=D w)
    (a:(z:Z)→Spec (A z)) (b:(z:Z)→Spec (B z)) (c:(w:W)→Spec (C w)) (d:(w:W)→Spec (D w))
    (h:(∑z,Graded.rawKL (B z) (A z))=∑w,Graded.rawKL (D w) (C w)) :
    ∀z,mapped (recovery K b d) C z=A z := by
  apply recover_square K ht b d a c
  simpa only [multiplier_half] using modular_lift K ht A B C D ha hb hd hA hB a b c d h (fun x=>Real.exp (x/2))

/-- Existential common channel, only to hide spectral-frame implementation.
The recovery Kraus count remains exactly the forward count. -/
theorem common_petz (K:KFamily M N V) (ht:tpFamily K) (B:(z:Z)→Operator (M z)) (D:(w:W)→Operator (N w))
    (hb:∀z,(B z).PosDef) (hd:∀w,(D w).PosDef) (hB:∀w,mapped K B w=D w):
    ∃R:KFamily N M V,tpFamily R ∧ (∀z,mapped R D z=B z) ∧
    ∀(A:(z:Z)→Operator (M z)) (C:(w:W)→Operator (N w)), (∀z,(A z).PosDef)→(∀w,(C w).PosDef)→
      (∀w,mapped K A w=C w)→((∑z,Graded.rawKL (B z) (A z))=∑w,Graded.rawKL (D w) (C w))→∀z,mapped R C z=A z := by
  let b:=fun z=>canonical _ (hb z)
  let d:=fun w=>canonical _ (hd w)
  exact ⟨recovery K b d,recovery_tp K b d hB,recover_reference K ht b d,fun A C ha hc hA h=>
    recover_target K ht ha hb hd hA hB (fun z=>canonical _ (ha z)) b (fun w=>canonical _ (hc w)) d h⟩

end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.common_petz