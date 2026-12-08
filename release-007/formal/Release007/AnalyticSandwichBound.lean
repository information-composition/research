import Release007.AnalyticQuantumPowerTools
/-! # The noncommuting matrix inequality underlying the exterior rate, (11)
The exact exponent is s-1. Constants exponential in the order are not hidden
in a norm-equivalence estimate. This proof works for arbitrary strictly
positive finite complex matrices and all real orders s>1. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

def sandwichCore (r : ℝ) (A B : Mat I) := B^(-r/2)*A*B^(-r/2)
def sandwichedMoment (s : ℝ) (A B : Mat I) : ℝ := ((sandwichCore ((s-1)/s) A B)^s).trace.re

theorem rpow_herm (A : Mat I) (r : ℝ) : (A^r).IsHermitian := (CFC.rpow_nonneg (a:=A) (y:=r)).posSemidef.1

theorem sandwichCore_pd {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) (r : ℝ) :
    (sandwichCore r A B).PosDef := by
  let C := B^(-r/2)
  have hc : IsUnit C := (hB.isStrictlyPositive.rpow (y:=-r/2)).isUnit
  have hC : Cᴴ=C := (rpow_herm B _).eq
  change (C*A*C).PosDef
  have H := hc.posDef_star_right_conjugate_iff.2 hA
  simpa only [star_eq_conjTranspose,hC] using H

/-- Pass from the sandwich B^(-r/2) A B^(-r/2) to
A^(1/2) B^(-r) A^(1/2) *inside a trace power only*. -/
theorem sandwich_trace_flip {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) (s r : ℝ) :
    ((sandwichCore r A B)^s).trace.re = ((A^((1:ℝ)/2)*B^(-r)*A^((1:ℝ)/2))^s).trace.re := by
  let K := A^((1:ℝ)/2)
  let C := B^(-r/2)
  have hK : Kᴴ=K := (rpow_herm _ _).eq
  have hC : Cᴴ=C := (rpow_herm _ _).eq
  have hKK : K*K=A := by
    dsimp only [K]
    rw [←CFC.rpow_add hA.isUnit,show (1:ℝ)/2+1/2=1 from by norm_num,CFC.rpow_one _ hA.posSemidef.nonneg]
  have hCC : C*C=B^(-r) := by
    dsimp only [C]
    rw [←CFC.rpow_add hB.isUnit,show -r/2+ -r/2 = -r from by ring]
  have hW : (C*K)ᴴ=K*C := by rw [conjTranspose_mul,hK,hC]
  have h₁ : (C*K)*(C*K)ᴴ=sandwichCore r A B := by
    rw [hW,←Matrix.mul_assoc,Matrix.mul_assoc C K K,hKK]
    rfl
  have h₂ : (C*K)ᴴ*(C*K)=K*B^(-r)*K := by
    rw [hW,←Matrix.mul_assoc,Matrix.mul_assoc K C C,hCC]
  rw [←h₁,←h₂]
  exact trace_rpow_wwstar (C*K) s

theorem inverse_relative_order {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {R r : ℝ}
    (hR : 0<R) (h : A≤R • B) (hr : r∈Icc (0:ℝ) 1) : B^(-r)≤R^r • A^(-r) := by
  have hRB : (R • B).PosDef := hB.smul hR
  have hi := pd_negative_antitone hA hRB h hr
  rw [pd_smul_rpow hB hR] at hi
  have z := smul_le_smul_of_nonneg_left hi (Real.rpow_pos_of_pos hR r).le
  simpa only [smul_smul,←Real.rpow_add hR,add_neg_cancel,Real.rpow_zero,one_smul] using z

/-- The core rate inequality in Eq. (11): if A≤R B, then the TRUE
sandwiched trace moment Q_s(A||B)≤R^(s-1) tr(A) for every real s>1. -/
theorem sandwichedMoment_upper {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {R s : ℝ}
    (hR : 0<R) (h : A≤R • B) (hs : 1<s) : sandwichedMoment s A B≤R^(s-1)*A.trace.re := by
  let r := (s-1)/s
  have hs₀ : 0<s := by linarith
  have hr : r∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hs₀.le,(div_le_one hs₀).2 (by linarith)⟩
  let K := A^((1:ℝ)/2)
  have hK : Kᴴ=K := (rpow_herm _ _).eq
  have HI := inverse_relative_order hA hB hR h hr
  let T := K*B^(-r)*K
  let T' := R^r • A^(1-r)
  have hu : K*(R^r • A^(-r))*K=T' := by
    dsimp only [K,T']
    rw [Matrix.mul_smul,Matrix.smul_mul,←CFC.rpow_add hA.isUnit,←CFC.rpow_add hA.isUnit]
    congr 2;ring
  have ht : T≤T' := by
    rw [←hu]
    change (K*(R^r • A^(-r))*K-K*B^(-r)*K).PosSemidef
    have H := (show (R^r • A^(-r)-B^(-r)).PosSemidef from HI).mul_mul_conjTranspose_same K
    rwa [hK,Matrix.mul_sub,Matrix.sub_mul] at H
  have hT : T.PosSemidef := by
    have H := (CFC.rpow_nonneg (a:=B) (y:=-r)).posSemidef.mul_mul_conjTranspose_same K
    rwa [hK] at H
  have hpow : (A^(1-r)).PosDef := (hA.isStrictlyPositive.rpow (y:=1-r)).posDef
  have hTP : T'.PosSemidef := (hpow.smul (Real.rpow_pos_of_pos hR r)).posSemidef
  have Hr : r*s=s-1 := div_mul_cancel₀ _ hs₀.ne'
  have H₀ : 1-r≠0 := by dsimp [r];intro h;field_simp [hs₀.ne'] at h;linarith
  have H₁ : (1-r)*s=1 := by rw [sub_mul,one_mul,Hr];ring
  have Hlast : (T'^s).trace.re = R^(s-1)*A.trace.re := by
    dsimp only [T']
    rw [pd_smul_rpow hpow (Real.rpow_pos_of_pos hR r),←Real.rpow_mul hR.le,Hr,
      CFC.rpow_rpow _ _ _ hA.isUnit H₀ hA.posSemidef.nonneg,H₁,CFC.rpow_one _ hA.posSemidef.nonneg,
      Matrix.trace_smul]
    simp
  rw [sandwichedMoment,sandwich_trace_flip hA hB,←Hlast]
  exact trace_rpow_mono hT hTP ht s hs.le

#print axioms sandwich_trace_flip
#print axioms sandwichedMoment_upper
end Release007.Analytic.QuantumHinge