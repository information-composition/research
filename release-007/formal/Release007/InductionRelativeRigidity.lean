import Release007.InductionRelativeDPI
import Release007.InductionStieltjes
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Equality in ordered Umegaki data processing forces the complete finite
signed relative-modular spectral measure to vanish. A direct elementary proof
for finite TP maps, not an assumed reversal/recovery theorem. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix Quadratic
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 750000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def law (a:Spec A) (b:Spec B):ℝ→₀ℝ:=∑j,∑i,Finsupp.single (loc a b i j) (weight a b i j)
def test (f:ℝ→ℝ) : (ℝ→₀ℝ)→ₗ[ℝ]ℝ := Finsupp.linearCombination ℝ f

theorem test_law (a:Spec A) (b:Spec B) (f:ℝ→ℝ):test f (law a b)=∑j,∑i,weight a b i j*f (loc a b i j) := by
  simp only [test,law,map_sum,Finsupp.linearCombination_single,smul_eq_mul]

theorem law_mass (a:Spec A) (b:Spec B):test (fun _=>1) (law a b)=B.trace.re := by simpa [test_law] using (mass_sum a b).symm
theorem law_log (a:Spec A) (b:Spec B) (hb:B.IsHermitian):test (fun x=>-x) (law a b)=Graded.rawKL B A := by
  rw [test_law,rawKL_sum a b hb]
theorem law_resolvent (a:Spec A) (b:Spec B) (s:ℝ):
    test (fun x=>1/(s+Real.exp x)) (law a b)=spValue a b s := by
  have hh(i j:D):Real.exp (loc a b i j)=ratio a b i j:=Real.exp_log (div_pos (a.pos i) (b.pos j))
  simp only [test_law,hh,spValue,div_eq_mul_inv,one_mul]

theorem test_mass (e:ℝ→₀ℝ):Stieltjes.mass e=test (fun _=>1) e := by
  simp only [test,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_one,Stieltjes.mass]
theorem test_negLog (e:ℝ→₀ℝ):Stieltjes.negLog e=test (fun x=>-x) e := by rfl
theorem test_resolvent (e:ℝ→₀ℝ) (s:ℝ):Stieltjes.resolvent e s=test (fun x=>1/(s+Real.exp x)) e := by
  simp only [test,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,Stieltjes.resolvent,div_eq_mul_inv,one_mul]

section Families
variable {Z W V:Type*} [Fintype Z] [Fintype W] [Fintype V] {M:Z→Type*} {N:W→Type*}
  [∀z,Fintype (M z)] [∀w,Fintype (N w)] [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]

/-- The order is deliberately B || A, whereas the grade is log(a/b) with
weight b. Rectangular Kraus TPs and both exact output rows are all that is
needed in addition to strict positivity of the raw matrices. -/
theorem kl_dpi_and_rigidity (K:KFamily M N V) (ht:tpFamily K) (A B:(z:Z)→Operator (M z))
    (C D:(w:W)→Operator (N w)) (ha:∀z,(A z).PosDef) (hb:∀z,(B z).PosDef) (hd:∀w,(D w).PosDef)
    (hA:∀w,mapped K A w=C w) (hB:∀w,mapped K B w=D w)
    (a:(z:Z)→Spec (A z)) (b:(z:Z)→Spec (B z)) (c:(w:W)→Spec (C w)) (d:(w:W)→Spec (D w)):
    (∑w,Graded.rawKL (D w) (C w)) ≤ ∑z,Graded.rawKL (B z) (A z) ∧
    ((∑z,Graded.rawKL (B z) (A z))=(∑w,Graded.rawKL (D w) (C w)) ↔
      (∑z,law (a z) (b z))=∑w,law (c w) (d w)) := by
  let e:ℝ→₀ℝ := (∑z,law (a z) (b z))-(∑w,law (c w) (d w))
  have mass0:Stieltjes.mass e=0 := by
    have tr:=congrArg Complex.re (trace_budget K ht B)
    simp only [hB,Complex.re_sum] at tr
    simp only [e,test_mass,map_sub,map_sum,law_mass,tr,sub_self]
  have resol(s:ℝ)(hs:0≤s):0≤Stieltjes.resolvent e s := by
    simp only [e,test_resolvent,map_sub,map_sum,law_resolvent,sub_nonneg]
    exact spectral_resolvent_dpi K ht A B C D (fun z=>(ha z).posSemidef) (fun z=>(hb z).posSemidef) hA hB a b c d s hs
  have evalLog:Stieltjes.negLog e=(∑z,Graded.rawKL (B z) (A z))-(∑w,Graded.rawKL (D w) (C w)) := by
    simp only [e,test_negLog,map_sub,map_sum,law_log _ _ (hb _).isHermitian,law_log _ _ (hd _).isHermitian]
  by_cases he:e=0
  · have hz:Stieltjes.negLog e=0:=by rw [he,test_negLog,map_zero]
    have eq:=sub_eq_zero.mp (evalLog.symm.trans hz)
    exact ⟨eq.ge,⟨fun _=>sub_eq_zero.mp he,fun _=>eq⟩⟩
  · have hh:=Stieltjes.negative_log_strict e mass0 he resol
    rw [evalLog,sub_pos] at hh
    exact ⟨hh.le,⟨fun h=>False.elim (hh.ne h.symm),fun h=>False.elim (he (sub_eq_zero.mpr h))⟩⟩

end Families
end Release007.Induction.Relative
#print axioms Release007.Induction.Relative.kl_dpi_and_rigidity