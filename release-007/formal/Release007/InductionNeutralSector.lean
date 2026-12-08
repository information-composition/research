import Release007.InductionQuadraticEquality
import Release007.InductionEntropy
import Release007.InductionHeterogeneous
import Mathlib.Tactic.FieldSimp

/-! Exact factorwise neutrality in the physical grade sector implies branchwise
transport of unsymmetrized helper ratios.  This is the sector-level bridge to
the finite oblique grading and does not invoke quantum sufficiency as an axiom. -/
noncomputable section
namespace Release007.Graded
open Matrix Release007.Induction Release007.Induction.Quadratic
open scoped ComplexOrder BigOperators MatrixOrder
set_option maxHeartbeats 600000
variable {I G Z W X Y : Type*} [Fintype Z] [Fintype W]

def blockRatio (H:Flags I G) (i j:I) (f:Fin H.count) := H.block i f*(H.block j f)⁻¹

def scaleState (H:Flags I G) (s:Z→Fin H.count) (p:Table I Z) (i:I) (z:Z) :=
    (p i z:ℂ) • H.block i (s z)
def scaleRatio (H:Flags I G) (s:Z→Fin H.count) (p:Table I Z) (i j:I) (z:Z) :=
    ((p i z/p j z:ℝ):ℂ) • blockRatio H i j (s z)

theorem scale_row (H:Flags I G) (s:Z→Fin H.count) (p:Table I Z) (hp:Positive p) (i j:I) (z:Z) :
    scaleRatio H s p i j z * scaleState H s p j z=scaleState H s p i z := by
  have hid := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (H.faithful j (s z)).isUnit)
  simp only [scaleRatio,scaleState,blockRatio,Matrix.mul_assoc,hid,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,←Complex.ofReal_mul]
  congr 2
  field_simp [(hp j z).ne']

theorem scale_balanced (H:Flags I G) (s:Z→Fin H.count) (p:Table I Z) (hp:Positive p) (i j:I) (z:Z) :
    scaleRatio H s p i j z*scaleState H s p j z=scaleState H s p j z*(scaleRatio H s p i j z)ᴴ := by
  have herm (h:I) : (scaleState H s p h z).IsHermitian := by
    exact ((H.faithful h (s z)).smul (Complex.zero_lt_real.mpr (hp h z))).isHermitian
  have hstar := congrArg Matrix.conjTranspose (scale_row H s p hp i j z)
  rw [conjTranspose_mul,(herm j).eq,(herm i).eq] at hstar
  exact (scale_row H s p hp i j z).trans hstar.symm

/-- Flagwise physical weighted log-likelihood atoms, as all scalar tests. -/
def NeutralTests (H:Flags I G) (s:Z→Fin H.count) (t:W→Fin H.count) (p:Table I Z) (q:Table I W)
    (i j:I) := ∀F:Fin H.count→ℝ→ℝ,(∑z,F (s z) (logRatio (p i) (p j) z)*p i z)=
       ∑w,F (t w) (logRatio (q i) (q j) w)*q i w

private theorem test_decompose {A:Type*} [Fintype A] [AddCommGroup G] [DecidableEq G]
    (H:Flags I G) (i j:I) (g:G) (F:Fin H.count→ℝ→ℝ) (v:Table I A) (l:A→G) :
      (∑ z:Occ l H.grade g,F z.1.2 (logRatio (v i) (v j) z.1.1)*v i z.1.1)=
      ∑ c:Fin H.count,∑x:{x:A//l x=g-H.grade c}, F c (logRatio (v i) (v j) x.1)*v i x.1 := by
  classical
  rw [occ_sum_flag (V:=fun (x:A) (c:Fin H.count)=>F c (logRatio (v i) (v j) x)*v i x)]
  apply Finset.sum_congr rfl
  intro c _
  have hh := Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset A))
      (fun x:A=>F c (logRatio (v i) (v j) x)*v i x) (p:=fun x=>l x=g-H.grade c)
  simpa only [Finset.sum_filter,Finset.subtype_univ] using hh.symm

theorem physical_neutral_tests [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
    (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (i j:I) (g:G)
    (hn:∀ c,∀v:ℝ, fiberMass (fun x:{x:X//a x=g-H.grade c}=>P i x.1)
      (fun x=>logRatio (P i) (P j) x.1) v =
      fiberMass (fun y:{y:Y//b y=g-H.grade c}=>Q i y.1) (fun y=>logRatio (Q i) (Q j) y.1) v) :
    NeutralTests H (fun z:Occ a H.grade g=>z.1.2) (fun w:Occ b H.grade g=>w.1.2)
      (fun h z=>P h z.1.1) (fun h w=>Q h w.1.1) i j := by
  classical
  intro F
  change (∑ z:Occ a H.grade g,F z.1.2 (logRatio (P i) (P j) z.1.1)*P i z.1.1)=
      ∑ w:Occ b H.grade g,F w.1.2 (logRatio (Q i) (Q j) w.1.1)*Q i w.1.1
  rw [test_decompose H i j g F P a,test_decompose H i j g F Q b]
  exact Finset.sum_congr rfl fun c _=>eq_sum_test_of_fiberMass _ _ _ _ (hn c) (F c)

theorem physical_quad_value (H:Flags I G) (s:Z→Fin H.count) (p:Table I Z) (hp:Positive p) (i j:I) (z:Z) :
   (scaleRatio H s p i j z*scaleState H s p j z*(scaleRatio H s p i j z)ᴴ).trace.re =
    (Real.exp (logRatio (p i) (p j) z) * (H.block i (s z)*(blockRatio H i j (s z))ᴴ).trace.re) * p i z := by
  rw [scale_row H s p hp]
  simp only [scaleRatio,scaleState,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,logRatio,Real.exp_log (div_pos (hp i z) (hp j z))]
  ring

/-- The input hypothesis is the actual finite scalar neutral-atom test, never
a channel recovery or a matrix intertwining assumption. Each original Kraus
branch has the claimed log-likelihood-ratio shift, with either side nonnormal. -/
theorem neutral_ratio_shift (H:Flags I G) (s:Z→Fin H.count) (t:W→Fin H.count) (p:Table I Z) (q:Table I W)
    (hp:Positive p) (hq:Positive q) (i j:I) {r:ℕ} (K:HKraus H s t r) (hc:HTNI H s t K)
    (he:HReturn H s t p q K) (hn:NeutralTests H s t p q i j) :
    ∀ z w k,blockRatio H i j (t w)*K z w k =
      (Real.exp (logRatio (p i) (p j) z - logRatio (q i) (q j) w):ℂ) • (K z w k*blockRatio H i j (s z)) := by
  have mass := hn (fun c _=>traceTable H i c)
  have htp := tp_of_heterogeneous_row_tight H s t p q K hc he i (hp i)
    (by simpa only [mul_comm] using mass)
  have row (h:I) : ∀w,mapped K (scaleState H s p h) w=scaleState H t q h w := by
    intro w
    simpa only [mapped,scaleState,Matrix.mul_smul,Matrix.smul_mul] using he h w
  have row2 (w:W) : mapped K (fun z=>scaleRatio H s p i j z*scaleState H s p j z) w=
      scaleRatio H t q i j w*scaleState H t q j w := by simp only [scale_row H _ _ hp,scale_row H _ _ hq,row]
  have diag := hn (fun c v=>Real.exp v * (H.block i c*(blockRatio H i j c)ᴴ).trace.re)
  have inter := quadratic_equality_intertwines K htp (scaleState H s p j) (scaleRatio H s p i j) (scaleState H t q j) (scaleRatio H t q i j)
      (fun z=>(H.faithful j (s z)).smul (Complex.zero_lt_real.mpr (hp j z))) (scale_balanced H s p hp i j)
      (row j) row2 (scale_balanced H t q hq i j)
      (by simpa only [physical_quad_value H s p hp,physical_quad_value H t q hq] using diag)
  intro z w k
  have h := inter z w k
  simp only [scaleRatio,Matrix.smul_mul,Matrix.mul_smul] at h
  have hy : (q i w/q j w:ℝ)≠0 := (div_pos (hq i w) (hq j w)).ne'
  have h' := congrArg (fun M => (((q i w/q j w)⁻¹:ℝ):ℂ) • M) h
  simp only [smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ hy,Complex.ofReal_one,one_smul] at h'
  rw [Real.exp_sub,logRatio,logRatio,Real.exp_log (div_pos (hp i z) (hp j z)),Real.exp_log (div_pos (hq i w) (hq j w))]
  simpa only [div_eq_inv_mul] using h'

end Release007.Graded
#print axioms Release007.Graded.neutral_ratio_shift
#print axioms Release007.Graded.physical_neutral_tests