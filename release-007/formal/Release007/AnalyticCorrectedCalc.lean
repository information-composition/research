import Release007.AnalyticNormalization
import Release007.AnalyticC1
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! # Exact coordinate derivative of the mass-corrected moment ratio in (14)
The function being differentiated is the quotient of the actual corrected raw
tables on the affine exponent plane. No formal derivative parameters replace
the true row normalization. -/
noncomputable section
open Filter Polynomial
open scoped BigOperators unitInterval Topology
namespace Release007.Analytic
variable {D : Type*} [Fintype D] [DecidableEq D]

def cubePair (x : unitInterval) (y : Cube D) : Cube (Option D)
  | none => x | some i => y i

def sliceAlpha (v : D→ℝ) (t : ℝ) : Option (Option D)→ℝ
  | none => 1-t-∑j,v j | some none => t | some (some i) => v i

def sliceCube (v : D→ℝ) := fun i => logisticUnit (v i)
def dotSlice (b : Option (Option D)→ℝ) (v : D→ℝ) (t : ℝ) :=
  ∑j,sliceAlpha v t j*b j

omit [DecidableEq D] in
theorem slice_sum (v : D→ℝ) (t : ℝ) : ∑j,sliceAlpha v t j=1 := by
  simp only [Fintype.sum_option,sliceAlpha];ring

omit [DecidableEq D] in
theorem slice_deriv (v : D→ℝ) (b : Option (Option D)→ℝ) (t : ℝ) :
    HasDerivAt (dotSlice b v) (b (some none)-b none) t := by
  have h := ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).sub_const (∑j,v j)).mul_const (b none)).add
    (((hasDerivAt_id t).mul_const (b (some none))).add_const (∑i,v i*b (some (some i))))
  convert h using 1
  · funext x;simp [dotSlice,Fintype.sum_option,sliceAlpha]
  · ring

def logisticSlope (t : ℝ) := logistic t*(1-logistic t)

theorem logistic_hasDerivAt (t : ℝ) : HasDerivAt logistic (logisticSlope t) t := by
  have h := (Real.hasDerivAt_exp t).div ((hasDerivAt_const t (1:ℝ)).add (Real.hasDerivAt_exp t))
    (show (1:ℝ)+Real.exp t≠0 by positivity)
  convert h using 1
  dsimp [logisticSlope]
  rw [one_sub_logistic]
  unfold logistic
  field_simp;ring

theorem logisticSlope_bounds (t : ℝ) : 0≤logisticSlope t ∧ logisticSlope t≤1 := by
  have h : (0:ℝ)≤logistic t ∧ logistic t≤1 := (logisticUnit t).2
  unfold logisticSlope
  exact ⟨mul_nonneg h.1 (sub_nonneg.2 h.2),
    (mul_le_mul_of_nonneg_left (by linarith : 1-logistic t≤1) h.1).trans (by simpa using h.2)⟩

omit [Fintype D] [DecidableEq D] in
/-- A smooth scalar presentation of a joint cube continuous map supplies exactly
the same samples to both the moment normalization and the polynomial derivative. -/
theorem samples_of_slice (F : C(Cube (Option D),ℝ)) (f : ℝ→Cube D→ℝ)
    (he : ∀x y,F (cubePair x y)=f x y) (n : ℕ) :
    (fun m => F (nodes n m))=jointSamples n f := by
  funext m
  have h : nodes n m=cubePair (bernstein.z (m none)) (nodes n (fun i => m (some i))) := by
    funext i;cases i <;> rfl
  rw [h,he];rfl

def correctedSlice (n : ℕ) (F : C(Cube (Option D),ℝ)) (v : D→ℝ) (t : ℝ) :=
  moment (corrected (denominatorTable n) (sampledProfile n F)) (sliceAlpha v t) /
  moment (denominatorTable n) (sliceAlpha v t)

theorem correctedSlice_eq (n : ℕ) (F : C(Cube (Option D),ℝ)) (f : ℝ→Cube D→ℝ)
    (he : ∀x y,F (cubePair x y)=f x y) (hp : ∀x,0<F x) (v : D→ℝ) (t : ℝ) :
    correctedSlice n F v t = Real.exp (dotSlice (rowTilt n F) v t) *
        (rectPoly n f (sliceCube v)).eval (logistic t) := by
  rw [correctedSlice,corrected_ratio _ _ (positive_sampledTable _ _ fun m => hp (nodes _ m))]
  congr 1
  rw [←eq14 n _ (fun m => hp (nodes n m)) _ (slice_sum v t),samples_of_slice F f he]
  have h : (fun i : Option D => logistic (sliceAlpha v t (some i))) = coordinates (logistic t) (sliceCube v) := by
    funext i;cases i <;> rfl
  rw [h,tensor_eq_rectPoly]

theorem correctedSlice_hasDerivAt (n : ℕ) (F : C(Cube (Option D),ℝ)) (f : ℝ→Cube D→ℝ)
    (he : ∀x y,F (cubePair x y)=f x y) (hp : ∀x,0<F x) (v : D→ℝ) (t : ℝ) :
    HasDerivAt (correctedSlice n F v)
      (Real.exp (dotSlice (rowTilt n F) v t) *
        ((rowTilt n F (some none)-rowTilt n F none)*(rectPoly n f (sliceCube v)).eval (logistic t)
         +(rectPoly n f (sliceCube v)).derivative.eval (logistic t)*logisticSlope t)) t := by
  simp_rw [show correctedSlice n F v = fun x => Real.exp (dotSlice (rowTilt n F) v x) *
       (rectPoly n f (sliceCube v)).eval (logistic x) from funext (correctedSlice_eq n F f he hp v)]
  convert (slice_deriv v (rowTilt n F) t).exp.mul
     (((rectPoly n f (sliceCube v)).hasDerivAt (logistic t)).comp t (logistic_hasDerivAt t)) using 1 <;> simp only [Function.comp_apply] <;> ring

#print axioms correctedSlice_eq
#print axioms correctedSlice_hasDerivAt
end Release007.Analytic
