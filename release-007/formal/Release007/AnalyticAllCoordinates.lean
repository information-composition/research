import Release007.AnalyticCoordinateTransport
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
/-! # All first derivatives of the same corrected finite Bernstein table -/
noncomputable section
set_option maxHeartbeats 950000
open Filter Set
open scoped Topology BigOperators
namespace Release007.Analytic
variable {D R J:Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype J]
def realCube (x:Cube D):D→ℝ:=fun i=>x i
def restriction (q:(D→ℝ)→ℝ) (hq:Continuous q):C(Cube D,ℝ):=
  ⟨fun x=>q (realCube x), hq.comp (continuous_pi fun i=>continuous_subtype_val.comp (continuous_apply i))⟩
def axisInput (e:Option R≃D) (s:ℝ) (y:Cube R) (i:D):ℝ:=
  (e.symm i).elim s (fun j=>y j)
def axisTangent (e:Option R≃D) (i:D):ℝ:=(e.symm i).elim 1 (fun _=>0)
theorem axisInput_deriv (e:Option R≃D) (s:ℝ) (y:Cube R):
    HasDerivAt (fun l=>axisInput e l y) (axisTangent e) s:=by
  apply hasDerivAt_pi.2;intro i
  cases h:e.symm i with
  | none=>simpa only [axisInput,axisTangent,h,Option.elim_none] using hasDerivAt_id s
  | some j=>simpa only [axisInput,axisTangent,h,Option.elim_some] using hasDerivAt_const s ((y j):ℝ)
theorem axisInput_cont (e:Option R≃D):Continuous (fun p:unitInterval×Cube R=>axisInput e p.1 p.2):=by
  apply continuous_pi;intro i
  cases h:e.symm i with
  | none=>simpa only [axisInput,h,Option.elim_none] using continuous_subtype_val.comp (continuous_fst (X:=unitInterval) (Y:=Cube R))
  | some j=>simpa only [axisInput,h,Option.elim_some] using continuous_subtype_val.comp ((continuous_apply j).comp (continuous_snd (X:=unitInterval) (Y:=Cube R)))

def nativeAlpha (e:Option R≃D) (v:R→ℝ) (t:ℝ):Option D→ℝ:=sliceAlpha v t ∘ e.optionCongr.symm
theorem native_to_slice (e:Option R≃D) (v:R→ℝ) (t:ℝ): nativeAlpha e v t ∘ e.optionCongr=sliceAlpha v t:=by
  funext i;change sliceAlpha v t (e.optionCongr.symm (e.optionCongr i))=sliceAlpha v t i;rw [e.optionCongr.symm_apply_apply]
theorem slice_is_native (e:Option R≃D) (n:ℕ) (F:C(Cube D,ℝ)) (v:R→ℝ):
    correctedSlice n (cubePull e F) v=fun t=>ratio n F (nativeAlpha e v t):=by
  funext t
  have H:=ratio_pull e n F (nativeAlpha e v t)
  rwa [native_to_slice] at H
theorem input_pair (e:Option R≃D) (x:unitInterval) (y:Cube R) :
    realCube (fun i=>cubePair x y (e.symm i))=axisInput e x y:=by
  funext i;dsimp [realCube,axisInput];cases e.symm i<;>rfl

/-- Every chart, every flag, and every derivative uses the canonical original
physical ratio. Smooth scalar q is a genuine ambient extension on the box. -/
theorem axis_approx (e:Option R≃D) (q:J→(D→ℝ)→ℝ) (hq:∀j,ContDiff ℝ (⊤:ℕ∞) (q j))
    (hp:∀j (x:Cube D),0<q j (realCube x))
    (hv:∀j (i:Option D),q j (fun k=>logistic (vertex i (some k)))=1)
    (A ε:ℝ) (hA:0≤A) (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,∀j:J,∀v:R→ℝ,∀t:ℝ,(∑i,|sliceAlpha v t i|)≤A →
      |ratio (n+1) (restriction (q j) (hq j).continuous) (nativeAlpha e v t)-q j (axisInput e (logistic t) (sliceCube v))|<ε ∧
      |deriv (fun s=>ratio (n+1) (restriction (q j) (hq j).continuous) (nativeAlpha e v s)) t -
        deriv (fun s=> q j (axisInput e (logistic s) (sliceCube v))) t|<ε :=by
  classical
  let F (j:J):=restriction (q j) (hq j).continuous
  let f (j:J) (t:ℝ) (y:Cube R):=q j (axisInput e t y)
  let g (j:J) (t:ℝ) (y:Cube R):=fderiv ℝ (q j) (axisInput e t y) (axisTangent e)
  have he j x y:cubePull e (F j) (cubePair x y)=f j x y:=by
    change q j (realCube (fun i=>cubePair x y (e.symm i)))=_
    rw [input_pair]
  have hP j (x:Cube (Option R)):0<cubePull e (F j) x:=hp j _
  have hV j (i:Option (Option R)):cubePull e (F j) (fun k=>logisticUnit (vertex i (some k)))=1:=by
    apply Eq.trans _ (hv j (e.optionCongr i));apply congrArg (q j);funext k
    change logistic (if some (e.symm k)=i then 1 else 0)=logistic (if some k=e.optionCongr i then 1 else 0)
    congr 1;split <;> rename_i h
    · rw [←h];simp
    · have hn:some k≠e.optionCongr i:=by
        intro hi;apply h;apply e.optionCongr.injective;simpa using hi
      rw [if_neg hn]
  have hd j t y:HasDerivAt (fun s=>f j s y) (g j t y) t:=
    ((hq j).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt _ (axisInput_deriv e t y)
  have hg j:Continuous (fun p:unitInterval×Cube R=>g j p.1 p.2):=
    (((hq j).continuous_fderiv (by simp)).comp (axisInput_cont e)).clm_apply continuous_const
  have H:=corrected_family_C1 (fun j=>cubePull e (F j)) f g he hP hV hd hg A ε hA hε
  filter_upwards [H] with n hn j v t h
  simpa only [slice_is_native] using (hn j).2.2 v t h

/-- Simultaneously for every coordinate j. One common grid degree and one
unmodified numerator per physical flag, with the other coordinates arbitrary. -/
theorem all_axes_approx (q:J→(D→ℝ)→ℝ) (hq:∀j,ContDiff ℝ (⊤:ℕ∞) (q j))
    (hp:∀j (x:Cube D),0<q j (realCube x))
    (hv:∀j (i:Option D),q j (fun k=>logistic (vertex i (some k)))=1)
    (A ε:ℝ) (hA:0≤A) (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,∀k:D,∀j:J,∀v:({i:D//i≠k}→ℝ),∀t:ℝ,(∑i,|sliceAlpha v t i|)≤A →
      |ratio (n+1) (restriction (q j) (hq j).continuous) (nativeAlpha (Equiv.optionSubtypeNe k) v t)-q j (axisInput (Equiv.optionSubtypeNe k) (logistic t) (sliceCube v))|<ε ∧
      |deriv (fun s=>ratio (n+1) (restriction (q j) (hq j).continuous) (nativeAlpha (Equiv.optionSubtypeNe k) v s)) t -
        deriv (fun s=> q j (axisInput (Equiv.optionSubtypeNe k) (logistic s) (sliceCube v))) t|<ε :=
  Filter.eventually_all.2 (fun k=>axis_approx (Equiv.optionSubtypeNe k) q hq hp hv A ε hA hε)

#print axioms all_axes_approx
end Release007.Analytic