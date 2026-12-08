import Release007.AnalyticCorrectedC1
import Mathlib.Logic.Equiv.Option
/-! # One physical Bernstein numerator for every coordinate chart
The rectangular Bernstein construction and row-mass correction commute exactly
with coordinate permutations. Permuting the differentiated coordinate does NOT
produce a new table, even before passing to limits. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace Release007.Analytic
variable {D E J L I K:Type*} [DecidableEq D] [DecidableEq E]
def gridPush (e:D≃E) (n:ℕ):Grid D n≃Grid E n:=e.arrowCongr (Equiv.refl _)
@[simp] theorem push_apply (e:D≃E) (n:ℕ) (m:Grid D n) (j:E) : gridPush e n m j=m (e.symm j):=rfl
def cubePull (e:D≃E) (F:C(Cube E,ℝ)):C(Cube D,ℝ):=F.comp ⟨fun x i=>x (e.symm i),continuous_pi (fun i=>continuous_apply _)⟩
def ratio [Fintype D] (n:ℕ) (F:C(Cube D,ℝ)) (α:Option D→ℝ):=
  moment (corrected (denominatorTable n) (sampledProfile n F)) α /moment (denominatorTable n) α

theorem gridWeight_push [Fintype D] [Fintype E] (e:D≃E) (n:ℕ) (m:Grid D n):
    gridWeight n (gridPush e n m)=gridWeight n m:= e.symm.prod_comp (fun k:D=>(n.choose (m k).val:ℝ))
theorem gridExp_push (e:D≃E) (n:ℕ) (m:Grid D n) (i:Option D) :
    gridExp n (gridPush e n m) (e.optionCongr i)=gridExp n m i:=by
  cases i with
  | none=>rfl
  | some j=>change ((m (e.symm (e j))).val:ℝ)=(m j).val;rw [e.symm_apply_apply]
theorem denom_pull [Fintype D] [Fintype E] (e:D≃E) (n:ℕ) (i:Option D) (m:Grid D n):
    denominatorTable n i m=denominatorTable n (e.optionCongr i) (gridPush e n m):=by
  simp only [denominatorTable,atom,gridWeight_push,gridExp_push]
theorem sample_pull [Fintype D] [Fintype E] (e:D≃E) (n:ℕ) (F:C(Cube E,ℝ)) (i:Option D) (m:Grid D n):
    sampledProfile n (cubePull e F) i m=sampledProfile n F (e.optionCongr i) (gridPush e n m):=by
  simp only [sampledProfile,sampledTable,atom,gridWeight_push,gridExp_push];rfl

theorem mass_pull [Fintype L] [Fintype J] (f:L≃J) (P:I→J→ℝ) (i:I):
    mass (fun i l=>P i (f l)) i=mass P i:=f.sum_comp _
theorem corrected_pull [Fintype L] [Fintype J] (e:D≃E) (f:L≃J) (S T:E→J→ℝ) (i:D) (l:L):
    corrected (fun a b=>S (e a) (f b)) (fun a b=>T (e a) (f b)) i l=corrected S T (e i) (f l):=by
  unfold corrected shift mass
  rw [f.sum_comp (S (e i)),f.sum_comp (T (e i))]
theorem moment_pull [Fintype D] [Fintype E] [Fintype L] [Fintype J] (e:D≃E) (f:L≃J) (P:E→J→ℝ) (α:E→ℝ):
    moment (fun a b=>P (e a) (f b)) (α ∘ e)=moment P α:=by
  simp only [moment,Function.comp_apply]
  calc
    _ = ∑l,Real.exp (∑a:E,α a*Real.log (P a (f l))):=by
      apply Finset.sum_congr rfl;intro l _
      exact congrArg Real.exp (e.sum_comp (fun a=>α a*Real.log (P a (f l))))
    _ = _ :=f.sum_comp (fun l:J=>Real.exp (∑a,α a*Real.log (P a l)))
theorem ratio_pull [Fintype D] [Fintype E] (e:D≃E) (n:ℕ) (F:C(Cube E,ℝ)) (α:Option E→ℝ):
    ratio n (cubePull e F) (α ∘ e.optionCongr)=ratio n F α:=by
  let d:=gridPush e n
  let ei:=e.optionCongr
  have ds:denominatorTable (I:=D) n=fun i m=>denominatorTable n (ei i) (d m):=funext fun i=>funext (denom_pull e n i)
  have ss:sampledProfile n (cubePull e F)=fun i m=>sampledProfile n F (ei i) (d m):=funext fun i=>funext (sample_pull e n F i)
  unfold ratio
  rw [ds,ss]
  have cp:corrected (fun i m=>denominatorTable n (ei i) (d m)) (fun i m=>sampledProfile n F (ei i) (d m))=
      fun i m=>corrected (denominatorTable n) (sampledProfile n F) (ei i) (d m):=funext fun i=>funext fun m=>corrected_pull ei d _ _ i m
  rw [cp]
  exact congrArg₂ (· / ·) (moment_pull ei d _ α) (moment_pull ei d _ α)

#print axioms ratio_pull
end Release007.Analytic