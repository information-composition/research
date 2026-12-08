import Release007.AnalyticCompactProfile
import Release007.HarmonicGluingBank
/-! # The abstract sample values are an ACTUAL finite common physical SampleBank
No denominator or physical table is allowed to change chart when a different
partial derivative or physical flag is tested. -/
noncomputable section
set_option maxHeartbeats 850000
open Filter Set
open scoped BigOperators Topology
namespace Release007.Graded
open Analytic Analytic.Chart
variable {D I C:Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
def physicalBank (e:Option D≃I) (n:ℕ) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x):SampleBank I C where
  F:=Grid D n
  den i:=denominatorTable n (e.symm i)
  positive i:=positive_denominatorTable n (e.symm i)
  sample c m:=F c (nodes n m)
  sample_pos c m:=hp _ _

theorem grid_sample_row (n:ℕ) (f:C(Cube D,ℝ)) (i:Option D) (m:Grid D n):
    f (nodes n m)*denominatorTable n i m=sampledProfile n f i m:=by
  unfold sampledProfile sampledTable denominatorTable atom;ring

theorem physical_numerator (e:Option D≃I) (n:ℕ) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x) (c:C) (i:I) (m:Grid D n):
    (physicalBank e n F hp).numerators.row c i m=corrected (denominatorTable n) (sampledProfile n (F c)) (e.symm i) m:=by
  change corrected (fun i=>denominatorTable n (e.symm i)) (fun i m=>F c (nodes n m)*denominatorTable n (e.symm i) m) i m=_
  have eq:(fun i:I=>fun m=>F c (nodes n m)*denominatorTable n (e.symm i) m)=fun i m=>sampledProfile n (F c) (e.symm i) m:=
    funext fun i=>funext fun m=>grid_sample_row n (F c) (e.symm i) m
  rw [eq];rfl
theorem physical_bias (e:Option D≃I) (n:ℕ) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x) (c:C) (i:I):
    (physicalBank e n F hp).bias c i=rowTilt n (F c) (e.symm i):=by
  change shift (fun i=>denominatorTable n (e.symm i)) (fun i m=>F c (nodes n m)*denominatorTable n (e.symm i) m) i=_
  have eq:(fun i:I=>fun m=>F c (nodes n m)*denominatorTable n (e.symm i) m)=fun i m=>sampledProfile n (F c) (e.symm i) m:=
    funext fun i=>funext fun m=>grid_sample_row n (F c) (e.symm i) m
  rw [eq];rfl

theorem moment_rows {U V L:Type*} [Fintype U] [Fintype V] [Fintype L] (e:U≃V) (p:U→L→ℝ) (α:V→ℝ):
    Analytic.moment (fun i=>p (e.symm i)) α=Analytic.moment p (α ∘ e):=by
  unfold Analytic.moment
  apply Finset.sum_congr rfl;intro l _
  apply congrArg Real.exp
  have x:=(e.sum_comp (fun i:V=>α i*Real.log (p (e.symm i) l))).symm
  simpa only [e.symm_apply_apply,Function.comp_apply] using x

theorem physical_ratio (e:Option D≃I) (n:ℕ) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x) (c:C) (α:I→ℝ):
    (physicalBank e n F hp).ratio c α=Analytic.ratio n (F c) (α ∘ e):=by
  let Z:=physicalBank e n F hp
  have a:α=(α ∘ e) ∘ e.symm:=by ext j;simp
  have E:Z.numerators.row c =fun i m=>corrected (denominatorTable n) (sampledProfile n (F c)) (e.symm i) m:=by
    funext i m;exact physical_numerator e n F hp c i m
  unfold SampleBank.ratio Analytic.ratio
  rw [E]
  exact congrArg₂ (·/·) (moment_rows e (corrected (denominatorTable n) (sampledProfile n (F c))) α) (moment_rows e (denominatorTable n) α)

theorem bank_small (e:Option D≃I) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x)
    (hv:∀c (i:Option D),F c (fun k=>logisticUnit (vertex i (some k)))=1):
    ∀ᶠ n:ℕ in atTop,(physicalBank e n F hp).small:=by
  have H c:∀ᶠ n:ℕ in atTop,∑j,|rowTilt n (F c) j|<1:=(tilt_total_tendsto (F c) (hp c) (hv c)).eventually_lt_const one_pos
  filter_upwards [Filter.eventually_all.2 H] with n hn c i
  rw [physical_bias]
  exact (Finset.single_le_sum (f:=fun j=>|rowTilt n (F c) j|) (fun j _=>abs_nonneg _) (Finset.mem_univ _)).trans (hn c).le

theorem bank_value (e:Option D≃I) (F:C→C(Cube D,ℝ)) (hp:∀c x,0<F c x)
    (hv:∀c (i:Option D),F c (fun k=>logisticUnit (vertex i (some k)))=1)
    {A η:ℝ} (ha:0≤A) (he:0<η):
    ∀ᶠ n:ℕ in atTop,∀c:C,∀α:I→ℝ,(∑j,α j)=1→(∑j,|α j|)≤A →
      |(physicalBank e n F hp).ratio c α-F c (fun j=>logisticUnit (α (e (some j))))|<η:=by
  filter_upwards [corrected_uniform F hp hv A ha η he] with n h c α hs hn
  rw [physical_ratio]
  exact h c (α ∘ e) ((e.sum_comp α).trans hs) ((e.sum_comp (fun j=>|α j|)).le.trans hn)

#print axioms bank_value
#print axioms bank_small
end Release007.Graded