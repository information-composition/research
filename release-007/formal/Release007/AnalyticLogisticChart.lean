import Release007.AnalyticAllCoordinates
import Release007.AnalyticSmoothExtension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # A single logistic chart for actual physical words and every Bernstein coordinate -/
noncomputable section
set_option maxHeartbeats 650000
open Set Filter
open scoped BigOperators Topology
namespace Release007.Analytic.Chart
variable {D I:Type} [Fintype D] [Fintype I]
def logit (x:ℝ):=Real.log x-Real.log (1-x)
theorem logistic_inside (t:ℝ):logistic t∈Ioo (0:ℝ) 1:=by
  unfold logistic
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩
theorem left_logistic (t:ℝ):logit (logistic t)=t:=by
  rw [logit,one_sub_logistic,logistic,Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_div one_ne_zero (by positivity),Real.log_exp,Real.log_one];ring
theorem inv_contDiff {x:ℝ} (h:x∈Ioo (0:ℝ) 1):ContDiffAt ℝ (⊤:ℕ∞) logit x:=
  ((contDiffAt_id).log h.1.ne').sub ((contDiffAt_const.sub contDiffAt_id).log (sub_ne_zero.2 h.2.ne'))
def affine (x:D→ℝ):Option D→ℝ
  | none=>1-∑i,x i
  | some i=>x i
def encode (e:Option D≃I) (α:I→ℝ) (i:D):=logistic (α (e (some i)))
def decode (e:Option D≃I) (x:D→ℝ):I→ℝ:=affine (logit ∘ x) ∘ e.symm
theorem decode_encode (e:Option D≃I) {α:I→ℝ} (h:∑i,α i=1):decode e (encode e α)=α:=by
  have sum:(α (e none)) + ∑j,α (e (some j))=1:=by
    have s:=(e.sum_comp α).trans h
    simpa only [Fintype.sum_option] using s
  funext j;obtain ⟨o,rfl⟩:=e.surjective j
  simp only [decode,Function.comp_apply,e.symm_apply_apply];cases o with
  | none=>simp only [affine,Function.comp_apply,encode,left_logistic];linarith
  | some j=>exact left_logistic _
theorem decoded_sum (e:Option D≃I) (x:D→ℝ):∑i,decode e x i=1:=by
  rw [show (∑i,decode e x i)=∑j:Option D,affine (logit ∘ x) j from e.symm.sum_comp _,Fintype.sum_option]
  simp [affine]
theorem encode_cont (e:Option D≃I):Continuous (encode e):=by
  apply continuous_pi;intro j
  have e':Continuous (fun x:I→ℝ=>Real.exp (x (e (some j)))):=Real.continuous_exp.comp (continuous_apply _)
  exact e'.div (continuous_const.add e') (fun x=>by positivity)
def boxOpen (D:Type):Set (D→ℝ):={x|∀i,x i∈Ioo (0:ℝ) 1}
theorem box_open : IsOpen (boxOpen D):=by
  have e:boxOpen D=⋂i:D,(fun x:D→ℝ=>x i) ⁻¹' Ioo 0 1:=by ext x;simp [boxOpen]
  rw [e];exact isOpen_iInter_of_finite (fun i=>isOpen_Ioo.preimage (continuous_apply i))
theorem encode_inside (e:Option D≃I) (α:I→ℝ):encode e α∈boxOpen D:=fun i=>logistic_inside _
theorem decode_smooth (e:Option D≃I) {x:D→ℝ} (h:x∈boxOpen D):ContDiffAt ℝ (⊤:ℕ∞) (decode e) x:=by
  apply contDiffAt_pi.2;intro k
  obtain ⟨o,rfl⟩:=e.surjective k
  have cu (i:D):ContDiffAt ℝ (⊤:ℕ∞) (fun y:D→ℝ=>logit (y i)) x:=(inv_contDiff (h i)).comp x (contDiffAt_apply ℝ ℝ i x)
  cases o with
  | none=>simpa only [decode,Function.comp_apply,e.symm_apply_apply,affine] using
      (contDiffAt_const (c:=(1:ℝ))).sub (ContDiffAt.sum (s:=Finset.univ) (fun i _=>cu i))
  | some j=>simpa only [decode,Function.comp_apply,e.symm_apply_apply,affine] using cu j
#print axioms decode_encode
#print axioms decode_smooth
end Release007.Analytic.Chart