import Release007.InductionFFHTClassify
import Release007.InductionFFHTLift
import Release007.InductionFFHTFilling
import Release007.AnalyticExterior
/-! Polynomial counting costs versus a genuinely exponential ordered-KL surplus,
    and exact lifting from histograms to the desired unaggregated experiment. -/
noncomputable section
open Filter
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]

theorem exp_le_tolerance (I Y:Type) [Fintype I] [Fintype Y] [DecidableEq Y] {g:ℝ} (gp:0<g):
    ∀ᶠ n:ℕ in atTop,Real.exp (-(n:ℝ)*g)≤tolerance I (TypeClass Y n):=by
  let D:=Fintype.card Y
  let C:ℝ:=256*(1+(Fintype.card I:ℝ))
  obtain ⟨T,_,h⟩:=Analytic.poly_exp_uniform D (show 0≤C by dsimp [C];positivity) zero_lt_one gp
  filter_upwards [eventually_ge_atTop ⌈T⌉₊] with n hn
  have nt:T≤(n:ℝ):=(Nat.le_ceil T).trans (by exact_mod_cast hn)
  have bound:C*(1+(n:ℝ))^D<Real.exp ((n:ℝ)*g):=by
    simpa only [add_zero,mul_zero,Real.exp_zero,mul_one,zero_add,one_mul] using h _ nt 0 0 (by linarith only [gp])
  have size:(Fintype.card (TypeClass Y n):ℝ)≤(1+(n:ℝ))^D:=by
    rw [add_comm 1];exact_mod_cast typeClass_card_le (X:=Y) n
  have one:1≤(1+(n:ℝ))^D:=one_le_pow₀ (by linarith [(Nat.cast_nonneg n:0≤(n:ℝ))])
  have cost:128*(1+(Fintype.card I:ℝ))*(1+(Fintype.card (TypeClass Y n):ℝ))≤C*(1+(n:ℝ))^D:=by
    calc
      _ ≤ 128*(1+(Fintype.card I:ℝ))*(2*(1+(n:ℝ))^D):=by
        apply mul_le_mul_of_nonneg_left (by linarith only [size,one]);positivity
      _ = _:=by dsimp [C];ring
  rw [show -(n:ℝ)*g= -((n:ℝ)*g) by ring,Real.exp_neg,tolerance,one_div]
  exact inv_anti₀ (by positivity) (cost.trans bound.le)

theorem TypicalWidth.eventually_cross {p:Table I X} {q:Table I Y} (W:TypicalWidth p q)
    (hp:Positive p) (hq:Positive q) (np:Normalized p):
    ∀ᶠ n:ℕ in atTop,∀i k,i≠k→∀y∈W.target n k,
       classMass (classLaw p n) (W.cls n) i k*classLaw q n k y≤tolerance I (TypeClass Y n)*classLaw q n i y:=by
  filter_upwards [eventually_ge_atTop 1,exp_le_tolerance I Y W.gp] with n hn fade
  intro i k ne y hy
  exact (W.cross_class hp hq np (by omega) i k ne y hy).trans (mul_le_mul_of_nonneg_right fade (classLaw_pos q hq n i y).le)

theorem power_of_type_reserve [Nonempty I] (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (np:Normalized p) (nq:Normalized q) (n:ℕ) (R:TypeReserve (classLaw p n) (classLaw q n)):
    Experiment.Markov ((⟨X,inferInstance,p⟩:Experiment I).power n) ((⟨Y,inferInstance,q⟩:Experiment I).power n):=by
  apply lift_grouped (tensor p n) (tensor q n) (realizedType n) (realizedType n) (realizedType_surjective n)
    (fun i _ _ h=>tensor_eq_of_same_type q n i h)
  exact finite_filling (classLaw p n) (classLaw q n) (classLaw_pos p hp n) (classLaw_pos q hq n)
    (classLaw_normalized p np n) (classLaw_normalized q nq n) R

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.TypicalWidth.eventually_cross
#print axioms Release007.StrictRaw.FFHT.power_of_type_reserve