import Release007.InductionFFHTData
/-! An exact kernel on histograms gives one on full words: forget the
source ordering, perform the common type-class map, and uniformly
randomize the output inside its finite histogram fiber. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
variable {I X Y A B:Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def grouped (p:Table I X) (s:X→A):Table I A:=fun i a=>∑x,if s x=a then p i x else 0
def fiberCount (o:Y→B) (b:B):ℕ:=((Finset.univ:Finset Y).filter (fun y=>o y=b)).card
theorem fiber_pos (o:Y→B) (sur:Function.Surjective o) (b:B):0<fiberCount o b:=by
  obtain ⟨y,hy⟩:=sur b
  exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
theorem uniform_fiber (q:Table I Y) (o:Y→B) (flat:∀i y z,o y=o z→q i y=q i z) (i:I) (y:Y):
    grouped q o i (o y)=(fiberCount o (o y):ℝ)*q i y:=by
  change (∑z,if o z=o y then q i z else 0)=_
  calc
    _=∑z,if o z=o y then q i y else 0:=by
      apply Finset.sum_congr rfl;intro z _;by_cases h:o z=o y <;>simp [h,flat i z y]
    _= _:=by simp [←Finset.sum_filter,fiberCount]
theorem grouped_mul (p:Table I X) (s:X→A) (f:A→ℝ) (i:I):
    (∑a,grouped p s i a*f a)=∑x,p i x*f (s x):=by
  unfold grouped;simp only [Finset.sum_mul,ite_mul,zero_mul];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro x _;simp
theorem lift_grouped (p:Table I X) (q:Table I Y) (s:X→A) (o:Y→B) (sur:Function.Surjective o)
    (flat:∀i y z,o y=o z→q i y=q i z)
    (map:∃K:A→B→ℝ,Stochastic K ∧ Converts (grouped p s) (grouped q o) K):
    ∃K:X→Y→ℝ,Stochastic K ∧ Converts p q K:=by
  obtain ⟨K,ss,conv⟩:=map
  let u(b:B)(y:Y):ℝ:=if o y=b then 1/(fiberCount o b:ℝ) else 0
  have pos(b:B):0<(fiberCount o b:ℝ):=by exact_mod_cast fiber_pos o sur b
  have re(b:B):∑y,u b y=1:=by
    dsimp [u];rw [←Finset.sum_filter];simp only [Finset.sum_const,nsmul_eq_mul,one_div]
    exact mul_inv_cancel₀ (pos b).ne'
  let L(x:X)(y:Y):ℝ:=K (s x) (o y)/(fiberCount o (o y):ℝ)
  have e(x:X)(y:Y):L x y=∑b,K (s x) b*u b y:=by simp [u,L,mul_ite,div_eq_mul_inv]
  refine ⟨L,⟨fun x y=>div_nonneg (ss.1 _ _) (pos _).le,?_⟩,?_⟩
  · intro x;simp_rw [e];rw [Finset.sum_comm];simp only [←Finset.mul_sum,re,mul_one,ss.2]
  · intro i y
    change (∑x,p i x*(K (s x) (o y)/(fiberCount o (o y):ℝ)))=_
    simp only [←mul_div_assoc,←Finset.sum_div]
    rw [←grouped_mul p s (fun a=>K a (o y)) i,conv i (o y),uniform_fiber _ _ flat]
    field_simp [(pos (o y)).ne']
end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.lift_grouped