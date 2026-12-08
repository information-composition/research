import Release007.InductionFFHTData
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! A simple compact separation argument replaces a black-box Brouwer theorem
in the finite algebraic index-filling step. The attainable affine row-class set
is convex, so it suffices to hit all coordinate orthants about the target. -/
noncomputable section
open scoped BigOperators
open Set
namespace Release007.StrictRaw.FFHT
theorem orthant_fill {D:Type} [Fintype D] (S:Set (D→ℝ)) (closed:IsClosed S) (conv:Convex ℝ S)
    (q:D→ℝ) (hit:∀g:D→Bool,∃v∈S,∀d,(g d=true→q d≤v d) ∧ (g d=false→v d≤q d)):q∈S:=by
  classical
  by_contra hn
  obtain ⟨L,a,hi,goal⟩:=geometric_hahn_banach_closed_point conv closed hn
  let c(d:D):=L (Pi.single d (1:ℝ))
  have rep(v:D→ℝ):L v=∑d,v d*c d:=by
    have dec:v=∑d,v d • (Pi.single d (1:ℝ):D→ℝ):=by funext j;simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs=>rw [dec,map_sum]
    simp only [map_smul,smul_eq_mul,c]
  let flag(d:D):Bool:=decide (0≤c d)
  obtain ⟨v,hv,h⟩:=hit flag
  have bound:L q≤L v:=by
    rw [rep,rep];apply Finset.sum_le_sum;intro d _
    by_cases sign:0≤c d
    · exact mul_le_mul_of_nonneg_right ((h d).1 (by simp [flag,sign])) sign
    · exact mul_le_mul_of_nonpos_right ((h d).2 (by simp [flag,sign])) (le_of_not_ge sign)
  linarith only [bound,hi v hv,goal]

variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq Y]
def output (p:Table I X):(X→Y→ℝ)→ₗ[ℝ](I×Y→ℝ) where
  toFun K z:=∑x,p z.1 x*K x z.2
  map_add' v w:=by funext z;simp [mul_add,Finset.sum_add_distrib]
  map_smul' r v:=by funext z;simp [←Finset.mul_sum,mul_left_comm]

def rowTotal (K:X→Y→ℝ) (x:X):ℝ:=∑y,K x y
def admitted (s:X→Option I):Set (X→Y→ℝ):=
  Icc 0 (fun _ _=>4) ∩ {K|(∀x,s x=none→ rowTotal K x=1) ∧ ∀x z,s x=s z→ rowTotal K x=rowTotal K z}

theorem cont_row (x:X):Continuous (fun K:X→Y→ℝ=>rowTotal K x):=by unfold rowTotal;fun_prop
theorem compact_admitted (s:X→Option I):IsCompact (admitted (Y:=Y) s):=by
  have one:IsClosed {K:X→Y→ℝ|∀x,s x=none→ rowTotal K x=1}:=by
    simp only [setOf_forall]
    apply isClosed_iInter;intro x;apply isClosed_iInter;intro _
    exact isClosed_eq (cont_row x) continuous_const
  have two:IsClosed {K:X→Y→ℝ|∀x z,s x=s z→ rowTotal K x=rowTotal K z}:=by
    simp only [setOf_forall]
    apply isClosed_iInter;intro x;apply isClosed_iInter;intro z;apply isClosed_iInter;intro _
    exact isClosed_eq (cont_row x) (cont_row z)
  exact isCompact_Icc.inter_right (one.inter two)

theorem row_mix (K V:X→Y→ℝ) (a b:ℝ) (x:X):
    rowTotal (a • K+b • V) x=a*rowTotal K x+b*rowTotal V x:=by
  simp [rowTotal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]
theorem convex_admitted (s:X→Option I):Convex ℝ (admitted (Y:=Y) s):=by
  apply (convex_Icc _ _).inter
  intro K k V v a b pa pb hab
  refine ⟨?_,?_⟩
  · intro x hx;rw [row_mix,k.1 x hx,v.1 x hx,mul_one,mul_one,hab]
  · intro x z h;rw [row_mix,row_mix,k.2 x z h,v.2 x z h]

/-- Produce one *exact* kernel with the admitted class row budgets. Their final
normalization follows separately from strict diagonal dominance. -/
theorem exact_admitted (p:Table I X) (q:Table I Y) (s:X→Option I)
    (near:∀g:I×Y→Bool,∃K∈admitted s,∀i y,(g (i,y)=true→q i y≤∑x,p i x*K x y) ∧
      (g (i,y)=false→(∑x,p i x*K x y)≤q i y)):
    ∃K∈admitted s,Converts p q K:=by
  let A:=(output p) '' admitted (Y:=Y) s
  have mem:(fun z:I×Y=>q z.1 z.2)∈A:=by
    apply orthant_fill A ((compact_admitted s).image (output p).continuous_of_finiteDimensional).isClosed
      ((convex_admitted s).linear_image (output p))
    intro f;obtain ⟨K,adm,bnd⟩:=near f
    exact ⟨_,⟨K,adm,rfl⟩,fun z=>bnd z.1 z.2⟩
  obtain ⟨K,adm,eq⟩:=mem
  exact ⟨K,adm,fun i y=>congrFun eq (i,y)⟩
end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.exact_admitted