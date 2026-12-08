import Release007.HarmonicRawTests
import Release007.FFHTEntropy

/-! Strict forward KL payoff margin from the actual central moment tests.
The output witness may be chosen strictly positive. -/
noncomputable section
open Set Finset
open scoped BigOperators Pointwise

namespace Release007.StrictRaw.FFHT

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

def faithfulSimplex (X : Type) [Fintype X] : Set (X → ℝ) :=
  {u | u ∈ stdSimplex ℝ X ∧ ∀ x,0<u x}

theorem faithfulSimplex_convex (X : Type) [Fintype X] :
    Convex ℝ (faithfulSimplex X) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_stdSimplex ℝ X hu.1 hv.1 ha hb hab,?_⟩
  intro x
  change 0<a*u x+b*v x
  by_cases h : a=0
  · rw [h,zero_mul,zero_add]
    exact mul_pos (by linarith) (hv.2 x)
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (hu.2 x))
      (mul_nonneg hb (hv.2 x).le)

theorem faithful_row {A : Type} [Fintype A] (p : Table I A)
    (hp : Positive p) (hn : Normalized p) (i : I) :
    p i ∈ faithfulSimplex A :=
  ⟨⟨fun x=>(hp i x).le,hn i⟩,hp i⟩

theorem vertex_simplex {A : Type} [Fintype A] [DecidableEq A] (i : A) :
    Analytic.vertex i ∈ stdSimplex ℝ A := by
  constructor
  · intro x
    by_cases h : x=i <;> simp [Analytic.vertex,h]
  · simp [Analytic.vertex]

theorem vertex_expect {A : Type} [Fintype A] [DecidableEq A] (i : A) (f : A→ℝ) :
    expected (Analytic.vertex i) f = f i := by
  simp [expected,Analytic.vertex,ite_mul]

theorem partition_eq_moment {A : Type} [Fintype A] (p : Table I A) (w : I→ℝ) :
    partitionFunction p w = Analytic.moment p w := rfl

theorem relEntropy_eq_kl {A : Type} [Fintype A] (p : Table I A) (i j : I) :
    relEntropy (p i) (p j) = kl p i j := rfl

theorem source_rows_distinct (p : Table I X) (q : Table I Y)
    (hp : Positive p) (hq : Positive q) (np : Normalized p) (nq : Normalized q)
    (tests : Tests p q) {i j : I} (hij : i≠j) : p i≠p j := by
  intro h
  have hnon := relEntropy_nonneg (faithful_row q hq nq i).1 (faithful_row q hq nq j).1 (hq j)
  have H := tests.entropy i j hij
  rw [←relEntropy_eq_kl,←relEntropy_eq_kl,h,relEntropy_self] at H
  rw [relEntropy_eq_kl] at hnon
  -- H is the strict contradiction, with its unevaluated target relEntropy.
  change 0 ≤ relEntropy (q i) (q j) at hnon
  linarith

def forwardPay (p : Table I X) (q : Table I Y) (u : X→ℝ) (v : Y→ℝ) (j : I) : ℝ :=
  relEntropy u (p j) - relEntropy v (q j)

theorem forwardPay_cont_left (p : Table I X) (q : Table I Y) (v : Y→ℝ) (j : I) :
    Continuous (fun u : X→ℝ => forwardPay p q u v j) :=
  (relEntropy_continuous (p j)).sub continuous_const

theorem forwardPay_cont_right (p : Table I X) (q : Table I Y) (u : X→ℝ) (j : I) :
    Continuous (fun v : Y→ℝ => forwardPay p q u v j) :=
  continuous_const.sub (relEntropy_continuous (q j))

/-- If a source distribution is not any true source row, there is a faithful
target distribution with strictly smaller KL divergence to every target row. -/
theorem forward_strict [Nonempty I] [Nonempty X] [Nonempty Y]
    (p : Table I X) (q : Table I Y) (hp : Positive p) (hq : Positive q)
    (np : Normalized p) (nq : Normalized q) (tests : Tests p q)
    (u : X→ℝ) (hu : u∈stdSimplex ℝ X) (hne : ∀ i, u≠p i) :
    ∃ v∈faithfulSimplex Y, ∀ j,0<forwardPay p q u v j := by
  classical
  let i0 : I := Classical.choice (inferInstance : Nonempty I)
  apply strict_feasible_of_weighted (faithfulSimplex Y) ⟨q i0,faithful_row q hq nq i0⟩
  · intro j
    refine ⟨faithfulSimplex_convex Y,?_⟩
    intro v hv w hw a b ha hb hab
    have H := (relEntropy_convex (q j)).2 hv.1 hw.1 ha hb hab
    change relEntropy (a • v+b • w) (q j) ≤
      a*relEntropy v (q j)+b*relEntropy w (q j) at H
    change a*(relEntropy u (p j)-relEntropy v (q j)) +
      b*(relEntropy u (p j)-relEntropy w (q j)) ≤
      relEntropy u (p j)-relEntropy (a • v+b • w) (q j)
    have hconst : a*relEntropy u (p j)+b*relEntropy u (p j)=relEntropy u (p j) := by
      rw [←add_mul,hab,one_mul]
    linarith
  · intro a ha
    by_cases hcen : Central a
    · let v := gibbs q a
      refine ⟨v,⟨gibbs_simplex q a,gibbs_pos q a⟩,?_⟩
      simp only [forwardPay,mul_sub,Finset.sum_sub_distrib]
      rw [weighted_relEntropy p a ha.2 u hu,
        weighted_relEntropy q a ha.2 v (gibbs_simplex q a)]
      change 0 < relEntropy u (gibbs p a)-Real.log (partitionFunction p a) -
        (relEntropy (gibbs q a) (gibbs q a)-Real.log (partitionFunction q a))
      rw [relEntropy_self]
      have hZ : partitionFunction p a<partitionFunction q a:=by
        rw [partition_eq_moment,partition_eq_moment]
        exact tests.central a hcen
      have hlog := Real.log_lt_log (partition_pos p a) hZ
      have hK := relEntropy_nonneg hu (gibbs_simplex p a) (gibbs_pos p a)
      linarith
    · have hv : ∃ i,a=Analytic.vertex i := by
        by_contra h
        exact hcen ⟨ha,fun i e=>h ⟨i,e⟩⟩
      obtain ⟨i,rfl⟩ := hv
      refine ⟨q i,faithful_row q hq nq i,?_⟩
      simp only [Analytic.vertex,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,forwardPay,relEntropy_self,sub_zero]
      exact relEntropy_pos hu (faithful_row p hp np i).1 (hp i) (hne i)

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.source_rows_distinct
#print axioms Release007.StrictRaw.FFHT.forward_strict
