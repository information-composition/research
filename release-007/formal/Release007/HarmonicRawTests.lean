import Release007.HarmonicAllDirections
import Release007.Analytic
/-! # Exact scope of the external strict normalized conversion theorem and the raw finite tests

Reference: Farooq, Fritz, Haapasalo & Tomamichel, *Matrix majorization in large samples*,
arXiv:2301.07353v2, Theorem 19 (139)–(142) and Remark 21 (147),
https://arxiv.org/html/2301.07353v2#Thm19 .
Probability vectors in their columns are rows here. A strict test is required on *all* exterior
directions, not merely pairwise directions. `NormalizedComparison` is a proposition, not an axiom
or a claimed Lean proof of the cited external theorem. -/
noncomputable section
open scoped Pointwise BigOperators
namespace Release007.StrictRaw
open Harmonic
variable {I X Y F:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype F]

def mass (p:Table I X) (i:I):ℝ:=∑x,p i x
def kl (p:Table I X) (i j:I):ℝ:=∑x,p i x*(Real.log (p i x)-Real.log (p j x))
def ray (D:ExteriorData I) (t:ℝ):I→ℝ:=Analytic.vertex D.apex+t • (ExteriorLayout.spike D.apex 1-D.w)
def Tropical (p:Table I X) (q:Table I Y):Prop:=
  ∀β∈exteriorDirections I,∀y,∃x,Graded.score β q y<Graded.score β p x
def ExteriorMoments (p:Table I X) (q:Table I Y):Prop:=
  ∀D:ExteriorData I,∀t>0,Analytic.moment q (ray D t)<Analytic.moment p (ray D t)
def Central (α:I→ℝ):Prop:=α∈stdSimplex ℝ I ∧ ∀i,α≠Analytic.vertex i

structure Tests (p:Table I X) (q:Table I Y):Prop where
  central:∀α,Central α → Analytic.moment p α<Analytic.moment q α
  exterior:ExteriorMoments p q
  tropical:Tropical p q
  entropy:∀i j,i≠j → kl q i j<kl p i j

def NormalizedComparison (I:Type) [Fintype I] [DecidableEq I]:Prop:=
  ∀(X Y:Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (p:Table I X) (q:Table I Y),
    Positive p → Positive q → Normalized p → Normalized q → Tests p q → FaithfulReplacement p q

def scale (c:I→ℝ) (p:Table I X):Table I X:=fun i x=>c i*p i x
def dot (α δ:I→ℝ):ℝ:=∑i,α i*δ i

theorem score_scale (c:I→ℝ) (p:Table I X) (hc:∀i,0<c i) (hp:Positive p) (β:I→ℝ) (x:X):
    Graded.score β (scale c p) x=dot β (fun i=>Real.log (c i))+Graded.score β p x:=by
  simp only [Graded.score,scale,dot,Real.log_mul (hc _).ne' (hp _ _).ne',mul_add,Finset.sum_add_distrib]

theorem moment_scale (c:I→ℝ) (p:Table I X) (hc:∀i,0<c i) (hp:Positive p) (α:I→ℝ):
    Analytic.moment (scale c p) α=Real.exp (dot α (fun i=>Real.log (c i)))*Analytic.moment p α:=by
  convert Analytic.moment_rowScale p hp α (fun i=>Real.log (c i)) using 1
  congr 1
  funext i x
  simp [scale,Real.exp_log (hc _)]

theorem pos_scale (c:I→ℝ) (p:Table I X) (hc:∀i,0<c i) (hp:Positive p):Positive (scale c p):=
  fun i x=>mul_pos (hc i) (hp i x)
theorem mass_scale (c:I→ℝ) (p:Table I X) (i:I):mass (scale c p) i=c i*mass p i:=by simp [mass,scale,Finset.mul_sum]
theorem mass_product (p:Table I X) (q:Table I F) (i:I):mass (product p q) i=mass p i*mass q i:=by
  simp [mass,product,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem kl_scale (c:I→ℝ) (p:Table I X) (hc:∀i,0<c i) (hp:Positive p) (i j:I):
    kl (scale c p) i j=c i*(kl p i j+mass p i*(Real.log (c i)-Real.log (c j))):=by
  simp only [kl,mass,scale,Real.log_mul (hc _).ne' (hp _ _).ne',Finset.sum_mul,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _;ring

theorem kl_product (p:Table I X) (q:Table I F) (hp:Positive p) (hq:Positive q) (i j:I):
    kl (product p q) i j=kl p i j*mass q i+mass p i*kl q i j:=by
  simp only [kl,mass,product,Fintype.sum_prod_type,Real.log_mul (hp _ _).ne' (hq _ _).ne',
    Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _;ring

theorem moment_product (p:Table I X) (q:Table I F) (hp:Positive p) (hq:Positive q) (α:I→ℝ):
    Analytic.moment (product p q) α=Analytic.moment p α*Analytic.moment q α:=by
  simp only [Analytic.moment,product,Fintype.sum_prod_type,Real.log_mul (hp _ _).ne' (hq _ _).ne',mul_add,
    Finset.sum_add_distrib,Real.exp_add,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem ext_scaled (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (c:I→ℝ) (hc:∀i,0<c i)
    (h:ExteriorMoments p q):ExteriorMoments (scale c p) (scale c q):=by
  intro D t ht
  rw [moment_scale _ _ hc hq,moment_scale _ _ hc hp]
  exact mul_lt_mul_of_pos_left (h D t ht) (Real.exp_pos _)
theorem tropical_scaled (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (c:I→ℝ) (hc:∀i,0<c i)
    (h:Tropical p q):Tropical (scale c p) (scale c q):=by
  intro β hβ y
  obtain ⟨x,hx⟩:=h β hβ y
  exact ⟨x,by rw [score_scale c q hc hq,score_scale c p hc hp];linarith⟩

end Release007.StrictRaw

