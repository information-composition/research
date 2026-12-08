import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! §6.1–2: noncancellation at *every* vertex, hence exact Laurent Newton-hull
multiplication, including signed coefficients. Works for any injective additive
embedding of the grade group into a real vector space; no lexicographic order,
generic direction, or cancellation-free coefficient hypothesis is used. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators Pointwise
open Set

variable {G E R : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
  [Semiring R] [NoZeroDivisors R]

def coordSupport (e : G →+ E) (p : AddMonoidAlgebra R G) : Set E :=
  e '' (p.support : Set G)

def newtonHull (e : G →+ E) (p : AddMonoidAlgebra R G) : Set E :=
  convexHull ℝ (coordSupport e p)

private theorem coordSupport_finite (e : G →+ E) (p : AddMonoidAlgebra R G) :
    (coordSupport e p).Finite := p.support.finite_toSet.image e

private theorem coordSupport_mul_subset (e : G →+ E) (p q : AddMonoidAlgebra R G) :
    coordSupport e (p*q) ⊆ coordSupport e p + coordSupport e q := by
  classical
  rintro v ⟨g,hg,rfl⟩
  have hs := AddMonoidAlgebra.support_mul p q hg
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hs
  exact ⟨e a,⟨a,ha,rfl⟩,e b,⟨b,hb,rfl⟩,(map_add e a b).symm⟩

/-- At an extreme Minkowski vertex cancellations cannot happen even with signs:
any two decompositions of the vertex would make it the midpoint of the opposite
corners of a parallelogram of supported grade sums. -/
theorem extreme_coordSupport_mul (e : G →+ E) (hinj : Function.Injective e)
    (p q : AddMonoidAlgebra R G) :
    (convexHull ℝ (coordSupport e p + coordSupport e q)).extremePoints ℝ ⊆ coordSupport e (p*q) := by
  classical
  intro v hv
  obtain ⟨x,hx,y,hy,hv'⟩ := extremePoints_convexHull_subset hv
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  subst v
  have hunique : UniqueAdd p.support q.support a b := by
    intro c d hc hd hcd
    have hgeom : e c + e d = e a + e b := by simpa only [map_add] using congrArg e hcd
    have hexpr : (e c + e b) + (e a + e d) = (e a + e b) + (e a + e b) := by
      calc
        _ = (e c + e d) + (e a + e b) := by abel
        _ = _ := by rw [hgeom]
    have hseg : e a+e b ∈ openSegment ℝ (e c+e b) (e a+e d) := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      rw [← smul_add,hexpr,smul_add,← add_smul]
      norm_num
    have hleft := (mem_extremePoints_iff_left.mp hv).2 (e c+e b)
      (subset_convexHull ℝ _ ⟨e c,⟨c,hc,rfl⟩,e b,⟨b,hb,rfl⟩,rfl⟩) (e a+e d)
      (subset_convexHull ℝ _ ⟨e a,⟨a,ha,rfl⟩,e d,⟨d,hd,rfl⟩,rfl⟩) hseg
    have hca := hinj (add_right_cancel hleft)
    exact ⟨hca,add_left_cancel (hca ▸ hcd)⟩
  refine ⟨a+b,Finsupp.mem_support_iff.mpr ?_,map_add e a b⟩
  rw [AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd hunique]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Eq. (30): complete Newton-polytope multiplication for finite-support
graded Laurent polynomials. Also holds for an empty support on either side. -/
theorem newtonHull_mul (e : G →+ E) (hinj : Function.Injective e) (p q : AddMonoidAlgebra R G) :
    newtonHull e (p*q) = newtonHull e p + newtonHull e q := by
  classical
  unfold newtonHull
  rw [← convexHull_add]
  apply Set.Subset.antisymm (convexHull_mono (coordSupport_mul_subset e p q))
  let S := coordSupport e p + coordSupport e q
  have hfin : S.Finite := (coordSupport_finite e p).add (coordSupport_finite e q)
  have heq := closure_convexHull_extremePoints hfin.isCompact_convexHull (convex_convexHull ℝ S)
  change convexHull ℝ S ⊆ _
  rw [← heq]
  apply closure_minimal _ (coordSupport_finite e (p*q)).isClosed_convexHull
  apply convexHull_mono
  exact extreme_coordSupport_mul e hinj p q

end Release007.Induction

#print axioms Release007.Induction.extreme_coordSupport_mul
#print axioms Release007.Induction.newtonHull_mul