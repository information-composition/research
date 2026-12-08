import Release007.InductionNewton
import Release007.InductionLattice

/-! §§6.2–6.3, eq. (33). The finite constraint is defined from the physical grade
support and the old helper support, not a list of vertices/certificates supplied by
a caller. We find one finite nonempty padding simultaneously, independent of the
coefficients and the selected set. A vertex hit in any eroded selected grade is
valid and detects *every* signed product with the stated supports. -/
noncomputable section
namespace Release007.Induction
open Set
open scoped BigOperators Pointwise

def latticeEmbed (d : Type*) : (d → ℤ) →+ (d → ℝ) where
  toFun := latticeReal
  map_zero' := by ext; simp [latticeReal]
  map_add' x y := by ext; simp [latticeReal]

theorem latticeEmbed_injective {d : Type*} : Function.Injective (latticeEmbed d) := by
  intro a b h
  funext j
  have hh := congrFun h j
  change ((a j : ℤ) : ℝ) = ((b j : ℤ) : ℝ) at hh
  exact_mod_cast hh

def latticeVertices {d : Type*} (D : Finset (d → ℤ)) : Finset (d → ℤ) := by
  classical
  exact D.filter fun x => latticeReal x ∈ (convexHull ℝ (latticeReal '' (D : Set (d → ℤ)))).extremePoints ℝ

theorem mem_latticeVertices {d : Type*} (D : Finset (d → ℤ)) (x : d → ℤ) :
    x ∈ latticeVertices D ↔
      latticeReal x ∈ (convexHull ℝ (latticeReal '' (D : Set (d → ℤ)))).extremePoints ℝ := by
  classical
  rw [latticeVertices,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    obtain ⟨y,hy,he⟩ := extremePoints_convexHull_subset h
    have he' : y=x := latticeEmbed_injective he
    exact ⟨he' ▸ hy,h⟩

/-- In particular the exact convex hull of a finite lattice set is spanned by its
integral extreme points, including when it is empty or nongenerating. -/
theorem lattice_convexHull_vertices {d : Type*} (D : Finset (d → ℤ)) :
    convexHull ℝ (latticeReal '' (latticeVertices D : Set (d → ℤ))) =
      convexHull ℝ (latticeReal '' (D : Set (d → ℤ))) := by
  let S := latticeReal '' (D : Set (d → ℤ))
  have hext : (convexHull ℝ S).extremePoints ℝ = latticeReal '' (latticeVertices D : Set (d → ℤ)) := by
    ext z
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := extremePoints_convexHull_subset h
      exact ⟨v,(mem_latticeVertices D v).mpr h,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact (mem_latticeVertices D v).mp hv
  have hf := D.finite_toSet.image (latticeReal (d:=d))
  have hv := (latticeVertices D).finite_toSet.image (latticeReal (d:=d))
  have hm := closure_convexHull_extremePoints hf.isCompact_convexHull (convex_convexHull ℝ S)
  rw [hext,hv.isClosed_convexHull.closure_eq] at hm
  exact hm

variable {d j : Type*} [DecidableEq (d → ℤ)] [DecidableEq j]

/-- Literally (33): one nonempty shift works for every specified physical defect
support against a common helper (mass/pair/active supports may all be included).
Vertices are computed geometrically from the two supports. -/
theorem simultaneous_newton_vertex_padding (J : Finset j) (A : j → Finset (d → ℤ))
    (C : Finset (d → ℤ)) :
    ∃ S : Finset (d → ℤ),S.Nonempty ∧ ∀ i∈J,(A i + C)+S ⊆ latticeVertices (A i+C)+S := by
  apply cyclic_absorption_simultaneous
  intro i _ x hx
  apply lattice_cycleCert_of_mem_convexHull
  rw [lattice_convexHull_vertices]
  exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩

theorem latticeReal_sum_support (A C : Finset (d → ℤ)) :
    latticeReal '' ((A+C : Finset (d → ℤ)) : Set (d → ℤ)) =
      latticeReal '' (A : Set (d → ℤ)) + latticeReal '' (C : Set (d → ℤ)) := by
  change (latticeEmbed d) '' _ = (latticeEmbed d) '' _ + (latticeEmbed d) '' _
  rw [Finset.coe_add,Set.image_add]

/-- Cross-ray uniformity of the actual vertex certificate. The two polynomials and
even their coefficient semiring may vary after fixing A and C. -/
theorem every_lattice_vertex_detects {R : Type*} [Semiring R] [NoZeroDivisors R]
    (p q : AddMonoidAlgebra R (d → ℤ)) {v : d → ℤ} (hv : v∈latticeVertices (p.support+q.support)) :
    (p*q) v ≠ 0 := by
  have h := (mem_latticeVertices _ _).mp hv
  rw [latticeReal_sum_support] at h
  obtain ⟨g,hg,he⟩ := extreme_coordSupport_mul (latticeEmbed d) latticeEmbed_injective p q h
  exact Finsupp.mem_support_iff.mp ((latticeEmbed_injective he : g=v) ▸ hg)

/-- One valid old vertex for a padded defect detects the coefficients of all
admissible products simultaneously (even over different semirings). -/
theorem selected_newton_padding (J : Finset j) (A : j → Finset (d → ℤ)) (C : Finset (d → ℤ)) :
    ∃ S : Finset (d → ℤ), S.Nonempty ∧ ∀ (U : Set (d → ℤ)) (t : d → ℤ), t∈erosion U S →
      ∀ i∈J,t∈(A i+C)+S → ∃ v∈latticeVertices (A i+C),v∈U ∧
      (∃ s∈S,v+s=t) ∧
      ∀ {R : Type} [Semiring R] [NoZeroDivisors R] (p q : AddMonoidAlgebra R (d → ℤ)),
         p.support=A i → q.support=C → (p*q) v≠0 := by
  obtain ⟨S,hs,hh⟩ := simultaneous_newton_vertex_padding J A C
  refine ⟨S,hs,?_⟩
  intro U t ht i hi hocc
  obtain ⟨v,hv,hu,hw⟩ := valid_vertex_after_padding (hh i hi) ht hocc
  refine ⟨v,hv,hu,hw,?_⟩
  intro R _ _ p q hp hq
  apply every_lattice_vertex_detects p q
  rwa [hp,hq]

end Release007.Induction

#print axioms Release007.Induction.simultaneous_newton_vertex_padding
#print axioms Release007.Induction.selected_newton_padding