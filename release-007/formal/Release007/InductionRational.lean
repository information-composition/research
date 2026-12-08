import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat

/-! §6.1 lattice rationality, without invoking an unformalized rational linear
programming theorem. Affine independence makes the coefficient system unique.
A rational-linear retraction real→rational fixing all rational inputs sends
one solution to a rational solution; uniqueness then forces the coefficients
themselves to be rational. This does NOT assume the retraction preserves order. -/
noncomputable section
namespace Release007.Induction
universe u
open scoped BigOperators

def latticeReal {d : Type*} (x : d → ℤ) : d → ℝ := fun j => x j

/-- All coordinates of an affine-independent barycentric representation of an
integral point by integral vertices are rational. Positivity is unnecessary. -/
theorem independent_barycentric_rational {d ι : Type*} [Fintype ι] (z : ι → d → ℤ)
    (x : d → ℤ) (w : ι → ℝ) (hi : AffineIndependent ℝ (fun i => latticeReal (z i)))
    (hs : ∑ i, w i = 1) (hw : ∑ i, w i • latticeReal (z i) = latticeReal x) :
    ∃ q : ι → ℚ, ∀ i, ((q i : ℚ):ℝ) = w i := by
  classical
  let f := Algebra.linearMap ℚ ℝ
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (Rat.cast_injective))
  have hgfix (a : ℚ) : g ((a:ℚ):ℝ) = a := LinearMap.congr_fun hg a
  have hgint (a : ℤ) : g (a:ℝ) = (a:ℚ) := by simpa using hgfix (a:ℚ)
  have hg1 : g 1 = 1 := by simpa using hgfix 1
  have hgprod (a : ℤ) (b : ℝ) : g (b*(a:ℝ)) = (g b)*(a:ℚ) := by
    simpa only [zsmul_eq_mul,mul_comm] using map_zsmul g a b
  have hsum : ∑ i, g (w i) = 1 := by rw [← map_sum,hs,hg1]
  have hpart (j : d) : ∑ i, w i * ((z i j):ℝ) = (x j:ℝ) := by
    simpa only [Finset.sum_apply,Pi.smul_apply,latticeReal,smul_eq_mul] using congrFun hw j
  have hrat (j : d) : ∑ i, g (w i) * ((z i j):ℚ) = (x j:ℚ) := by
    simpa only [map_sum,hgprod,hgint] using congrArg g (hpart j)
  have hrs : ∑ i, (g (w i):ℝ) = ∑ i, w i := by rw [hs]; exact_mod_cast hsum
  have hrw : ∑ i, (g (w i):ℝ) • latticeReal (z i) = ∑ i, w i • latticeReal (z i) := by
    rw [hw]
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,latticeReal,smul_eq_mul]
    exact_mod_cast hrat j
  exact ⟨fun i => g (w i),fun i => hi.eq_of_sum_eq_sum hrs hrw i (Finset.mem_univ i)⟩

/-- Carathéodory plus exact rationality supplies positive *rational* multiplicities
for every real-convex-hull inclusion of an integer lattice point. No dimension
bound on the ambient coordinate family is needed. -/
theorem lattice_rational_barycenter {d : Type u} (B : Finset (d → ℤ)) (x : d → ℤ)
    (hx : latticeReal x ∈ convexHull ℝ (latticeReal '' (B : Set (d → ℤ)))) :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → d → ℤ) (w : ι → ℚ),
      (∀ i, z i ∈ B) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j, (∑ i, w i * (z i j:ℚ)) = (x j:ℚ) := by
  classical
  obtain ⟨ι,ffi,p,q,hp,hind,hpos,hs,hw⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI := ffi
  choose z hz hze using fun i : ι => hp (Set.mem_range_self i)
  have he : p = fun i => latticeReal (z i) := funext fun i => (hze i).symm
  rw [he] at hind hw
  obtain ⟨w,hr⟩ := independent_barycentric_rational z x q hind hs hw
  refine ⟨ι,ffi,z,w,hz,fun i => ?_,?_,fun j => ?_⟩
  · have h := hpos i
    rw [← hr i] at h
    exact_mod_cast h
  · have hh : ∑ i, (w i:ℝ) = 1 := by simpa only [hr] using hs
    exact_mod_cast hh
  · have hh : ∑ i, (w i:ℝ) * (z i j:ℝ) = (x j:ℝ) := by
      simpa only [hr,Finset.sum_apply,Pi.smul_apply,latticeReal,smul_eq_mul] using congrFun hw j
    exact_mod_cast hh

end Release007.Induction
#print axioms Release007.Induction.lattice_rational_barycenter