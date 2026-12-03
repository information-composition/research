import Assisted
import QuadricFactor

/-! Unit feature vectors for the quadric. The first coordinate has the
opposite sign in the two vectors. The other 21 coordinates come from the
integer Gram certificate. -/

noncomputable section
namespace Graph112

open scoped InnerProductSpace BigOperators

private def part (u : Vertex) (i : Fin 21) : ℝ :=
  Real.sqrt (weight i / ((denominator : ℝ) * 10)) * coordinate u i

private theorem part_gram (x y : Vertex) :
    ∑ i, part x i * part y i = (gramEntry x.val y.val : ℝ) / 10 := by
  have h : ∑ i : Fin 21, (weight i : ℝ) * coordinate x i * coordinate y i =
      (denominator : ℝ) * gramEntry x.val y.val := by exact_mod_cast factor_gram x y
  calc
    _ = ∑ i : Fin 21, ((weight i : ℝ) * coordinate x i * coordinate y i) /
          ((denominator : ℝ) * 10) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold part
      have hsq := Real.sq_sqrt (show 0 ≤ (weight i : ℝ) / ((denominator : ℝ) * 10) by positivity)
      linear_combination (coordinate x i : ℝ) * coordinate y i * hsq
    _ = _ := by rw [← Finset.sum_div, h]; norm_num [denominator]; ring

private def component (s : ℝ) (u : Vertex) : Fin 22 → ℝ := Fin.cases s (part u)

private def vector (s : ℝ) (u : Vertex) : EuclideanSpace ℂ (Fin 22) :=
  WithLp.toLp 2 fun i => ((component s u i : ℝ) : ℂ)

private theorem inner_vector (s t : ℝ) (x y : Vertex) :
    ⟪vector s x, vector t y⟫_ℂ =
      ((s * t + (gramEntry x.val y.val : ℝ) / 10 : ℝ) : ℂ) := by
  calc
    _ = ∑ i : Fin 22, ((component s x i * component t y i : ℝ) : ℂ) := by
      simp [PiLp.inner_apply, vector, RCLike.inner_apply, mul_comm]
    _ = ((∑ i : Fin 22, component s x i * component t y i : ℝ) : ℂ) :=
      (Complex.ofReal_sum ..).symm
    _ = _ := by
      congr 1
      rw [Fin.sum_univ_succ]
      change s * t + ∑ i : Fin 21, part x i * part y i = _
      rw [part_gram]

private def extra := Real.sqrt (1 / 10 : ℝ)

private theorem extra_sq : extra * extra = 1 / 10 := by
  exact Real.mul_self_sqrt (by norm_num)

private theorem vector_norm (x : Vertex) (s : ℝ) (hs : s * s = 1 / 10) :
    ‖vector s x‖ ≤ 1 := by
  have h : ‖vector s x‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, inner_vector, hs]
    norm_num [gramEntry]
  nlinarith

/-- Concrete two-sided unit features for the 112-vertex graph. -/
def features : ReleaseOne.Features conf (Fin 22) (4 / 5) where
  left := vector extra
  right := vector (-extra)
  left_norm x := vector_norm x _ extra_sq
  right_norm x := vector_norm x _ (by simpa using extra_sq)
  off x y hn := by
    have hne : x.val ≠ y.val := fun h => hn (Or.inl (Subtype.ext h))
    have he : adjacent x.val y.val = false :=
      Bool.eq_false_iff.mpr fun h => hn (Or.inr h)
    rw [inner_vector]
    norm_num [gramEntry, hne, he, extra_sq]
  diagonal x := by
    rw [inner_vector]
    norm_num [gramEntry, extra_sq]

/-- The signed feature pairing is `8F / 10` on every ordered pair. -/
theorem features_cross (x y : Vertex) :
    ⟪features.left x, features.right y⟫_ℂ =
      (((gramEntry x.val y.val : ℝ) - 1) / 10 : ℝ) := by
  change ⟪vector extra x, vector (-extra) y⟫_ℂ = _
  rw [inner_vector]
  congr 1
  rw [mul_neg, extra_sq]
  ring

#print axioms features
#print axioms features_cross

end Graph112
