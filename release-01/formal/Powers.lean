import Assisted

/-! Product witnesses for arbitrary joint codes on graph powers. -/
noncomputable section
namespace ReleaseOne

open scoped InnerProductSpace BigOperators
variable {V R : Type*} [Fintype V] [Fintype R]

/-- Equal or confusable in every coordinate. -/
def WordConf (conf : V → V → Prop) (n : ℕ) (u v : Fin n → V) : Prop :=
  ∀ j, conf (u j) (v j)

private def wordVector {n : ℕ} (v : Fin n → EuclideanSpace ℂ R) :
    EuclideanSpace ℂ (Fin n → R) :=
  WithLp.toLp 2 (fun r => ∏ j, v j (r j))

private theorem word_inner {n : ℕ} (v w : Fin n → EuclideanSpace ℂ R) :
    ⟪wordVector v, wordVector w⟫_ℂ = ∏ j, ⟪v j, w j⟫_ℂ := by
  classical
  simp only [wordVector, PiLp.inner_apply, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib,
    Fintype.prod_sum]

private theorem word_norm {n : ℕ} (v : Fin n → EuclideanSpace ℂ R) (h : ∀ j, ‖v j‖ ≤ 1) :
    ‖wordVector v‖ ≤ 1 := by
  classical
  have e : ‖wordVector v‖ ^ 2 = ∏ j, ‖v j‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, wordVector, norm_prod, Finset.prod_pow, Fintype.prod_sum]
  have hsq : ∏ j, ‖v j‖ ^ 2 ≤ 1 :=
    Finset.prod_le_one (fun _ _ => sq_nonneg _) (fun j _ => by nlinarith [h j, norm_nonneg (v j)])
  nlinarith

/-- Tensor only the graph features. The conditional states of the code are arbitrary. -/
def Features.power {conf : V → V → Prop} {δ : ℝ} (f : Features conf R δ) (n : ℕ) :
    Features (WordConf conf n) (Fin n → R) (δ ^ n) where
  left u := wordVector (fun j => f.left (u j))
  right u := wordVector (fun j => f.right (u j))
  left_norm u := word_norm _ fun j => f.left_norm (u j)
  right_norm u := word_norm _ fun j => f.right_norm (u j)
  off u v h := by
    classical
    obtain ⟨j, hj⟩ := Classical.not_forall.mp h
    rw [word_inner]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (f.off _ _ hj)
  diagonal u := by simp [word_inner, norm_prod, f.diagonal]

/-- A general all-length upper bound, including length zero. -/
theorem all_length_bound {conf : V → V → Prop} {δ : ℝ} (f : Features conf R δ) (hδ : 0 < δ)
    {n m : ℕ} {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype A] [Fintype B]
    {z : Fin m → (Fin n → V) → A → E} {k : B → E}
    (code : ConditionalCode (WordConf conf n) m z k) :
    (m : ℝ) ≤ ((Fintype.card R : ℝ) / δ) ^ n := by
  classical
  rw [div_pow, le_div_iff₀ (pow_pos hδ n)]
  simpa using assisted_bound code (f.power n)

end ReleaseOne
