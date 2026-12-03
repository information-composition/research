import Packing

/-! The finite-dimensional conditional-state model and its all-length bound. -/

noncomputable section
namespace ReleaseOne

open scoped InnerProductSpace BigOperators
variable {V R E A B : Type*} [Fintype V] [Fintype R] [Fintype A] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Column factors of positive conditional states. The common state has columns k.
The relation conf includes identical inputs and all confusable pairs. -/
structure ConditionalCode (conf : V → V → Prop) (m : ℕ) (z : Fin m → V → A → E) (k : B → E) : Prop where
  normalized : energy k = 1
  marginal : ∀ i x, ∑ u, ∑ a, ‖⟪x, z i u a⟫_ℂ‖ ^ 2 = ∑ b, ‖⟪x, k b⟫_ℂ‖ ^ 2
  disjoint : ∀ i j, i ≠ j → ∀ u v, conf u v → ∀ a b, ⟪z i u a, z j v b⟫_ℂ = 0

/-- A pair of feature vectors for each input. -/
structure Features (conf : V → V → Prop) (R : Type*) [Fintype R] (δ : ℝ) where
  left : V → EuclideanSpace ℂ R
  right : V → EuclideanSpace ℂ R
  left_norm : ∀ u, ‖left u‖ ≤ 1
  right_norm : ∀ u, ‖right u‖ ≤ 1
  off : ∀ u v, ¬ conf u v → ⟪left u, right v⟫_ℂ = 0
  diagonal : ∀ u, ‖⟪left u, right u⟫_ℂ‖ = δ

private def liftColumn (f : EuclideanSpace ℂ R) (z : E) : PiLp 2 (fun _ : R => E) :=
  WithLp.toLp 2 (fun r => f r • z)

omit [FiniteDimensional ℂ E] in
private theorem lift_inner (f g : EuclideanSpace ℂ R) (z w : E) :
    ⟪liftColumn f z, liftColumn g w⟫_ℂ = ⟪f, g⟫_ℂ * ⟪z, w⟫_ℂ := by
  simp only [PiLp.inner_apply, liftColumn, inner_smul_left, inner_smul_right,
    RCLike.inner_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

omit [FiniteDimensional ℂ E] in
private theorem lift_estimate (f : EuclideanSpace ℂ R) (hf : ‖f‖ ≤ 1)
    (x : PiLp 2 (fun _ : R => E)) (z : E) :
    ‖⟪x, liftColumn f z⟫_ℂ‖ ^ 2 ≤ ∑ r, ‖⟪x r, z⟫_ℂ‖ ^ 2 := by
  let v : EuclideanSpace ℂ R := WithLp.toLp 2 (fun r => ⟪z, x r⟫_ℂ)
  have h : ⟪x, liftColumn f z⟫_ℂ = ⟪v, f⟫_ℂ := by
    simp [v, liftColumn, PiLp.inner_apply, inner_smul_right, RCLike.inner_apply, inner_conj_symm]
  rw [h]
  have he : ‖⟪v, f⟫_ℂ‖ ≤ ‖v‖ := (norm_inner_le_norm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_left hf (norm_nonneg v))
  calc
    _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he _
    _ = _ := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro r _
      change ‖⟪z, x r⟫_ℂ‖ ^ 2 = _
      rw [← inner_conj_symm (x r) z, RCLike.norm_conj]

private def axis [DecidableEq R] (r : R) (z : E) : PiLp 2 (fun _ : R => E) :=
  WithLp.toLp 2 (fun s => if s = r then z else 0)

omit [FiniteDimensional ℂ E] in
private theorem axis_inner [DecidableEq R] (x : PiLp 2 (fun _ : R => E)) (r : R) (z : E) :
    ⟪x, axis r z⟫_ℂ = ⟪x r, z⟫_ℂ := by
  simp [axis, PiLp.inner_apply, apply_ite]

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
private theorem axis_sq [DecidableEq R] (r : R) (z : E) : ‖axis r z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, axis, apply_ite]

omit [FiniteDimensional ℂ E] in
private theorem lift_dom [DecidableEq R] {conf : V → V → Prop} {m : ℕ}
    {z : Fin m → V → A → E} {k : B → E} (code : ConditionalCode conf m z k) (i : Fin m)
    (f : V → EuclideanSpace ℂ R) (hf : ∀ u, ‖f u‖ ≤ 1) :
    Dominates (fun p : R × B => axis p.1 (k p.2))
      (fun p : V × A => liftColumn (f p.1) (z i p.1 p.2)) := by
  intro x
  simp only [Fintype.sum_prod_type, axis_inner]
  calc
    _ ≤ ∑ u, ∑ a, ∑ r, ‖⟪x r, z i u a⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ => lift_estimate _ (hf u) _ _
    _ = ∑ r, ∑ u, ∑ a, ‖⟪x r, z i u a⟫_ℂ‖ ^ 2 := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset R))]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun r _ => code.marginal i (x r))

/-- One use of any finite confusability relation. -/
theorem assisted_bound {conf : V → V → Prop} {m : ℕ} {δ : ℝ}
    {z : Fin m → V → A → E} {k : B → E}
    (code : ConditionalCode conf m z k) (f : Features conf R δ) :
    (m : ℝ) * δ ≤ Fintype.card R := by
  classical
  let l (i : Fin m) (p : V × A) := liftColumn (f.left p.1) (z i p.1 p.2)
  let r (i : Fin m) (p : V × A) := liftColumn (f.right p.1) (z i p.1 p.2)
  have hc (i j : Fin m) (hij : i ≠ j) (p q : V × A) : ⟪l i p, r j q⟫_ℂ = 0 := by
    dsimp only [l, r]
    rw [lift_inner]
    by_cases h : conf p.1 q.1
    · rw [code.disjoint _ _ hij _ _ h, mul_zero]
    · rw [f.off _ _ h, zero_mul]
  have hp := column_packing m l r (fun p : R × B => axis p.1 (k p.2))
    (fun i => lift_dom code i f.left f.left_norm) (fun i => lift_dom code i f.right f.right_norm) hc
  have hz (i : Fin m) : energy (fun p : V × A => z i p.1 p.2) = 1 := by
    apply le_antisymm
    · rw [← code.normalized]
      apply energy_le
      intro x
      simpa [Fintype.sum_prod_type] using (code.marginal i x).le
    · rw [← code.normalized]
      apply energy_le
      intro x
      simpa [Fintype.sum_prod_type] using (code.marginal i x).ge
  have H (i : Fin m) : ∑ p, ‖⟪l i p, r i p⟫_ℂ‖ = δ := by
    simp only [l, r, lift_inner, norm_mul, f.diagonal, inner_self_eq_norm_sq_to_K,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ← Finset.mul_sum]
    simpa [energy] using congrArg (fun t : ℝ => δ * t) (hz i)
  simp_rw [H] at hp
  have hk : ∑ b, ‖k b‖ ^ 2 = 1 := code.normalized
  simpa [energy, Fintype.sum_prod_type, axis_sq, hk] using hp

end ReleaseOne
