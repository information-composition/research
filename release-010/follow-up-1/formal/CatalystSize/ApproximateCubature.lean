import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Positive finite cubature on compact spaces -/

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace Release010.Approximate

private theorem fixedConvexSum {ι : Type} [Fintype ι] {s : Set (ι → ℝ)}
    (hS : s.Nonempty) {x : ι → ℝ} (hx : x ∈ convexHull ℝ s) :
    ∃ (z : Fin (Fintype.card ι + 1) → s) (w : Fin (Fintype.card ι + 1) → ℝ),
      w ∈ stdSimplex ℝ _ ∧ ∑ i, w i • (z i).val = x := by
  classical
  obtain ⟨J, _, z, w, hz, hInd, hw, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card J ≤ Fintype.card ι + 1 := by
    simpa using hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let N := Fintype.card ι + 1
  let e : J ↪ Fin N := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb hcard)
  let y₀ : s := ⟨hS.choose, hS.choose_spec⟩
  let z' (i : Fin N) : s :=
    if h : i ∈ Set.range e then ⟨z h.choose, hz (Set.mem_range_self _)⟩ else y₀
  let w' (i : Fin N) : ℝ := if h : i ∈ Set.range e then w h.choose else 0
  have hidx (j : J) : (show e j ∈ Set.range e from Set.mem_range_self j).choose = j :=
    e.injective (Set.mem_range_self j).choose_spec
  have hz' (j : J) : (z' (e j)).val = z j := by
    dsimp only [z']
    rw [dif_pos (Set.mem_range_self j), Subtype.coe_mk, hidx]
  have hw' (j : J) : w' (e j) = w j := by
    dsimp only [w']
    rw [dif_pos (Set.mem_range_self j), hidx]
  have h0 (i : Fin N) (hi : i ∉ Set.range e) : w' i = 0 := dif_neg hi
  have sum_eq {M : Type} [AddCommMonoid M] (f : Fin N → M)
      (hf : ∀ i, i ∉ Set.range e → f i = 0) :
      ∑ i, f i = ∑ j, f (e j) := by
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact hf i (fun ⟨j, hj⟩ => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩))
  refine ⟨z', w', ⟨fun i => ?_, ?_⟩, ?_⟩
  · dsimp [w']
    split
    · exact (hw _).le
    · exact le_rfl
  · rw [sum_eq w' h0]
    simpa only [hw'] using hsum
  · rw [sum_eq _ (fun i hi => by rw [h0 i hi, zero_smul])]
    simpa only [hw', hz'] using he

private theorem compactConvexHull {ι : Type} [Fintype ι] {s : Set (ι → ℝ)}
    (hS : IsCompact s) (hne : s.Nonempty) : IsCompact (convexHull ℝ s) := by
  let N := Fintype.card ι + 1
  let P : Set ((Fin N → (ι → ℝ)) × (Fin N → ℝ)) :=
    (Set.pi Set.univ fun _ => s) ×ˢ stdSimplex ℝ (Fin N)
  let F (p : (Fin N → (ι → ℝ)) × (Fin N → ℝ)) : ι → ℝ := ∑ i, p.2 i • p.1 i
  have hP : IsCompact P := (isCompact_univ_pi fun _ => hS).prod (isCompact_stdSimplex (ι := Fin N))
  have hF : Continuous F := continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  convert hP.image hF using 1
  ext x
  constructor
  · intro hx
    obtain ⟨z, w, hw, hsum⟩ := fixedConvexSum hne hx
    exact ⟨(fun i => (z i).val, w), ⟨fun i _ => (z i).property, hw⟩, hsum⟩
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ _)))

/-- Any finite family of continuous real test functions on a compact probability
space has an exact positive quadrature with at most one more node than tests. -/
theorem positiveCubature {S ι : Type} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Fintype ι] (μ : Measure S)
    [IsProbabilityMeasure μ] (f : S → ι → ℝ) (hf : Continuous f) :
    ∃ (n : ℕ) (z : Fin n → S) (w : Fin n → ℝ), n ≤ Fintype.card ι + 1 ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ ∀ e, ∑ i, w i * f (z i) e = ∫ x, f x e ∂μ := by
  classical
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hr : IsCompact (Set.range f) := isCompact_range hf
  have hS : (Set.range f).Nonempty := ⟨f (Nonempty.some (MeasureTheory.nonempty_of_isProbabilityMeasure μ)),
    Set.mem_range_self _⟩
  have hm : ∫ x, f x ∂μ ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull ℝ _).integral_mem (compactConvexHull hr hS).isClosed
      (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self x)) hi
  obtain ⟨J, _, z, w, hz, hInd, hw, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hm
  let n := Fintype.card J
  let E := (Fintype.equivFin J).symm
  choose a ha using fun j => hz (Set.mem_range_self j)
  have hc : n ≤ Fintype.card ι + 1 := by
    simpa [n] using hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  refine ⟨n, a ∘ E, w ∘ E, hc, fun j => hw (E j), (E.sum_comp w).trans hsum, fun e => ?_⟩
  simp only [Function.comp_apply, ha]
  rw [E.sum_comp (fun j => w j * z j e)]
  have hEval := congrFun he e
  rw [show (∫ x, f x ∂μ) e = ∫ x, f x e ∂μ from
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) e).integral_comp_comm hi |>.symm] at hEval
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hEval

#print axioms positiveCubature

open scoped Matrix

abbrev SphereSpace := EuclideanSpace ℝ (Fin 3)

abbrev UnitSphere := Metric.sphere (0 : SphereSpace) 1

noncomputable instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : SphereSpace) 1)

def sphereCoord (x : UnitSphere) (d : Fin 3) : ℝ := x.val.ofLp d

theorem continuous_sphereCoord (d : Fin 3) : Continuous (fun x : UnitSphere => sphereCoord x d) :=
  (continuous_apply d).comp ((PiLp.continuous_ofLp _ _).comp continuous_subtype_val)

theorem sphereCoord_unit (x : UnitSphere) : sphereCoord x ⬝ᵥ sphereCoord x = 1 := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  have hsq := EuclideanSpace.norm_sq_eq x.val
  simp only [Real.norm_eq_abs, sq_abs, h, one_pow] at hsq
  simpa only [dotProduct, sphereCoord, pow_two] using hsq.symm

/-- Quadrature on the three-dimensional unit sphere, exact for the coordinate
monomials of total degree at most `d`. -/
structure SphereCubature (μ : Measure UnitSphere) (d n : ℕ) where
  node : Fin n → UnitSphere
  weight : Fin n → ℝ
  pos : ∀ j, 0 < weight j
  sum_one : ∑ j, weight j = 1
  exact_monomial : ∀ a b c : ℕ, a + b + c ≤ d →
    (∑ j, weight j * (sphereCoord (node j) 0 ^ a * sphereCoord (node j) 1 ^ b *
      sphereCoord (node j) 2 ^ c)) =
    ∫ x, sphereCoord x 0 ^ a * sphereCoord x 1 ^ b * sphereCoord x 2 ^ c ∂μ

private def monomial (a b c : ℕ) (x : UnitSphere) : ℝ :=
  sphereCoord x 0 ^ a * sphereCoord x 1 ^ b * sphereCoord x 2 ^ c

private theorem monomial_continuous (a b c : ℕ) : Continuous (monomial a b c) :=
  (((continuous_sphereCoord 0).pow a).mul ((continuous_sphereCoord 1).pow b)).mul
    ((continuous_sphereCoord 2).pow c)

private theorem monomial_integrable (μ : Measure UnitSphere) [IsFiniteMeasure μ] (a b c : ℕ) :
    Integrable (monomial a b c) μ :=
  (monomial_continuous a b c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- On the unit sphere, the square of the last coordinate is redundant.
This gives a positive cubature with a quadratic number of nodes. -/
theorem sphereCubature_exists (μ : Measure UnitSphere) [IsProbabilityMeasure μ] (d : ℕ) :
    ∃ n : ℕ, n ≤ 2 * (d + 1) ^ 2 + 1 ∧ Nonempty (SphereCubature μ d n) := by
  let J := Fin (d + 1) × Fin (d + 1) × Fin 2
  let f (x : UnitSphere) (e : J) : ℝ := monomial e.1 e.2.1 e.2.2 x
  obtain ⟨n, z, w, hn, hw, hsum, he⟩ :=
    positiveCubature μ f (continuous_pi fun e => monomial_continuous e.1 e.2.1 e.2.2)
  refine ⟨n, ?_, ⟨⟨z, w, hw, hsum, ?_⟩⟩⟩
  · simpa [J, pow_two, Nat.mul_comm 2, Nat.mul_assoc] using hn
  have hex (c a b : ℕ) (h : a + b + c ≤ d) :
      ∑ j, w j * monomial a b c (z j) = ∫ x, monomial a b c x ∂μ := by
    induction c using Nat.strong_induction_on generalizing a b with
    | h c ih =>
      by_cases hc : c < 2
      · exact he (⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩)
      · let k := c - 2
        have hk : c = k + 2 := by dsimp [k]; omega
        have hre (x : UnitSphere) :
            monomial a b c x =
              monomial a b k x - monomial (a + 2) b k x - monomial a (b + 2) k x := by
          have hunit := sphereCoord_unit x
          simp only [dotProduct, Fin.sum_univ_three] at hunit
          rw [hk]
          simp only [monomial, pow_add]
          linear_combination (norm := ring_nf)
            (sphereCoord x 0 ^ a * sphereCoord x 1 ^ b * sphereCoord x 2 ^ k) * hunit
        simp_rw [hre, mul_sub, Finset.sum_sub_distrib]
        rw [integral_sub (f := fun x => monomial a b k x - monomial (a + 2) b k x)
            ((monomial_integrable μ a b k).sub (monomial_integrable μ (a + 2) b k))
            (monomial_integrable μ a (b + 2) k),
          integral_sub (monomial_integrable μ a b k) (monomial_integrable μ (a + 2) b k)]
        rw [ih k (by omega) a b (by omega), ih k (by omega) (a + 2) b (by omega),
          ih k (by omega) a (b + 2) (by omega)]
  exact fun a b c h => hex c a b h

#print axioms sphereCubature_exists

namespace SphereCubature

variable {μ : Measure UnitSphere} [IsFiniteMeasure μ] {d n : ℕ}
  (G : SphereCubature μ d n)

private def Test (f : UnitSphere → ℝ) : Prop :=
  (∑ j, G.weight j * f (G.node j)) = ∫ x, f x ∂μ

private theorem test_add {f g : UnitSphere → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : G.Test f) (he' : G.Test g) : G.Test (fun x => f x + g x) := by
  unfold Test at *
  simp_rw [mul_add, Finset.sum_add_distrib, he, he']
  exact (integral_add
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

omit [IsFiniteMeasure μ] in
private theorem test_mul (a : ℝ) {f : UnitSphere → ℝ} (he : G.Test f) :
    G.Test (fun x => a * f x) := by
  unfold Test at *
  simp_rw [mul_left_comm (G.weight _) a, ← Finset.mul_sum, he, integral_const_mul]

private theorem test_sum {ι : Type} (s : Finset ι) (f : ι → UnitSphere → ℝ)
    (hc : ∀ i ∈ s, Continuous (f i)) (he : ∀ i ∈ s, G.Test (f i)) :
    G.Test (fun x => ∑ i ∈ s, f i x) := by
  unfold Test at *
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, integral_finset_sum]
  · exact Finset.sum_congr rfl he
  · exact fun i hi => (hc i hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_linear (v : Fin 3 → ℝ) :
    Continuous (fun x : UnitSphere => sphereCoord x ⬝ᵥ v) :=
  continuous_finset_sum _ fun i _ => (continuous_sphereCoord i).mul continuous_const

private theorem test_pow (v : Fin 3 → ℝ) (k a b c : ℕ) (h : a + b + c + k ≤ d) :
    G.Test (fun x => monomial a b c x * (sphereCoord x ⬝ᵥ v) ^ k) := by
  induction k generalizing a b c with
  | zero =>
    simpa only [pow_zero, mul_one] using (G.exact_monomial a b c (by omega) :
      G.Test (monomial a b c))
  | succ k ih =>
    let F (a b c : ℕ) (x : UnitSphere) := monomial a b c x * (sphereCoord x ⬝ᵥ v) ^ k
    have hc (a b c : ℕ) : Continuous (F a b c) :=
      (monomial_continuous a b c).mul ((continuous_linear v).pow k)
    have h₀ := G.test_mul (v 0) (ih (a + 1) b c (by omega))
    have h₁ := G.test_mul (v 1) (ih a (b + 1) c (by omega))
    have h₂ := G.test_mul (v 2) (ih a b (c + 1) (by omega))
    have he := G.test_add ((continuous_const.mul (hc (a + 1) b c)).add
      (continuous_const.mul (hc a (b + 1) c))) (continuous_const.mul (hc a b (c + 1)))
      (G.test_add (continuous_const.mul (hc (a + 1) b c))
        (continuous_const.mul (hc a (b + 1) c)) h₀ h₁) h₂
    convert he using 1
    funext x
    simp only [F, monomial, pow_succ, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.mul_apply]
    ring

/-- Integrates a polynomial of one linear coordinate, optionally weighted
by a coordinate monomial, whenever the total degree fits. -/
theorem exact_polynomial (v : Fin 3 → ℝ) (P : Polynomial ℝ) (a b c : ℕ)
    (h : a + b + c + P.natDegree ≤ d) :
    ∑ j, G.weight j * (monomial a b c (G.node j) * P.eval (sphereCoord (G.node j) ⬝ᵥ v)) =
      ∫ x, monomial a b c x * P.eval (sphereCoord x ⬝ᵥ v) ∂μ := by
  change G.Test (fun x => monomial a b c x * P.eval (sphereCoord x ⬝ᵥ v))
  have hform (x : UnitSphere) :
      monomial a b c x * P.eval (sphereCoord x ⬝ᵥ v) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (monomial a b c x * (sphereCoord x ⬝ᵥ v) ^ k) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hform]
  exact G.test_sum _ _ (fun k _ => continuous_const.mul
      ((monomial_continuous a b c).mul ((continuous_linear v).pow k)))
    (fun k hk => G.test_mul _ (G.test_pow v k a b c (by
      have hkd := Finset.mem_range.mp hk
      omega)))


theorem exact_projected_polynomial (v : Fin 3 → ℝ) (P : Polynomial ℝ) (h : P.natDegree ≤ d) :
    ∑ j, G.weight j * P.eval (sphereCoord (G.node j) ⬝ᵥ v) =
      ∫ x, P.eval (sphereCoord x ⬝ᵥ v) ∂μ := by
  simpa [monomial] using G.exact_polynomial v P 0 0 0 (by omega)

theorem exact_coordinate_polynomial (v : Fin 3 → ℝ) (P : Polynomial ℝ)
    (h : P.natDegree + 1 ≤ d) (i : Fin 3) :
    ∑ j, G.weight j * (sphereCoord (G.node j) i * P.eval (sphereCoord (G.node j) ⬝ᵥ v)) =
      ∫ x, sphereCoord x i * P.eval (sphereCoord x ⬝ᵥ v) ∂μ := by
  fin_cases i
  · simpa [monomial] using G.exact_polynomial v P 1 0 0 (by omega)
  · simpa [monomial] using G.exact_polynomial v P 0 1 0 (by omega)
  · simpa [monomial] using G.exact_polynomial v P 0 0 1 (by omega)

theorem exact_linear_polynomial (v r : Fin 3 → ℝ) (P : Polynomial ℝ)
    (h : P.natDegree + 1 ≤ d) :
    ∑ j, G.weight j * ((sphereCoord (G.node j) ⬝ᵥ r) *
        P.eval (sphereCoord (G.node j) ⬝ᵥ v)) =
      ∫ x, (sphereCoord x ⬝ᵥ r) * P.eval (sphereCoord x ⬝ᵥ v) ∂μ := by
  have he (x : UnitSphere) :
      (sphereCoord x ⬝ᵥ r) * P.eval (sphereCoord x ⬝ᵥ v) =
        ∑ i : Fin 3, r i * (sphereCoord x i * P.eval (sphereCoord x ⬝ᵥ v)) := by
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (G.weight _) (r i), ← Finset.mul_sum,
      G.exact_coordinate_polynomial v P h i, integral_const_mul]
  · intro i _
    exact (continuous_const.mul ((continuous_sphereCoord i).mul
      (P.continuous.comp (continuous_linear v)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end SphereCubature

#print axioms SphereCubature.exact_polynomial

end Release010.Approximate
