import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Finite agreement in the raw binary model

The clearing polynomial is from Release 010, “A finite polynomial intersection count”.
The coefficients may lie in any field, including `ℂ` for the paper's real classical pencils.
-/

open Polynomial
open scoped Matrix

noncomputable section
namespace Release010

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The determinant after clearing the physical denominators at the raw sample parameter. -/
def rawIntersection (p0 p1 : K[X]) (B0 B1 : Matrix n n K) : K[X] :=
  ((X * p1) • (1 : Matrix n n K[X]) - p1 • B0.map C - p0 • B1.map C).det

/-- The characteristic pencil in `K[u][v]`, with `v` the outer indeterminate. -/
def rawPencil (B0 B1 : Matrix n n K) : K[X][X] :=
  (C (X : K[X]) • (1 : Matrix n n K[X][X]) - B0.map (C.comp C) -
    (X : K[X][X]) • B1.map (C.comp C)).det

private theorem natDegree_det_le (A : Matrix n n K[X]) (d : ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ Fintype.card n * d := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  change (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natDegree ≤ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply le_trans (natDegree_mul_le ..)
  have hsign : (↑(↑(Equiv.Perm.sign σ) : ℤ) : K[X]).natDegree = 0 := by
    exact natDegree_intCast _
  rw [hsign, zero_add]
  exact (natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum (fun i _ => h (σ i) i))

/-- Each entry has degree at most three, so the determinant has degree at most `3b`. -/
theorem rawIntersection_degree (p0 p1 : K[X]) (B0 B1 : Matrix n n K)
    (h0 : p0.natDegree ≤ 3) (h1 : p1.natDegree ≤ 2) :
    (rawIntersection p0 p1 B0 B1).natDegree ≤ 3 * Fintype.card n := by
  rw [Nat.mul_comm 3]
  apply natDegree_det_le
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine (natDegree_sub_le_of_le (m := 3) (n := 3) ?_ ?_).trans (by simp)
  · refine (natDegree_sub_le_of_le (m := 3) (n := 3) ?_ ?_).trans (by simp)
    · have hd : ((1 : Matrix n n K[X]) i j).natDegree = 0 := by
        rw [Matrix.one_apply]
        split <;> simp
      apply le_trans (natDegree_mul_le ..)
      rw [hd, add_zero]
      exact (natDegree_mul_le ..).trans (by simpa using Nat.add_le_add_left h1 1)
    · exact (natDegree_mul_le ..).trans (by simpa using h1.trans (by decide : 2 ≤ 3))
  · exact (natDegree_mul_le ..).trans (by simpa using h0)

/-- At a sample where the physical pencil is singular at the prescribed output,
clearing the denominator gives a root of the determinant polynomial. -/
theorem rawIntersection_root (p0 p1 : K[X]) (B0 B1 : Matrix n n K) (u : K)
    (hd : p0.eval u + p1.eval u ≠ 0)
    (h : ((u * p1.eval u / (p0.eval u + p1.eval u)) • (1 : Matrix n n K) -
      ((1 - p0.eval u / (p0.eval u + p1.eval u)) • B0 +
        (p0.eval u / (p0.eval u + p1.eval u)) • B1)).det = 0) :
    (rawIntersection p0 p1 B0 B1).eval u = 0 := by
  let d := p0.eval u + p1.eval u
  let M := (u * p1.eval u / d) • (1 : Matrix n n K) -
      ((1 - p0.eval u / d) • B0 + (p0.eval u / d) • B1)
  change M.det = 0 at h
  have heq : (X * p1).eval u • (1 : Matrix n n K) - p1.eval u • B0 -
      p0.eval u • B1 = d • M := by
    ext i j
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      eval_mul, eval_X]
    field_simp [show d ≠ 0 from hd]
    dsimp [d]
    ring
  change (evalRingHom u) (rawIntersection p0 p1 B0 B1) = 0
  rw [rawIntersection, RingHom.map_det]
  have hmap : ((X * p1) • (1 : Matrix n n K[X]) - p1 • B0.map C - p0 • B1.map C).map
      (evalRingHom u) = d • M := by
    rw [← heq]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      coe_evalRingHom, eval_sub, eval_mul, eval_C]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  change (( _ : Matrix n n K[X]).map (evalRingHom u)).det = 0
  rw [hmap, Matrix.det_smul, h, mul_zero]

/-- The numerator-denominator factor is primitive in the outer variable. -/
private theorem rawFactor_primitive {p0 p1 : K[X]} (hc : IsCoprime p0 p1) :
    (C p0 - X * C p1 : K[X][X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hd := (C_dvd_iff_dvd_coeff _ _).mp hr
  apply hc.isUnit_of_dvd'
  · simpa [coeff_sub, coeff_X_mul] using hd 0
  · simpa [coeff_sub, coeff_X_mul] using hd 1

/-- Gauss's lemma descends fraction-field divisibility by this primitive factor. -/
private theorem primitive_dvd_of_map_dvd {p q : K[X][X]} (hp : p.IsPrimitive)
    (h : p.map (algebraMap K[X] (FractionRing K[X])) ∣
      q.map (algebraMap K[X] (FractionRing K[X]))) : p ∣ q := by
  by_cases hq : q = 0
  · simp [hq]
  letI : NormalizedGCDMonoid K[X] := Classical.arbitrary _
  let ι := algebraMap K[X] (FractionRing K[X])
  have hunit : IsUnit ((C q.content).map ι) := by
    rw [Polynomial.map_C, isUnit_C]
    apply Ne.isUnit
    simpa [ι] using (IsFractionRing.injective K[X] (FractionRing K[X])).ne
      (mt content_eq_zero_iff.mp hq)
  have h' : p.map ι ∣ q.primPart.map ι := by
    rw [q.eq_C_content_mul_primPart, Polynomial.map_mul] at h
    exact (hunit.dvd_mul_left.mp h)
  exact (hp.dvd_primPart_iff_dvd hq).mp
    (hp.dvd_of_fraction_map_dvd_fraction_map q.isPrimitive_primPart h')

/-- An identically zero clearing determinant forces the linear factor in `K[u][v]`. -/
theorem rawFactor_dvd_of_intersection_zero (p0 p1 : K[X]) (B0 B1 : Matrix n n K)
    (hc : IsCoprime p0 p1) (h1 : p1 ≠ 0) (hz : rawIntersection p0 p1 B0 B1 = 0) :
    (C p0 - X * C p1 : K[X][X]) ∣ rawPencil B0 B1 := by
  let F := FractionRing K[X]
  let ι : K[X] →+* F := algebraMap K[X] F
  let v : F := ι p0 / ι p1
  have hn : ι p1 ≠ 0 := by simpa [ι] using (IsFractionRing.injective K[X] F).ne h1
  have hv : ι p1 * v = ι p0 := by
    change ι p1 * (ι p0 / ι p1) = ι p0
    rw [mul_comm, div_mul_cancel₀ _ hn]
  let M := ι X • (1 : Matrix n n F) - B0.map (ι.comp C) - v • B1.map (ι.comp C)
  have hclear : ι (rawIntersection p0 p1 B0 B1) = (ι p1) ^ Fintype.card n * M.det := by
    rw [rawIntersection, RingHom.map_det, ← Matrix.det_smul]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_mul, M, RingHom.comp_apply]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, ← hv] <;> ring
  have hdet : M.det = 0 := by
    rw [hz, map_zero] at hclear
    exact (mul_eq_zero.mp hclear.symm).resolve_left (pow_ne_zero _ hn)
  have heval : ((rawPencil B0 B1).map ι).eval v = 0 := by
    rw [eval_map]
    change (eval₂RingHom ι v) (rawPencil B0 B1) = 0
    rw [rawPencil, RingHom.map_det, ← hdet]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, M, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> ring
  have hf : (C p0 - X * C p1 : K[X][X]).map ι = C (-ι p1) * (X - C v) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, Polynomial.map_C]
    rw [mul_sub, ← C_mul]
    have he : -(ι p1) * v = -(ι p0) := by rw [neg_mul, hv]
    rw [he, C_neg, C_neg]
    ring
  apply primitive_dvd_of_map_dvd (rawFactor_primitive hc)
  change (C p0 - X * C p1 : K[X][X]).map ι ∣ (rawPencil B0 B1).map ι
  rw [hf, (isUnit_C.mpr (neg_ne_zero.mpr hn).isUnit).mul_left_dvd]
  exact dvd_iff_isRoot.mpr heval

section PhysicalCoordinates

variable {L : Type*} [Field L]

/-- The substitution `u = x/(1-t)`, `v = t/(1-t)` in the polynomial ring `L[x]`. -/
def rawChange (f : K →+* L) (t : L) : K[X][X] →+* L[X] :=
  eval₂RingHom (eval₂RingHom (C.comp f) (X * C (1 - t)⁻¹)) (C (t / (1 - t)))

/-- The physical characteristic pencil at coefficient `t`. -/
def physicalPencil (f : K →+* L) (t : L) (B0 B1 : Matrix n n K) : L[X] :=
  ((X : L[X]) • (1 : Matrix n n L[X]) - C (1 - t) • B0.map (C.comp f) -
    C t • B1.map (C.comp f)).det

/-- The paper's factor `(1-t)^3 [p₀(x/(1-t)) − (t/(1-t)) p₁(x/(1-t))]`. -/
def physicalFactor (f : K →+* L) (t : L) (p0 p1 : K[X]) : L[X] :=
  C ((1 - t) ^ 3) * rawChange f t (C p0 - X * C p1)

private theorem physicalPencil_eq (f : K →+* L) (t : L) (ht : t ≠ 1)
    (B0 B1 : Matrix n n K) : physicalPencil f t B0 B1 =
      (C (1 - t)) ^ Fintype.card n * rawChange f t (rawPencil B0 B1) := by
  have hd : (1 - t : L) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [physicalPencil, rawPencil, RingHom.map_det, ← Matrix.det_smul]
  congr 1
  apply Matrix.ext
  intro i j
  have hprod : C (1 - t) * C (t / (1 - t)) = (C t : L[X]) := by
    rw [← C_mul, mul_comm, div_mul_cancel₀ _ hd]
  have hinv : C (1 - t) * C (1 - t)⁻¹ = (1 : L[X]) := by
    rw [← C_mul, mul_inv_cancel₀ hd, C_1]
  have hct : (1 - C t : L[X]) = C (1 - t) := by simp
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, RingHom.comp_apply, map_sub, rawChange, coe_eval₂RingHom, eval₂_C]
  by_cases hij : i = j
  · simp [Matrix.one_apply, hij]
    rw [hct]
    linear_combination -(X : L[X]) * hinv + (C (f (B1 j j)) : L[X]) * hprod
  · simp [hij]
    rw [hct]
    linear_combination (C (f (B1 i j)) : L[X]) * hprod

/-- Exclusion of the physical factor over `K(t)[x]` implies the clearing polynomial is nonzero.
The codomain may be the rational function field, taking `t` to be its indeterminate. -/
theorem rawIntersection_ne_zero_of_physical (f : K →+* L) (t : L) (ht : t ≠ 1)
    (p0 p1 : K[X]) (B0 B1 : Matrix n n K) (hc : IsCoprime p0 p1) (h1 : p1 ≠ 0)
    (hne : ¬ physicalFactor f t p0 p1 ∣ physicalPencil f t B0 B1) :
    rawIntersection p0 p1 B0 B1 ≠ 0 := by
  intro hz
  apply hne
  rw [physicalFactor, physicalPencil_eq f t ht]
  have hunit : IsUnit (C ((1 - t) ^ 3) : L[X]) :=
    isUnit_C.mpr (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht))).isUnit
  rw [hunit.mul_left_dvd]
  exact (map_dvd (rawChange f t) (rawFactor_dvd_of_intersection_zero p0 p1 B0 B1 hc h1 hz)).trans
    (dvd_mul_left _ _)

end PhysicalCoordinates

/-- A nonzero clearing polynomial permits at most `3b` distinct assigned samples. -/
theorem card_agreements_le (p0 p1 : K[X]) (B0 B1 : Matrix n n K) (U : Finset K)
    (h0 : p0.natDegree ≤ 3) (h1 : p1.natDegree ≤ 2)
    (hn : rawIntersection p0 p1 B0 B1 ≠ 0)
    (hd : ∀ u ∈ U, p0.eval u + p1.eval u ≠ 0)
    (h : ∀ u ∈ U, ((u * p1.eval u / (p0.eval u + p1.eval u)) • (1 : Matrix n n K) -
      ((1 - p0.eval u / (p0.eval u + p1.eval u)) • B0 +
        (p0.eval u / (p0.eval u + p1.eval u)) • B1)).det = 0) :
    U.card ≤ 3 * Fintype.card n := by
  exact (card_le_degree_of_subset_roots (fun u hu =>
    (mem_roots hn).mpr (rawIntersection_root p0 p1 B0 B1 u (hd u hu) (h u hu)))).trans
      (rawIntersection_degree p0 p1 B0 B1 h0 h1)

/-- A sampled nonzero return eigenvector gives a singular physical pencil. -/
theorem rawSample_det_eq_zero (B0 B1 : Matrix n n K) (t q : K) {r : n → K} (hr : r ≠ 0)
    (he : ((1 - t) • B0 + t • B1) *ᵥ r = q • r) :
    (q • (1 : Matrix n n K) - ((1 - t) • B0 + t • B1)).det = 0 := by
  by_contra hn
  apply hr (Matrix.eq_zero_of_mulVec_eq_zero hn ?_)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]

/-- Sum the `3b` bound over the assigned blocks of a classical competitor. The budget
`∑ b ≤ m` follows from disjointness of the components in the paper. -/
theorem card_assigned_agreements_le {Cpt L : Type*} [Fintype Cpt] [Field L]
    (f : K →+* L) (t : L) (ht : t ≠ 1) (p0 p1 : K[X])
    (h0deg : p0.natDegree ≤ 3) (h1deg : p1.natDegree ≤ 2)
    (hc : IsCoprime p0 p1) (h1 : p1 ≠ 0)
    (b : Cpt → ℕ) (B0 B1 : (c : Cpt) → Matrix (Fin (b c)) (Fin (b c)) K)
    (U : Finset K) (assign : K → Cpt) (m : ℕ) (hb : ∑ c, b c ≤ m)
    (hd : ∀ u ∈ U, p0.eval u + p1.eval u ≠ 0)
    (hne : ∀ u ∈ U, ¬ physicalFactor f t p0 p1 ∣ physicalPencil f t (B0 (assign u))
      (B1 (assign u)))
    (he : ∀ u ∈ U, ∃ r : Fin (b (assign u)) → K, r ≠ 0 ∧
      ((1 - p0.eval u / (p0.eval u + p1.eval u)) • B0 (assign u) +
        (p0.eval u / (p0.eval u + p1.eval u)) • B1 (assign u)) *ᵥ r =
          (u * p1.eval u / (p0.eval u + p1.eval u)) • r) : U.card ≤ 3 * m := by
  classical
  have hcard (c : Cpt) : (U.filter (fun u => assign u = c)).card ≤ 3 * b c := by
    by_cases hn : (U.filter (fun u => assign u = c)).Nonempty
    · obtain ⟨u, hu⟩ := hn
      have hfactor := hne u (Finset.mem_filter.mp hu).1
      rw [(Finset.mem_filter.mp hu).2] at hfactor
      have hn := rawIntersection_ne_zero_of_physical f t ht p0 p1 (B0 c) (B1 c) hc h1 hfactor
      simpa only [Fintype.card_fin] using card_agreements_le p0 p1 (B0 c) (B1 c)
        (U.filter (fun u => assign u = c)) h0deg h1deg hn
        (fun u hu => hd u (Finset.mem_filter.mp hu).1) (by
          intro u hu
          obtain ⟨r, hr, hr'⟩ := he u (Finset.mem_filter.mp hu).1
          have hdet := rawSample_det_eq_zero _ _ _ _ hr hr'
          rwa [(Finset.mem_filter.mp hu).2] at hdet)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      exact Nat.zero_le _
  calc
    _ = ∑ c, (U.filter (fun u => assign u = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ c, 3 * b c := Finset.sum_le_sum (fun c _ => hcard c)
    _ ≤ 3 * m := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hb

#print axioms rawIntersection_degree
#print axioms rawIntersection_root
#print axioms rawFactor_dvd_of_intersection_zero
#print axioms rawIntersection_ne_zero_of_physical
#print axioms card_agreements_le
#print axioms card_assigned_agreements_le

end Release010
