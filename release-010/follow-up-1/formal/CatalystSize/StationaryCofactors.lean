import CatalystSize.StationaryRestriction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Nonnegative expansions of stationary cofactors

For a column-stochastic matrix, write each Laplacian column as a sum of
weighted differences of basis columns. In a principal cofactor, selecting
one destination per nonroot column gives a determinant of zero or one.
-/

open scoped Matrix
open Finset Matrix

noncomputable section
namespace Release010

section Deterministic

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A deterministic Laplacian with the root column replaced by its basis vector. -/
def rootedColumn (r : Z) (f : Z → Z) : Matrix Z Z ℝ :=
  of fun i j => if j = r then (Pi.single r 1 : Z → ℝ) i else
    (Pi.single j 1 : Z → ℝ) i - (Pi.single (f j) 1 : Z → ℝ) i

open Classical in
/-- Each deterministic selection contributes one exactly when all paths reach the root.
The second case uses the indicator of the vertices outside the root's basin as a left
null vector. -/
theorem det_rootedColumn (r : Z) (f : Z → Z) :
    (rootedColumn r f).det =
      if ∀ j, Relation.ReflTransGen (fun j k => f j = k) j r then 1 else 0 := by
  classical
  let reaches (j : Z) := Relation.ReflTransGen (fun j k => f j = k) j r
  change (rootedColumn r f).det = if ∀ j, reaches j then 1 else 0
  by_cases hall : ∀ j, reaches j
  · rw [if_pos hall, Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm Z)]
    · have hfix (j : Z) (hj : j ≠ r) : f j ≠ j := by
        intro h
        have stay {k : Z} (hk : Relation.ReflTransGen (fun j k => f j = k) j k) : k = j := by
          induction hk with
          | refl => rfl
          | tail _ he ih => exact he.symm.trans (ih ▸ h)
        exact hj (stay (hall j)).symm
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : j = r
      · subst j
        simp [rootedColumn]
      · simp [rootedColumn, hj, Pi.single_eq_of_ne' (hfix j hj)]
    · intro σ _ hσ
      by_contra hterm
      have hn (j : Z) : rootedColumn r f (σ j) j ≠ 0 := by
        intro hz
        exact hterm (by rw [Finset.prod_eq_zero (f := fun i => rootedColumn r f (σ i) i) (Finset.mem_univ j) hz, mul_zero])
      have hr : σ r = r := by
        by_contra h
        exact hn r (by simp [rootedColumn, Pi.single_eq_of_ne h])
      have step {j : Z} (hj : σ j ≠ j) : σ (f j) ≠ f j := by
        have hjr : j ≠ r := fun h => hj (h ▸ hr)
        have he : f j = σ j := by
          by_contra h
          exact hn j (by simp [rootedColumn, hjr, Pi.single_eq_of_ne hj,
            Pi.single_eq_of_ne' h])
        rw [he]
        exact fun h => hj (σ.injective h)
      apply hσ
      ext j
      change σ j = j
      by_contra hj
      have moved {k : Z} (hk : Relation.ReflTransGen (fun j k => f j = k) j k) :
          σ k ≠ k := by
        induction hk with
        | refl => exact hj
        | tail _ he ih => exact he ▸ step ih
      exact moved (hall j) hr
    · simp
  · rw [if_neg hall]
    obtain ⟨j, hj⟩ := not_forall.mp hall
    let v (k : Z) : ℝ := if reaches k then 0 else 1
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨v, ?_, ?_⟩
    · intro hz
      have h := congrFun hz j
      simp [v, hj] at h
    · ext k
      have hr : reaches r := Relation.ReflTransGen.refl
      by_cases hk : k = r
      · subst k
        simp [Matrix.vecMul, dotProduct, rootedColumn, v, hr, Pi.single_apply]
      · have he : reaches k ↔ reaches (f k) := by
          constructor
          · intro h
            rcases h.cases_head with h | ⟨l, hl, h⟩
            · exact (hk h).elim
            · exact hl ▸ h
          · intro h
            exact h.head (show f k = f k from rfl)
        simp only [Matrix.vecMul, dotProduct, rootedColumn, Matrix.of_apply, if_neg hk,
          mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
        simp [Pi.single_apply, v, he]

end Deterministic

section Stationary

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

private theorem harmonic_le_root (T : Matrix Z Z ℝ) (hn : ∀ j k, 0 ≤ T j k)
    (hc : ∀ k, ∑ j, T j k = 1) (r : Z)
    (hpath : ∀ j, Relation.ReflTransGen (fun j k => 0 < T k j) j r)
    (v : Z → ℝ) (hv : ∀ k, k ≠ r → (v ᵥ* T) k = v k) (j : Z) : v j ≤ v r := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset Z) v
    ⟨r, Finset.mem_univ r⟩
  have hmax (k : Z) : v k ≤ v a := ha k (Finset.mem_univ k)
  have step {k l : Z} (hk : k ≠ r) (hm : v k = v a) (he : 0 < T l k) : v l = v a := by
    have hz : ∑ x, (v a - v x) * T x k = 0 := by
      have hvk : ∑ x, v x * T x k = v k := hv k hk
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_one, hvk, hm,
        sub_self]
    have hl := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (sub_nonneg.mpr (hmax x)) (hn x k))).mp hz l (Finset.mem_univ l)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right he.ne')).symm
  have follow {k : Z} (p : Relation.ReflTransGen (fun j k => 0 < T k j) a k) :
      v k = v a ∨ v r = v a := by
    induction p with
    | refl => exact Or.inl rfl
    | @tail k l _ he ih =>
      rcases ih with h | h
      · by_cases hk : k = r
        · exact Or.inr (hk ▸ h)
        · exact Or.inl (step hk h he)
      · exact Or.inr h
  rw [(follow (hpath a)).elim id id]
  exact hmax j

private theorem harmonic_eq_root (T : Matrix Z Z ℝ) (hn : ∀ j k, 0 ≤ T j k)
    (hc : ∀ k, ∑ j, T j k = 1) (r : Z)
    (hpath : ∀ j, Relation.ReflTransGen (fun j k => 0 < T k j) j r)
    (v : Z → ℝ) (hv : ∀ k, k ≠ r → (v ᵥ* T) k = v k) (j : Z) : v j = v r := by
  apply le_antisymm (harmonic_le_root T hn hc r hpath v hv j)
  apply neg_le_neg_iff.mp (harmonic_le_root T hn hc r hpath (-v) ?_ j)
  intro k hk
  rw [Matrix.neg_vecMul]
  exact congrArg Neg.neg (hv k hk)

theorem diagonalCofactor_eq_det_updateCol (L : Matrix Z Z ℝ) (r : Z) :
    L.adjugate r r = (L.updateCol r (Pi.single r 1)).det := by
  rw [← Matrix.transpose_apply L.adjugate, Matrix.adjugate_transpose, Matrix.adjugate_apply,
    Matrix.updateRow_transpose, Matrix.det_transpose]

/-- The diagonal cofactors of the column Laplacian form a stationary vector.
Each diagonal cofactor is nonzero on a finite irreducible stochastic block. -/
theorem stationary_diagonalCofactors [Nonempty Z] (T : Matrix Z Z ℝ) (hn : ∀ j k, 0 ≤ T j k)
    (hc : ∀ k, ∑ j, T j k = 1)
    (hirred : ∀ j k, Relation.ReflTransGen (fun j k => 0 < T k j) j k) :
    let L := (1 : Matrix Z Z ℝ) - T
    let u := fun j => L.adjugate j j
    (T *ᵥ u = u) ∧ ∀ j, u j ≠ 0 := by
  intro L u
  have hdet : L.det = 0 := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h z
      norm_num at this
    · rw [show L = 1 - T from rfl, Matrix.vecMul_sub, Matrix.vecMul_one]
      ext k
      simp [Matrix.vecMul, dotProduct, hc]
  have hright : L * L.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  have hleft : L.adjugate * L = 0 := by rw [Matrix.adjugate_mul, hdet, zero_smul]
  have heq (j k : Z) : L.adjugate j k = u j := by
    apply harmonic_eq_root T hn hc j (fun a => hirred a j) (L.adjugate j) ?_ k
    intro x _
    have h : (L.adjugate j ᵥ* L) x = 0 := congrFun (congrFun hleft j) x
    rw [show L = 1 - T from rfl, Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply,
      sub_eq_zero] at h
    exact h.symm
  constructor
  · ext j
    have h : (L * L.adjugate) j j = 0 := congrFun (congrFun hright j) j
    have hh : (L *ᵥ u) j = 0 := by
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, heq] using h
    rw [show L = 1 - T from rfl, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      sub_eq_zero] at hh
    exact hh.symm
  · intro r hz
    obtain ⟨v, hv, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
      ((diagonalCofactor_eq_det_updateCol L r).symm.trans hz)
    have hv0 : v r = 0 := by
      have h := congrFun hker r
      simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h
    have hh (k : Z) (hk : k ≠ r) : (v ᵥ* T) k = v k := by
      have h := congrFun hker k
      have h' : (v ᵥ* L) k = 0 := by
        simpa [Matrix.vecMul, dotProduct, Matrix.updateCol_apply, hk] using h
      rw [show L = 1 - T from rfl, Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply,
        sub_eq_zero] at h'
      exact h'.symm
    exact hv (funext fun j => (harmonic_eq_root T hn hc r (fun a => hirred a r) v hh j).trans hv0)

end Stationary

section Expansion

variable {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X]

def inputAverage (A : X → Matrix Z Z ℝ) (p : X → ℝ) : Matrix Z Z ℝ :=
  ∑ x, p x • A x

def emissionCoefficient (A B : X → Matrix Z Z ℝ) (r : Z) (f : Z → Z × X) : ℝ :=
  (rootedColumn r (fun j => (f j).1)).det *
    ∏ j, if j = r then B (f j).2 (f j).1 j else A (f j).2 (f j).1 j

omit [Fintype X] in
theorem emissionCoefficient_nonneg (A B : X → Matrix Z Z ℝ)
    (hA : ∀ x j k, 0 ≤ A x j k) (hB : ∀ x j k, 0 ≤ B x j k)
    (r : Z) (f : Z → Z × X) : 0 ≤ emissionCoefficient A B r f := by
  unfold emissionCoefficient
  apply mul_nonneg
  · rw [det_rootedColumn]
    split <;> norm_num
  · apply Finset.prod_nonneg
    intro j _
    split
    · exact hB _ _ _
    · exact hA _ _ _

/-- Multiplying a diagonal stationary cofactor by a root's emission expands into
products with one physical input factor per label. The root's destination is the
summation index in its emission column sum. -/
theorem emission_cofactor_expansion (A B : X → Matrix Z Z ℝ) (p : X → ℝ)
    (hc : ∀ k, ∑ j, inputAverage A p j k = 1) (r : Z) :
    (((1 : Matrix Z Z ℝ) - inputAverage A p).adjugate r r) *
          (∑ j, inputAverage B p j r) =
      ∑ f : Z → Z × X, emissionCoefficient A B r f * ∏ j, p (f j).2 := by
  classical
  let L := (1 : Matrix Z Z ℝ) - inputAverage A p
  let e := ∑ j, inputAverage B p j r
  let weight (j : Z) (u : Z × X) :=
    (if j = r then B u.2 u.1 j else A u.2 u.1 j) * p u.2
  let col (j : Z) (u : Z × X) : Z → ℝ := fun i =>
    weight j u * rootedColumn r (fun _ => u.1) i j
  have hcol (i j : Z) : L.updateCol r (e • (Pi.single r 1 : Z → ℝ)) i j = ∑ u, col j u i := by
    have hsum (M : X → Matrix Z Z ℝ) (g : Z → ℝ) :
        ∑ u : Z × X, (M u.2 u.1 j * p u.2) * g u.1 =
          ∑ k, inputAverage M p k j * g k := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      simp only [inputAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_comm (M x k j)]
    by_cases hj : j = r
    · subst j
      simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, col, weight,
        rootedColumn, Matrix.of_apply, if_true]
      rw [hsum B (fun _ => (Pi.single r 1 : Z → ℝ) i), Finset.sum_mul]
    · simp only [Matrix.updateCol_apply, hj, if_false, col, weight, rootedColumn, Matrix.of_apply]
      rw [hsum A (fun k => (Pi.single j 1 : Z → ℝ) i - (Pi.single k 1 : Z → ℝ) i)]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul]
      simp [L, Matrix.one_apply, Pi.single_apply]
  calc
    _ = (L.updateCol r (e • (Pi.single r 1 : Z → ℝ))).det := by
      rw [Matrix.det_updateCol_smul, ← diagonalCofactor_eq_det_updateCol]
      exact mul_comm _ _
    _ = ∑ f : Z → Z × X, (Matrix.of fun i j => col j (f j) i).det := by
      rw [← Matrix.det_transpose (L.updateCol r (e • (Pi.single r 1 : Z → ℝ)))]
      have hmat : (L.updateCol r (e • (Pi.single r 1 : Z → ℝ)))ᵀ = Matrix.of (fun j => ∑ u, col j u) := by
        ext j i
        simpa only [Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply] using hcol i j
      rw [hmat]
      change Matrix.detRowAlternating.toMultilinearMap (fun j => ∑ u, col j u) = _
      rw [MultilinearMap.map_sum]
      apply Finset.sum_congr rfl
      intro f _
      exact Matrix.det_transpose (Matrix.of fun i j => col j (f j) i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Matrix.det_transpose (Matrix.of fun i j => col j (f j) i)]
      change Matrix.detRowAlternating.toMultilinearMap
        (fun j => weight j (f j) • fun i => rootedColumn r (fun _ => (f j).1) i j) = _
      rw [MultilinearMap.map_smul_univ]
      have hmat : (fun j i => rootedColumn r (fun _ => (f j).1) i j) =
          (rootedColumn r (fun j => (f j).1))ᵀ := by
        funext j i
        rfl
      rw [hmat]
      change (∏ j, weight j (f j)) * (rootedColumn r (fun j => (f j).1))ᵀ.det = _
      rw [Matrix.det_transpose]
      simp only [weight, Finset.prod_mul_distrib, emissionCoefficient]
      ring

end Expansion

#print axioms det_rootedColumn
#print axioms stationary_diagonalCofactors
#print axioms emission_cofactor_expansion

end Release010
