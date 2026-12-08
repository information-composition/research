import AllCutsExact.Algebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! Coordinate-level tensor definitions and the exact arbitrary-site rank-one base case.
Coordinate spaces carry their usual finite product topology, equal to the norm topology
in each finite tensor format. No result is assumed about higher-rank tensors. -/
namespace ICLab.AllCuts
open scoped BigOperators
noncomputable section

variable {N : ℕ}
abbrev Index (d : Fin N → ℕ) := (i : Fin N) → Fin (d i)
abbrev Tensor (K : Type) (d : Fin N → ℕ) := Index d → K
abbrev PartIndex (d : Fin N → ℕ) (S : Finset (Fin N)) :=
  (i : ↥S) → Fin (d i.val)

variable {K : Type} [Field K] {d : Fin N → ℕ}

/-- Fill the two disjoint sides of a physical cut with their two arguments. -/
def glue (S : Finset (Fin N)) (u : PartIndex d S) (v : PartIndex d Sᶜ) : Index d :=
  fun i => if hi : i ∈ S then u ⟨i,hi⟩ else v ⟨i,by simpa using hi⟩

/-- The actual bipartite coefficient matrix (distinct rows and columns, no extra copies). -/
def flatten (T : Tensor K d) (S : Finset (Fin N)) :
    Matrix (PartIndex d S) (PartIndex d Sᶜ) K := fun u v => T (glue S u v)

def AllCutRankLE (T : Tensor K d) (r : ℕ) : Prop :=
  ∀ S, (flatten T S).rank ≤ r

/-- An ordinary physical CP sum with at most b terms (zero weights allow padding). -/
def HasCP (T : Tensor K d) (b : ℕ) : Prop :=
  ∃ (c : Fin b → K) (f : Fin b → (i : Fin N) → Fin (d i) → K),
       ∀ x, T x = ∑ j, c j * ∏ i, f j i (x i)

/-- Euclidean border rank in the finite complex coefficient space. -/
def HasBorderCP (T : Tensor ℂ d) (b : ℕ) : Prop :=
  T ∈ closure {y : Tensor ℂ d | HasCP y b}

theorem HasCP.toBorder {T : Tensor ℂ d} {b : ℕ} (h : HasCP T b) :
    HasBorderCP T b := subset_closure h

def restrictTo (S : Finset (Fin N)) (x : Index d) : PartIndex d S := fun i => x i.val
def patch (S : Finset (Fin N)) (x b : Index d) : Index d :=
  fun i => if i ∈ S then x i else b i

@[simp] theorem glue_restrict (S : Finset (Fin N)) (x b : Index d) :
    glue S (restrictTo S x) (restrictTo Sᶜ b) = patch S x b := by
  funext i
  by_cases hi : i ∈ S <;> simp [glue, restrictTo, patch, hi]

@[simp] theorem patch_self (S : Finset (Fin N)) (x : Index d) : patch S x x = x := by
  funext i
  simp [patch]

@[simp] theorem patch_empty (x b : Index d) : patch ∅ x b = b := by
  funext i
  simp [patch]

@[simp] theorem patch_univ (x b : Index d) : patch Finset.univ x b = x := by
  funext i
  simp [patch]

/-- A rank-one cut forces the coordinate crossover equation at any two physical tuples. -/
theorem cut_crossover (T : Tensor K d) (S : Finset (Fin N))
    (h : (flatten T S).rank ≤ 1) (x b : Index d) :
    T x * T b = T (patch S x b) * T (patch S b x) := by
  simpa [flatten] using
    minor2_eq_of_rank_le_one (flatten T S) h
      (restrictTo S x) (restrictTo S b) (restrictTo Sᶜ x) (restrictTo Sᶜ b)

theorem patch_singleton_update (i : Fin N) (x b : Index d) :
    patch {i} x b = Function.update b i (x i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [patch]
  · simp [patch, h]

/-- Rank-one extraction from a single genuine nonzero coefficient; no coordinate
or local dimension is required to be invertible. Only singleton cuts are used. -/
theorem rankOne_coordinate_factorization (T : Tensor K d)
    (h : ∀ i : Fin N, (flatten T {i}).rank ≤ 1) (b : Index d) (hb : T b ≠ 0)
    (x : Index d) :
    T x = T b * ∏ i, T (Function.update b i (x i)) / T b := by
  let f : Fin N → K := fun i => T (Function.update b i (x i)) / T b
  have claim (s : Finset (Fin N)) : T (patch s x b) / T b = ∏ i ∈ s, f i := by
    induction s using Finset.induction_on with
    | empty => simp [hb]
    | @insert i s hi ih =>
      let z := patch (insert i s) x b
      have hp : patch {i} z b = Function.update b i (x i) := by
        rw [patch_singleton_update]
        simp [z, patch]
      have hq : patch {i} b z = patch s x b := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z, patch, hi]
        · by_cases hs : j ∈ s <;> simp [z, patch, hj, hs]
      have he := cut_crossover T {i} (h i) z b
      rw [hp, hq] at he
      rw [Finset.prod_insert hi, ← ih]
      change T z / T b = (T (Function.update b i (x i)) / T b) * (T (patch s x b) / T b)
      field_simp [hb]
      linear_combination he
  have e := claim Finset.univ
  simp only [patch_univ] at e
  change T x = T b * ∏ i, f i
  calc
    T x = T b * (T x / T b) := by field_simp
    _ = T b * ∏ i, f i := by rw [e]

/-- The full arbitrary-site exact rank-one base case, including the zero tensor. -/
theorem rankOne_hasCP (T : Tensor K d) (h : ∀ i : Fin N, (flatten T {i}).rank ≤ 1) :
    HasCP T 1 := by
  classical
  by_cases hn : ∃ b, T b ≠ 0
  · obtain ⟨b,hb⟩ := hn
    refine ⟨fun _ => T b, fun _ i t => T (Function.update b i t) / T b, ?_⟩
    intro x
    simpa using rankOne_coordinate_factorization T h b hb x
  · exact ⟨fun _ => 0, fun _ _ _ => 0, fun x => by simpa using not_not.mp (fun h => hn ⟨x,h⟩)⟩

theorem allCutRank_one_hasBorderCP (T : Tensor ℂ d) (h : AllCutRankLE T 1) :
    HasBorderCP T 1 := (rankOne_hasCP T (fun i => h {i})).toBorder

end
end ICLab.AllCuts
