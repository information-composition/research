import CatalystSize.ApproximateCubic
import CatalystSize.ApproximateSeparation
import Mathlib.Data.Finset.Sort
import CatalystSize.ApproximateClass
import CatalystSize.ApproximateCrossings
import CatalystSize.ApproximateFamily
import CatalystSize.StationaryRestriction
import Mathlib.Data.ENat.Lattice

/-! # Approximate output cost with exact product return -/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.Approximate

/-- Probability rows in the closed simplex. -/
def ProbabilityRows {I Y : Type*} [Fintype Y] (q : I → Y → ℝ) : Prop :=
  (∀ i y, 0 ≤ q i y) ∧ ∀ i, ∑ y, q i y = 1

/-- Outcome zero denotes plus. The classical witness returns its original memory
exactly in product with the approximating output, even on a zero-probability branch. -/
def ApproxFeasible {I X : Type*} [Fintype X] (p : I → X → ℝ) (q : I → Fin 2 → ℝ)
    (ε : ℝ) (b : ℕ) : Prop :=
  1 ≤ b ∧ ∃ qApprox : I → Fin 2 → ℝ, ProbabilityRows qApprox ∧
    (∀ i, |qApprox i 0 - q i 0| ≤ ε) ∧ Nonempty (ClassicalWitness (Fin b) p qApprox)

/-- Minimum feasible label count, with value `⊤` if the set is empty. -/
def Mε {I X : Type*} [Fintype X] (p : I → X → ℝ) (q : I → Fin 2 → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf {n | ∃ b : ℕ, n = (b : ℕ∞) ∧ ApproxFeasible p q ε b}

def tuning (m : ℕ) : ℚ := 1 / (1536 * (m : ℚ))

def Γ : ℝ := κ / (120 * 1536 ^ 2 * 225 ^ 3)

abbrev Grid (m : ℕ) := Fin (13 * m + 1)

def gridNode (m : ℕ) (i : Grid m) : ℚ :=
  -(2 / 3) + ((i.val : ℚ) + 1) / (15 * (13 * (m : ℚ) + 2))

def gridInput (m : ℕ) (i : Grid m) (x : Fin 3) : ℚ := input (tuning m) (gridNode m i) x

def gridOutput (m : ℕ) (i : Grid m) (y : Fin 2) : ℚ := output (tuning m) (gridNode m i) y

abbrev gridP (m : ℕ) (i : Grid m) (x : Fin 3) : ℝ := gridInput m i x
abbrev gridQ (m : ℕ) (i : Grid m) (y : Fin 2) : ℝ := gridOutput m i y

theorem grid_cast_input (m : ℕ) (i : Grid m) (x : Fin 3) :
    gridP m i x = input (tuning m : ℝ) (gridNode m i : ℝ) x := by
  fin_cases x <;> simp [gridP, gridInput, input, t, w, c]

theorem grid_cast_output (m : ℕ) (i : Grid m) (y : Fin 2) :
    gridQ m i y = output (tuning m : ℝ) (gridNode m i : ℝ) y := by
  fin_cases y <;> simp [gridQ, gridOutput, output, Ternary.sign, κ, w]

theorem tuning_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (tuning m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  push_cast [tuning]
  positivity

theorem tuning_le {m : ℕ} (hm : 1 ≤ m) : (tuning m : ℝ) ≤ 1 / 1536 := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast [tuning]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem grid_arc (m : ℕ) (i : Grid m) : Arc (gridNode m i : ℝ) := by
  have hi : (i.val : ℝ) < 13 * (m : ℝ) + 1 := by exact_mod_cast i.isLt
  have hpos : (0 : ℝ) < 15 * (13 * (m : ℝ) + 2) := by positivity
  have h₀ : 0 ≤ ((i.val : ℝ) + 1) / (15 * (13 * (m : ℝ) + 2)) := by positivity
  have h₁ : ((i.val : ℝ) + 1) / (15 * (13 * (m : ℝ) + 2)) ≤ 1 / 15 :=
    (div_le_iff₀ hpos).mpr (by linarith)
  constructor <;>
    push_cast [gridNode] <;> linarith

theorem grid_strictMono (m : ℕ) : StrictMono (fun i : Grid m => (gridNode m i : ℝ)) := by
  intro i j hij
  have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
  push_cast [gridNode]
  gcongr

theorem grid_quantum {m : ℕ} (hm : 1 ≤ m) :
    PositiveNormalized (gridInput m) ∧ PositiveNormalized (gridOutput m) ∧
    ∃ W : FaithfulQubitWitness (gridP m) (gridQ m),
      ∀ i, (W.state i - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef := by
  have hδ := (tuning_pos hm).le
  have hδ' := tuning_le hm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i x
    apply (Rat.cast_pos (K := ℝ)).mp
    change 0 < gridP m i x
    rw [grid_cast_input]
    exact lt_of_lt_of_le (by norm_num) (input_floor hδ hδ' (grid_arc m i) x)
  · intro i
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one, grid_cast_input] using input_sum (tuning m : ℝ) (gridNode m i)
  · intro i y
    apply (Rat.cast_pos (K := ℝ)).mp
    change 0 < gridQ m i y
    rw [grid_cast_output]
    exact lt_of_lt_of_le (by norm_num) (output_floor hδ hδ' (grid_arc m i) y)
  · intro i
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one, grid_cast_output] using output_sum (tuning m : ℝ) (gridNode m i)
  · have hex :
        ∃ W : FaithfulQubitWitness (fun i : Grid m => input (tuning m : ℝ) (gridNode m i : ℝ))
          (fun i => output (tuning m : ℝ) (gridNode m i : ℝ)),
          ∀ i, (W.state i - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef :=
      ⟨quantumWitness (fun i => (gridNode m i : ℝ)) (grid_arc m) hδ hδ',
        fun i => state_floor (grid_arc m i)⟩
    rw [show gridP m = _ from funext fun i => funext (grid_cast_input m i),
      show gridQ m = _ from funext fun i => funext (grid_cast_output m i)]
    exact hex

/-- The explicit rational experiment and the full exclusion assertion of Theorem 1. -/
def ApproxLowerBound : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    PositiveNormalized (gridInput m) ∧ PositiveNormalized (gridOutput m) ∧
    (∃ W : FaithfulQubitWitness (gridP m) (gridQ m),
      ∀ i, (W.state i - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef) ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ m → ¬ ApproxFeasible (gridP m) (gridQ m) (Γ / (m : ℝ) ^ 5) b

/-- Theorem 6, with one constant across all tunings and finite selections. -/
def ApproxFamilyUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (u : I → ℝ), (∀ i, Arc (u i)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 1536 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ b : ℕ, (b : ℝ) ≤ C * ε ^ (-(1 / 4 : ℝ)) ∧
          ApproxFeasible (fun i => input δ (u i)) (fun i => output δ (u i)) ε b

#print axioms grid_quantum

/-- The class dichotomy uses the exact product equations only on the assigned nodes.
The second alternative is the affine response forced by the two complex crossings. -/
def SmallClassResponse : Prop :=
  ∀ (m b : ℕ), 1 ≤ m → b ≤ m →
    ∀ (qApprox : Grid m → Fin 2 → ℝ) (W : ClassicalWitness (Fin b) (gridP m) qApprox),
      PositiveNormalized qApprox →
      ∀ (C : Finset (Fin b)) (U : Finset (Grid m)), C.Nonempty → W.ClosedClass C →
        (∀ i ∈ U, ∀ j ∈ C, 0 < W.state i j) →
        U.card ≤ 8 * C.card - 4 ∨
          ∃ a b' d : ℝ, ∀ i ∈ U, qApprox i 0 =
            a + b' * t (gridNode m i : ℝ) + d * c (gridNode m i : ℝ)

/-- At the stated tolerance no six grid nodes share a single affine fit to the plus output. -/
def SixNodeSeparation : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ U : Finset (Grid m), 6 ≤ U.card →
    ∀ a b d : ℝ, ∃ i ∈ U,
      Γ / (m : ℝ) ^ 5 <
        |a + b * t (gridNode m i : ℝ) + d * c (gridNode m i : ℝ) - gridQ m i 0|

private theorem gridP_positive {m : ℕ} (hm : 1 ≤ m) : PositiveNormalized (gridP m) := by
  refine ⟨fun i x => Rat.cast_pos.mpr ((grid_quantum hm).1.1 i x), fun i => ?_⟩
  simpa only [gridP, Rat.cast_sum, Rat.cast_one] using
    congrArg (fun z : ℚ => (z : ℝ)) ((grid_quantum hm).1.2 i)

private theorem threshold_small {m : ℕ} (hm : 1 ≤ m) : Γ / (m : ℝ) ^ 5 < 1 / 4 := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : 1 ≤ (m : ℝ) ^ 5 := one_le_pow₀ hm'
  apply (div_lt_iff₀ (by positivity)).mpr
  norm_num [Γ, κ]
  linarith

private theorem approx_rows_positive {m : ℕ} (hm : 1 ≤ m) {qApprox : Grid m → Fin 2 → ℝ}
    (hq : ProbabilityRows qApprox)
    (herr : ∀ i, |qApprox i 0 - gridQ m i 0| ≤ Γ / (m : ℝ) ^ 5) :
    PositiveNormalized qApprox := by
  refine ⟨fun i y => ?_, hq.2⟩
  have hfloor (y : Fin 2) : 1 / 4 ≤ gridQ m i y := by
    rw [grid_cast_output]
    exact output_floor (tuning_pos hm).le (tuning_le hm) (grid_arc m i) y
  have hsum := hq.2 i
  have hsum' : ∑ y, gridQ m i y = 1 := by simp only [grid_cast_output, output_sum]
  rw [Fin.sum_univ_two] at hsum hsum'
  have h := abs_le.mp (herr i)
  have hb := threshold_small hm
  fin_cases y
  · change 0 < qApprox i 0
    linarith [hfloor 0, h.1]
  · change 0 < qApprox i 1
    linarith [hfloor 1, h.2]

private theorem class_eq_of_intersection {m b : ℕ} {q : Grid m → Fin 2 → ℝ}
    (W : ClassicalWitness (Fin b) (gridP m) q) {C D : Finset (Fin b)}
    (hC : W.ClosedClass C) (hD : W.ClosedClass D) (h : (C ∩ D).Nonempty) : C = D := by
  obtain ⟨j, hj⟩ := h
  have stay {S : Finset (Fin b)} (hS : W.ClosedClass S) {j k : Fin b} (hj : j ∈ S)
      (hk : Relation.ReflTransGen W.Edge j k) : k ∈ S := by
    induction hk with
    | refl => exact hj
    | tail _ he ih => exact hS.2 _ ih _ he
  obtain ⟨hjC, hjD⟩ := Finset.mem_inter.mp hj
  exact Finset.Subset.antisymm (fun k hk => stay hD hjD (hC.1 j hjC k hk))
    (fun k hk => stay hC hjC (hD.1 j hjD k hk))

/-- Class assignment and counting reduce the exact exclusion to the class dichotomy
and the quantitative estimate on six nodes. Both premises are explicit propositions. -/
theorem approxLowerBound_of_class_response (hclass : SmallClassResponse)
    (hsep : SixNodeSeparation) : ApproxLowerBound := by
  classical
  intro m hm
  obtain ⟨hp, hq, hquantum⟩ := grid_quantum hm
  refine ⟨hp, hq, hquantum, ?_⟩
  intro b _ hb hfeasible
  obtain ⟨_, qApprox, hqApprox, herr, ⟨W⟩⟩ := hfeasible
  have hqpos := approx_rows_positive hm hqApprox herr
  choose C hC hpos hclosed using W.exists_active_class (gridP_positive hm) hqpos
  let classes := Finset.univ.image C
  let fiber (S : Finset (Fin b)) := Finset.univ.filter (fun i => C i = S)
  have hdis : (classes : Set (Finset (Fin b))).PairwiseDisjoint id := by
    intro S hS T hT hne
    change Disjoint S T
    rw [Finset.disjoint_left]
    intro j hjS hjT
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (show S ∈ classes from hS)
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (show T ∈ classes from hT)
    exact hne (class_eq_of_intersection W (hclosed a) (hclosed c) ⟨j, Finset.mem_inter.mpr ⟨hjS, hjT⟩⟩)
  have hsize : ∑ S ∈ classes, S.card ≤ b := by
    have h := Finset.card_le_card (Finset.subset_univ (classes.biUnion id))
    rw [Finset.card_biUnion hdis] at h
    simpa using h
  have hsum : 13 * m + 1 = ∑ S ∈ classes, (fiber S).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ) (t := classes)
        (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have huse (S : Finset (Fin b)) (hS : S ∈ classes) : (fiber S).card ≤ 13 * S.card := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    have hv (j) (hj : j ∈ fiber (C i)) (z) (hz : z ∈ C i) : 0 < W.state j z := by
      have h := (Finset.mem_filter.mp hj).2
      exact hpos j z (h.symm ▸ hz)
    rcases hclass m b hm hb qApprox W hqpos (C i) (fiber (C i)) (hC i) (hclosed i) hv with
      h | ⟨a, b', d, h⟩
    · omega
    · have hlt : (fiber (C i)).card < 6 := by
        by_contra! hn
        obtain ⟨j, hj, hbad⟩ := hsep m hm _ hn a b' d
        rw [← h j hj] at hbad
        exact (not_lt_of_ge (herr j)) hbad
      have : 0 < (C i).card := Finset.card_pos.mpr (hC i)
      omega
  have hsum' := Finset.sum_le_sum huse
  rw [← Finset.mul_sum] at hsum'
  omega

#print axioms approxLowerBound_of_class_response

/-- Restrict a witness to any of its active closed classes and apply the conic dichotomy. -/
theorem smallClassResponse : SmallClassResponse := by
  classical
  intro m b hm hb q W hq C U hC hclosed hactive
  letI : Nonempty (↥C) := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  let u (i : Grid m) : ℝ := gridNode m i
  let δ : ℝ := tuning m
  let B (y : Fin 2) (x : Fin 3) : Matrix C C ℝ :=
    (W.outcome y x).submatrix Subtype.val Subtype.val
  let A (x : Fin 3) := ∑ y, B y x
  have hA (x) (j k : C) : 0 ≤ A x j k := by
    simp only [A, Matrix.sum_apply]
    exact Finset.sum_nonneg fun y _ => W.outcome_nonneg y x j k
  have hnoexit (j) (hj : j ∉ C) (k) (hk : k ∈ C) (y x) : W.outcome y x j k = 0 := by
    exact le_antisymm (le_of_not_gt fun h => hj (hclosed.2 k hk j ⟨y, x, h⟩))
      (W.outcome_nonneg y x j k)
  have havg (i y) (j k : C) : inputAverage (B y) (input δ (u i)) j k = W.average i y j k := by
    simp only [inputAverage, B, ClassicalWitness.average, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, grid_cast_input, δ, u]
  have hT (i) : inputAverage A (input δ (u i)) = ∑ y, inputAverage (B y) (input δ (u i)) := by
    simp only [inputAverage, A, Finset.smul_sum]
    exact Finset.sum_comm
  have htransition (i) (j k : C) : inputAverage A (input δ (u i)) j k = W.transition i j k := by
    simp only [hT, ClassicalWitness.transition, Matrix.sum_apply, havg]
  have hc (i) (k : C) : ∑ j, inputAverage A (input δ (u i)) j k = 1 := by
    simp_rw [htransition]
    rw [← Finset.sum_subtype C (by simp) (fun j => W.transition i j k),
      ← W.transition_column_sum (gridP_positive hm) i k]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp [ClassicalWitness.transition, ClassicalWitness.average, Matrix.sum_apply, hnoexit j hj
      k k.property]
  have hirred (i) (j k : C) :
      Relation.ReflTransGen (fun j k : C => 0 < inputAverage A (input δ (u i)) k j) j k := by
    have lift {a : Fin b} (h : Relation.ReflTransGen W.Edge j a) :
        ∃ ha : a ∈ C, Relation.ReflTransGen
          (fun j k : C => 0 < inputAverage A (input δ (u i)) k j) j ⟨a, ha⟩ := by
      induction h with
      | refl => exact ⟨j.property, Relation.ReflTransGen.refl⟩
      | @tail a b _ he ih =>
        obtain ⟨ha, hpath⟩ := ih
        have hb := hclosed.2 a ha b he
        refine ⟨hb, hpath.tail ?_⟩
        rw [htransition]
        exact (W.transition_pos_iff (gridP_positive hm) i b a).mpr he
    exact (lift (hclosed.1 j j.property k k.property)).choose_spec
  have hreturn (i y) :
      inputAverage (B y) (input δ (u i)) *ᵥ (fun j : C => W.state i j) =
        q i y • (fun j : C => W.state i j) := by
    ext j
    have h := congrFun (W.return_on_closed (gridP_positive hm) hq i C hnoexit y) j.val
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, if_pos j.property] at h ⊢
    simp_rw [havg]
    rw [← h, ← Finset.sum_subtype C (by simp) (fun k => W.average i y j k * W.state i k)]
    calc
      _ = ∑ k ∈ C, W.average i y j k * (if k ∈ C then W.state i k else 0) :=
        Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by simp [hk])
  have hstat (i) :
      inputAverage A (input δ (u i)) *ᵥ (fun j : C => W.state i j) =
        fun j : C => W.state i j := by
    rw [hT, Matrix.sum_mulVec, Finset.sum_congr rfl (fun y _ => hreturn i y),
      ← Finset.sum_smul, hq.2, one_smul]
  have hcard : Fintype.card (↥C) ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ C).trans (by simpa using hb)
  have hsmall : 2 * ((Fintype.card (↥C) - 1 : ℕ) : ℝ) * (96 * δ) < 1 := by
    have hcast : ((Fintype.card (↥C) - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast ((Nat.sub_le _ _).trans hcard)
    have hδ : 0 < δ := tuning_pos hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have he : (m : ℝ) * δ = 1 / 1536 := by
      push_cast [δ, tuning]
      field_simp
    have h := mul_le_mul_of_nonneg_right hcast hδ.le
    linarith
  have h := irreducible_class_dichotomy U u (fun i _ => grid_arc m i)
    (grid_strictMono m).injective.injOn δ (tuning_pos hm).le (tuning_le hm)
    hsmall A (B 0) hA (fun i => q i 0)
    (fun i hi => ⟨fun j => W.state i j, fun j => hactive i hi j j.property, hstat i, hreturn i 0⟩)
    (fun i _ => hc i) (fun i _ => hirred i)
  simpa only [Fintype.card_coe, u] using h

theorem approxLowerBound_of_six_node_separation (hsep : SixNodeSeparation) : ApproxLowerBound :=
  approxLowerBound_of_class_response smallClassResponse hsep

#print axioms smallClassResponse
#print axioms approxLowerBound_of_six_node_separation

private theorem grid_gap {m : ℕ} (hm : 1 ≤ m) {i j : Grid m} (hij : i < j) :
    1 / (225 * (m : ℝ)) ≤ (gridNode m j : ℝ) - (gridNode m i : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hP : 0 < (225 * (m : ℝ)) := by positivity
  have hQ : 0 < 15 * (13 * (m : ℝ) + 2) := by positivity
  have hle : (1 : ℝ) / (225 * m) ≤ 1 / (15 * (13 * (m : ℝ) + 2)) :=
    one_div_le_one_div_of_le hQ (by linarith)
  apply hle.trans
  push_cast [gridNode]
  have h : (1 : ℝ) / (15 * (13 * (m : ℝ) + 2)) ≤
      ((j.val : ℝ) - i.val) / (15 * (13 * (m : ℝ) + 2)) :=
    div_le_div_of_nonneg_right (by linarith) hQ.le
  convert h using 1 <;> ring

private theorem tuning_ratio {m : ℕ} (hm : 1 ≤ m) :
    Γ / (m : ℝ) ^ 5 / (κ * (tuning m : ℝ) ^ 2) = (1 / (225 * (m : ℝ))) ^ 3 / 120 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  push_cast [tuning, Γ, κ]
  field_simp <;> ring

theorem sixNodeSeparation : SixNodeSeparation := by
  intro m hm U hU a b d
  by_contra! he
  let z (i : Fin 6) : Grid m := U.orderEmbOfFin rfl (Fin.castLE hU i.rev)
  have hz (i : Fin 6) : z i ∈ U := U.orderEmbOfFin_mem rfl _
  let u (i : Fin 6) : ℝ := gridNode m (z i)
  let x (i : Fin 6) : ℝ := t (u i)
  let Δ : ℝ := 1 / (225 * (m : ℝ))
  let K : ℝ := κ * (tuning m : ℝ) ^ 2
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hK : 0 < K := by dsimp [K, κ]; positivity [tuning_pos hm]
  have hu (i) : Arc (u i) := grid_arc m (z i)
  have hx (i) : Bias (x i) := t_mem_bias (hu i)
  have hgap (i j : Fin 6) (hij : i < j) : Δ ≤ x j - x i := by
    have hlt : z j < z i := (U.orderEmbOfFin rfl).strictMono
      (show Fin.castLE hU j.rev < Fin.castLE hU i.rev from Fin.rev_lt_rev.mpr hij)
    exact (grid_gap hm hlt).trans (t_gap (hu j) (hu i) ((grid_strictMono m) hlt).le)
  have herr (i : Fin 6) : |signal (x i) -
      ((a - 1 / 2) / K + (b / K) * x i + (d / K) * control (x i))| ≤ Δ ^ 3 / 120 := by
    have h := he (z i) (hz i)
    rw [grid_cast_output] at h
    have hq : output (tuning m : ℝ) (u i) 0 = 1 / 2 + K * signal (x i) := by
      rw [show signal (x i) = -w (u i) from signal_t (hu i)]
      simp [output, Ternary.sign, K] <;> ring
    change |a + b * t (u i) + d * c (u i) - output (tuning m : ℝ) (u i) 0| ≤ _ at h
    rw [hq, ← control_t (hu i)] at h
    rw [← tuning_ratio hm]
    apply (le_div_iff₀ hK).mpr
    have hmul : (signal (x i) -
        ((a - 1 / 2) / K + (b / K) * x i + (d / K) * control (x i))) * K =
        -(a + b * x i + d * control (x i) - (1 / 2 + K * signal (x i))) := by
      field_simp
      ring
    calc
      _ = |(signal (x i) - ((a - 1 / 2) / K + (b / K) * x i +
          (d / K) * control (x i))) * K| := by rw [abs_mul, abs_of_pos hK]
      _ ≤ _ := by rw [hmul, abs_neg]; exact h
  have h := six_bias_error x hx hΔ hgap herr
  have hf : 0 < Δ ^ 3 := by positivity
  linarith

/-- The explicit experiment excludes every classical label count up to the budget,
including at equality in the tolerance. -/
theorem approxLowerBound : ApproxLowerBound :=
  approxLowerBound_of_six_node_separation sixNodeSeparation

#print axioms sixNodeSeparation
#print axioms approxLowerBound

/-- The supremum of approximate costs across the finite faithful qubit experiments. -/
def worstCost (ε : ℝ) : ℕ∞ :=
  sSup {v | ∃ (k : ℕ) (_ : 1 ≤ k) (p : Fin k → Fin 3 → ℝ) (q : Fin k → Fin 2 → ℝ),
    PositiveNormalized p ∧ PositiveNormalized q ∧ Nonempty (FaithfulQubitWitness p q) ∧
    v = Mε p q ε}

theorem worstCost_at_least {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : ε ≤ Γ / (m : ℝ) ^ 5) : ((m + 1 : ℕ) : ℕ∞) ≤ worstCost ε := by
  obtain ⟨hp, hq, ⟨Q, _⟩, he⟩ := approxLowerBound m hm
  have hqp : PositiveNormalized (gridQ m) := by
    refine ⟨fun i y => Rat.cast_pos.mpr (hq.1 i y), fun i => ?_⟩
    simpa only [gridQ, Rat.cast_sum, Rat.cast_one] using
      congrArg (fun z : ℚ => (z : ℝ)) (hq.2 i)
  have hle : Mε (gridP m) (gridQ m) ε ≤ worstCost ε :=
    le_sSup ⟨13 * m + 1, by omega, gridP m, gridQ m, gridP_positive hm, hqp, ⟨Q⟩, rfl⟩
  refine le_trans (le_sInf ?_) hle
  intro n hn
  obtain ⟨b, rfl, h⟩ := hn
  apply ENat.coe_le_coe.mpr
  by_contra! hb
  obtain ⟨hb₁, qApprox, hqApprox, herr, hW⟩ := h
  exact he b hb₁ (by omega)
    ⟨hb₁, qApprox, hqApprox, fun i => (herr i).trans hε, hW⟩

/-- The explicit floor estimate for the worst case in Theorem 1. -/
theorem worstCost_lower {ε : ℝ} (hε : 0 < ε) (hΓ : ε ≤ Γ) :
    ((⌊(Γ / ε) ^ (1 / 5 : ℝ)⌋₊ + 1 : ℕ) : ℕ∞) ≤ worstCost ε := by
  let x := (Γ / ε) ^ (1 / 5 : ℝ)
  have hbase : 1 ≤ Γ / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hx : 1 ≤ x := Real.one_le_rpow hbase (by norm_num)
  let m := ⌊x⌋₊
  have hm : 1 ≤ m := (Nat.one_le_floor_iff x).mpr hx
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxpow : x ^ 5 = Γ / ε := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Γ / ε)]
    norm_num
  have hm₅ : (m : ℝ) ^ 5 ≤ Γ / ε := hxpow ▸ pow_le_pow_left₀ (by positivity) hmx 5
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply worstCost_at_least hm
  apply (le_div_iff₀ (pow_pos hm' _)).mpr
  linarith [(le_div_iff₀ hε).mp hm₅]

#print axioms worstCost_at_least
#print axioms worstCost_lower

private def midpoint {n : ℕ} (j : Fin n) : ℝ :=
  2 / 5 + ((j.val : ℝ) + 1 / 2) / (5 * (n : ℝ))

private theorem midpoint_mem {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : Bias (midpoint j) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h₀ : 0 ≤ ((j.val : ℝ) + 1 / 2) / (5 * (n : ℝ)) := by positivity
  have h₁ : ((j.val : ℝ) + 1 / 2) / (5 * (n : ℝ)) ≤ 1 / 5 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  constructor <;> dsimp [midpoint] <;> linarith

private theorem exists_midpoint {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : Bias x) :
    ∃ j : Fin n, |x - midpoint j| ≤ 1 / (10 * (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let y := (x - 2 / 5) * (5 * (n : ℝ))
  have hy : 0 ≤ y := by
    dsimp [y]
    exact mul_nonneg (sub_nonneg.mpr hx.1) (by positivity)
  have hym : y ≤ n := by
    dsimp [y]
    nlinarith [mul_le_mul_of_nonneg_right hx.2 hn'.le]
  let k := min ⌊y⌋₊ (n - 1)
  have hk : k < n := (min_le_right _ _).trans_lt (by omega)
  have hky : (k : ℝ) ≤ y := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy)
  have hyk : y ≤ (k : ℝ) + 1 := by
    by_cases h : ⌊y⌋₊ ≤ n - 1
    · simpa only [k, min_eq_left h] using (Nat.lt_floor_add_one y).le
    · have he : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n = (n - 1) + 1 by omega)
      simpa only [k, min_eq_right (by omega : n - 1 ≤ ⌊y⌋₊), ← he] using hym
  refine ⟨⟨k, hk⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · dsimp [midpoint]
    have hD : 0 < 5 * (n : ℝ) := by positivity
    have h := (div_le_iff₀ hD).mpr (show (k : ℝ) ≤ (x - 2 / 5) * (5 * (n : ℝ)) from hky)
    have he : (1 / 2 : ℝ) / (5 * (n : ℝ)) = 1 / (10 * (n : ℝ)) := by ring
    rw [add_div, he]
    linarith
  · dsimp [midpoint]
    have hD : 0 < 5 * (n : ℝ) := by positivity
    have h := (le_div_iff₀ hD).mpr (show (x - 2 / 5) * (5 * (n : ℝ)) ≤ (k : ℝ) + 1 from hyk)
    have he : (1 / 2 : ℝ) / (5 * (n : ℝ)) = 1 / (10 * (n : ℝ)) := by ring
    rw [add_div] at h
    rw [add_div, he]
    have hdbl : (1 : ℝ) / (5 * (n : ℝ)) = 2 * (1 / (10 * (n : ℝ))) := by ring
    linarith

private def emissionProb (e : ℝ) (y : Fin 2) : ℝ := (![e, 1 - e] : Fin 2 → ℝ) y

private theorem emission_sum (e : ℝ) : ∑ y, emissionProb e y = 1 := by
  simp [emissionProb, Fin.sum_univ_two]

/-- Retaining a deterministic label converts each row by the averaged sampler of that label. -/
private def retained_witness {I X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
    (p : I → X → ℝ) (tag : I → Z) (a : Z → X → ℝ)
    (ha : ∀ j x, a j x ∈ Set.Icc (0 : ℝ) 1) :
    ClassicalWitness Z p (fun i y => ∑ x, p i x * emissionProb (a (tag i) x) y) := by
  classical
  refine ⟨fun i => Pi.single (tag i) 1,
    fun y x => Matrix.diagonal (fun j => emissionProb (a j x) y), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j = tag i <;> simp [Pi.single_apply, h]
  · intro i
    simp [Pi.single_apply]
  · intro y x j k
    have h : 0 ≤ emissionProb (a k x) y := by
      fin_cases y
      · exact (ha k x).1
      · exact sub_nonneg.mpr (ha k x).2
    by_cases hj : j = k <;> simp [Matrix.diagonal_apply, hj, h]
  · intro x k
    simpa [Matrix.diagonal_apply] using emission_sum (a k x)
  · intro i y
    ext j
    by_cases h : j = tag i <;> simp [h]

private theorem local_emission_bound {δ a b d : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 1536)
    (ha : |a| ≤ 6) (hb : |b| ≤ 3) (hd : |d| ≤ 2 / 5) (x : Fin 3) :
    |κ * (δ ^ 2 * a + δ * b * Ternary.s x + δ * d * e x)| < 1 / 2 := by
  have ht : |Ternary.s x| ≤ 1 / 64 := by fin_cases x <;> norm_num [Ternary.s]
  have he : |e x| ≤ 1 / 96 := by fin_cases x <;> norm_num [e]
  have h : δ ≤ 1 := by linarith
  have hpow : δ ^ 2 ≤ 1 := pow_le_one₀ hδ h
  have ht₁ := mul_le_mul hpow ha (abs_nonneg a) (by norm_num)
  have ht₂ := mul_le_mul (mul_le_mul h hb (abs_nonneg _) (by norm_num)) ht (abs_nonneg _) (by norm_num)
  have ht₃ := mul_le_mul (mul_le_mul h hd (abs_nonneg _) (by norm_num)) he (abs_nonneg _) (by norm_num)
  have hsum := abs_add_le (δ ^ 2 * a + δ * b * Ternary.s x) (δ * d * e x)
  have hsum' := abs_add_le (δ ^ 2 * a) (δ * b * Ternary.s x)
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < κ by norm_num [κ])]
  simp only [abs_mul, abs_of_nonneg hδ, abs_pow] at hsum hsum'
  norm_num [κ]
  linarith

/-- The local construction returns the memory exactly and certifies the cubic error
bound with one label per interval. -/
theorem local_cubic_feasible {I : Type*} (u : I → ℝ) (hu : ∀ i, Arc (u i)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 1536) {n : ℕ} (hn : 1 ≤ n) :
    ApproxFeasible (fun i => input δ (u i)) (fun i => output δ (u i))
      (κ * δ ^ 2 / (250 * (n : ℝ) ^ 3)) n := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  choose tag htag using fun i => exists_midpoint hn (t_mem_bias (hu i))
  choose a b d ha hb hd hfit using fun j : Fin n => local_cubic_fit _ (midpoint_mem hn j)
  let A (j : Fin n) (x : Fin 3) :=
    1 / 2 + κ * (δ ^ 2 * a j + δ * b j * Ternary.s x + δ * d j * e x)
  have hA (j x) : A j x ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_lt.mp (local_emission_bound hδ hδ' (ha j) (hb j) (hd j) x)
    exact ⟨by dsimp [A]; linarith [h.1], by dsimp [A]; linarith [h.2]⟩
  let p (i : I) := input δ (u i)
  let q (i : I) (y : Fin 2) := ∑ x, p i x * emissionProb (A (tag i) x) y
  have hq : ProbabilityRows q := by
    refine ⟨fun i y => Finset.sum_nonneg (fun x _ => mul_nonneg
      (by have h := input_floor hδ hδ' (hu i) x; dsimp [p]; linarith)
      (by fin_cases y; exact (hA _ _).1; exact sub_nonneg.mpr (hA _ _).2)), ?_⟩
    intro i
    simp only [q, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2))), ← Finset.mul_sum,
      emission_sum, mul_one, p, input_sum]
  refine ⟨hn, q, hq, fun i => ?_, ⟨retained_witness p tag A hA⟩⟩
  have hq' : q i 0 =
      1 / 2 + κ * δ ^ 2 * (a (tag i) + b (tag i) * t (u i) + d (tag i) * c (u i)) := by
    change (∑ x, input δ (u i) x * A (tag i) x) = _
    simp only [A, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm (input δ (u i) _) κ,
      show ∀ x, input δ (u i) x * (δ * b (tag i) * Ternary.s x) =
        (δ * b (tag i)) * (input δ (u i) x * Ternary.s x) from fun _ => by ring,
      show ∀ x, input δ (u i) x * (δ * d (tag i) * e x) =
        (δ * d (tag i)) * (input δ (u i) x * e x) from fun _ => by ring,
      ← Finset.mul_sum, ← Finset.sum_mul, input_s, input_e, input_sum]
    ring
  have hq'' : output δ (u i) 0 = 1 / 2 + κ * δ ^ 2 * signal (t (u i)) := by
    simp [output, Ternary.sign, signal_t (hu i)] <;> ring
  change |q i 0 - output δ (u i) 0| ≤ _
  rw [hq', hq'', ← control_t (hu i)]
  let L := a (tag i) + b (tag i) * t (u i) + d (tag i) * control (t (u i))
  rw [show 1 / 2 + κ * δ ^ 2 * L - (1 / 2 + κ * δ ^ 2 * signal (t (u i))) =
    κ * δ ^ 2 * (L - signal (t (u i))) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ (κ : ℝ) * δ ^ 2 by unfold κ; positivity), abs_sub_comm]
  have h := hfit (tag i) (t (u i)) (t_mem_bias (hu i))
  have hpow := pow_le_pow_left₀ (abs_nonneg _) (htag i) 3
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
    (show 0 ≤ (κ : ℝ) * δ ^ 2 by unfold κ; positivity)).trans_eq ?_
  field_simp
  ring

#print axioms local_cubic_feasible

/-- The exact part of Theorem 6, on the entire arc at once. The spherical
representation is intended to supply this premise with a uniform constant. -/
def ExactConicLift : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 1536 →
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C / δ ^ 2 ∧
      Nonempty (ClassicalWitness (Fin n)
        (fun u : {u : ℝ // Arc u} => input δ u.val)
        (fun u : {u : ℝ // Arc u} => output δ u.val))

private theorem approx_mono {I X : Type*} [Fintype X] {p : I → X → ℝ} {q : I → Fin 2 → ℝ}
    {ε η : ℝ} {n : ℕ} (hε : ε ≤ η) (h : ApproxFeasible p q ε n) :
    ApproxFeasible p q η n := by
  obtain ⟨hn, q', hq, he, hW⟩ := h
  exact ⟨hn, q', hq, fun i => (he i).trans hε, hW⟩

/-- Combining the verified local construction with an exact conic lift gives
the uniform upper exponent of Theorem 6. -/
theorem approxFamilyUpper_of_exactConicLift (lift : ExactConicLift) : ApproxFamilyUpper := by
  obtain ⟨C, hC, hLift⟩ := lift
  refine ⟨max C 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro I _ _ u hu δ hδ hδ' ε hε hε'
  let R := ε ^ (-(1 / 4 : ℝ))
  let S := ε ^ (1 / 8 : ℝ)
  have hR : 1 ≤ R := by
    dsimp [R]
    simpa using Real.rpow_le_rpow_of_nonpos hε hε' (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  have hS : 0 < S := Real.rpow_pos_of_pos hε _
  have hSS : S ^ 2 = ε ^ (1 / 4 : ℝ) := by
    dsimp [S]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hSR : S ^ 2 * R = 1 := by
    rw [hSS]
    dsimp [R]
    rw [← Real.rpow_add hε]
    norm_num
  by_cases hlarge : S ≤ δ
  · obtain ⟨n, hn, hnC, ⟨W⟩⟩ := hLift δ hδ hδ'
    refine ⟨n, hnC.trans ?_, ?_⟩
    · apply (div_le_iff₀ (pow_pos hδ _)).mpr
      have hδ₂ := pow_le_pow_left₀ hS.le hlarge 2
      calc
        C = C * (S ^ 2 * R) := by rw [hSR, mul_one]
        _ ≤ C * (δ ^ 2 * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ₂ (by linarith)) hC.le
        _ ≤ max C 2 * R * δ ^ 2 := by
          rw [mul_comm (δ ^ 2), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by positivity)
    · refine ⟨hn, fun i => output δ (u i), ⟨?_, fun i => output_sum δ (u i)⟩,
        fun i => by simpa using hε.le, ⟨?_⟩⟩
      · intro i y
        have h := output_floor hδ.le hδ' (hu i) y
        linarith
      · let toArc (i : I) : {u : ℝ // Arc u} := ⟨u i, hu i⟩
        exact ⟨fun i => W.state (toArc i), W.outcome, fun i => W.state_nonneg (toArc i),
          fun i => W.state_sum (toArc i), W.outcome_nonneg, W.column_stochastic,
          fun i => W.product_return (toArc i)⟩
  · let n := ⌈R⌉₊
    have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by linarith)
    have hnR : R ≤ (n : ℝ) := Nat.le_ceil R
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨n, ?_, approx_mono ?_ (local_cubic_feasible u hu hδ.le hδ' hn)⟩
    · calc
        (n : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one (show 0 ≤ R by linarith)).le
        _ ≤ 2 * R := by linarith
        _ ≤ max C 2 * R := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    · have hR₃ : R ^ 3 * ε = S ^ 2 := by
        rw [hSS]
        have he : R ^ 3 = ε ^ (-(1 / 4 : ℝ) * (3 : ℝ)) :=
          (Real.rpow_mul_natCast hε.le _ 3).symm
        calc
          _ = ε ^ (-(1 / 4 : ℝ) * (3 : ℝ)) * ε ^ (1 : ℝ) := by rw [Real.rpow_one, he]
          _ = _ := by rw [← Real.rpow_add hε]; norm_num
      have hδ₂ := pow_le_pow_left₀ hδ.le (le_of_not_ge hlarge) 2
      have hn₃ := pow_le_pow_left₀ (show 0 ≤ R by linarith) hnR 3
      have hprod : δ ^ 2 ≤ (n : ℝ) ^ 3 * ε := hδ₂.trans
        (hR₃ ▸ mul_le_mul_of_nonneg_right hn₃ hε.le)
      apply (div_le_iff₀ (by positivity)).mpr
      have hκ : (κ : ℝ) * δ ^ 2 ≤ δ ^ 2 := by
        apply mul_le_of_le_one_left (by positivity)
        norm_num [κ]
      have hnn : 0 ≤ (n : ℝ) ^ 3 * ε := by positivity
      linarith [hκ.trans hprod]

#print axioms approxFamilyUpper_of_exactConicLift

private def relabel {I X Y Z Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Z']
    {p : I → X → ℝ} {q : I → Y → ℝ} (W : ClassicalWitness Z p q) (e : Z' ≃ Z) :
    ClassicalWitness Z' p q where
  state i j := W.state i (e j)
  outcome y x j k := W.outcome y x (e j) (e k)
  state_nonneg i j := W.state_nonneg i (e j)
  state_sum i := (e.sum_comp (W.state i)).trans (W.state_sum i)
  outcome_nonneg y x j k := W.outcome_nonneg y x (e j) (e k)
  column_stochastic x k := by
    have he (y : Y) : (∑ j, W.outcome y x (e j) (e k)) = ∑ j, W.outcome y x j (e k) :=
      e.sum_comp (fun j => W.outcome y x j (e k))
    simp_rw [he]
    exact W.column_stochastic x (e k)
  product_return i y := by
    funext j
    have h := congrFun (W.product_return i y) (e j)
    have he (x : X) : (∑ k, W.outcome y x (e j) (e k) * W.state i (e k)) =
        ∑ k, W.outcome y x (e j) k * W.state i k :=
      e.sum_comp (fun k => W.outcome y x (e j) k * W.state i k)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct] at h ⊢
    simp_rw [he]
    exact h

/-- The explicit error exclusion, with the label alphabet of an arbitrary finite competitor
and the failing hypothesis quantified directly. -/
theorem error_at_some_hypothesis {m : ℕ} (hm : 1 ≤ m) {Z : Type*} [Fintype Z] [Nonempty Z]
    (hZ : Fintype.card Z ≤ m) (qApprox : Grid m → Fin 2 → ℝ)
    (hq : ProbabilityRows qApprox) (W : ClassicalWitness Z (gridP m) qApprox) :
    ∃ i, Γ / (m : ℝ) ^ 5 < |qApprox i 0 - gridQ m i 0| := by
  by_contra! h
  have hb : 1 ≤ Fintype.card Z := Fintype.card_pos
  exact (approxLowerBound m hm).2.2.2 _ hb hZ
    ⟨hb, qApprox, hq, h, ⟨relabel W (Fintype.equivFin Z).symm⟩⟩

#print axioms error_at_some_hypothesis

end Release010.Approximate
