import CatalystSize.Approximate
import CatalystSize.SharpClass
import CatalystSize.SharpSlope
import CatalystSize.SharpCurvature

/-! # The explicit lower bound at error of order the inverse fourth power -/

open scoped ComplexOrder Matrix
noncomputable section
namespace Release010.Sharp

open Approximate (ApproxFeasible ProbabilityRows Mε worstCost)

/-- The sharp lower bound in terms of the minimum over all classical witnesses. -/
def SharpLowerBound : Prop :=
  0 < α ∧ ∀ m : ℕ, 1 ≤ m →
    PositiveNormalized (gridInput m) ∧ PositiveNormalized (gridOutput m) ∧
    Nonempty (FaithfulQubitWitness (gridP m) (gridQ m)) ∧
    ∀ ε : ℝ, ε ≤ (α : ℝ)/(m : ℝ)^4 → ((m+1 : ℕ) : ℕ∞) ≤ Mε (gridP m) (gridQ m) ε

private theorem threshold_small {m : ℕ} (hm : 1 ≤ m) : (α : ℝ)/(m : ℝ)^4 < 1/4 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : 1 ≤ (m : ℝ)^4 := one_le_pow₀ hm'
  apply (div_lt_iff₀ (by positivity)).mpr
  norm_num [α, κ, d, η, width, left, right]
  linarith

private theorem approx_rows_positive {m : ℕ} (hm : 1 ≤ m) {q : Grid m → Fin 2 → ℝ}
    (hq : ProbabilityRows q)
    (herr : ∀ i, |q i 0 - gridQ m i 0| ≤ (α : ℝ)/(m : ℝ)^4) :
    PositiveNormalized q := by
  refine ⟨fun i y => ?_, hq.2⟩
  have hfloor (y : Fin 2) : 1/4 ≤ gridQ m i y := by
    rw [grid_cast_output]
    exact output_floor (tuning_pos hm).le (tuning_le hm) (node_in_arc m i) y
  have hsum := hq.2 i
  have hsum' := (gridQ_positive hm).2 i
  rw [Fin.sum_univ_two] at hsum hsum'
  have h := abs_le.mp (herr i)
  have hb := threshold_small hm
  fin_cases y
  · change 0 < q i 0
    linarith [hfloor 0, h.1]
  · change 0 < q i 1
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
theorem class_cover_bound {m b : ℕ} (hm : 1 ≤ m) (hb : b ≤ m)
    {q : Grid m → Fin 2 → ℝ} (W : ClassicalWitness (Fin b) (gridP m) q)
    (hq : PositiveNormalized q) (herr : ∀ i, |q i 0 - gridQ m i 0| ≤ (α : ℝ)/(m : ℝ)^4)
    (C : Finset (Fin b)) (U : Finset (Grid m)) (hC : C.Nonempty) (hclosed : W.ClosedClass C)
    (hactive : ∀ i ∈ U, ∀ j ∈ C, 0 < W.state i j) :
    U.card ≤ max 2 (8*C.card-4) := by
  classical
  letI : Nonempty (↥C) := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  let z (i : Grid m) : ℝ := node m i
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
  have havg (i y) (j k : C) : inputAverage (B y) (input δ (z i)) j k = W.average i y j k := by
    simp only [inputAverage, B, ClassicalWitness.average, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.submatrix_apply, grid_cast_input, δ, z]
  have hT (i) : inputAverage A (input δ (z i)) = ∑ y, inputAverage (B y) (input δ (z i)) := by
    simp only [inputAverage, A, Finset.smul_sum]
    exact Finset.sum_comm
  have htransition (i) (j k : C) : inputAverage A (input δ (z i)) j k = W.transition i j k := by
    simp only [hT, ClassicalWitness.transition, Matrix.sum_apply, havg]
  have hBA (x) (j k : C) : B 0 x j k ≤ A x j k := by
    simp only [A, Fin.sum_univ_two]
    exact le_add_of_nonneg_right (W.outcome_nonneg 1 x j k)
  have hc (x : Fin 3) (k : C) : ∑ j, A x j k = 1 := by
    simp only [A, Matrix.sum_apply]
    rw [Finset.sum_comm, ← W.column_stochastic x k]
    apply Finset.sum_congr rfl
    intro y _
    simp only [B, Matrix.submatrix_apply]
    rw [← Finset.sum_subtype C (by simp) (fun j => W.outcome y x j k)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hnoexit j hj k k.property y x)
  have hirred (i) (j k : C) :
      Relation.ReflTransGen (fun j k : C => 0 < inputAverage A (input δ (z i)) k j) j k := by
    have lift {a : Fin b} (h : Relation.ReflTransGen W.Edge j a) :
        ∃ ha : a ∈ C, Relation.ReflTransGen
          (fun j k : C => 0 < inputAverage A (input δ (z i)) k j) j ⟨a, ha⟩ := by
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
      inputAverage (B y) (input δ (z i)) *ᵥ (fun j : C => W.state i j) =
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
      inputAverage A (input δ (z i)) *ᵥ (fun j : C => W.state i j) =
        fun j : C => W.state i j := by
    rw [hT, Matrix.sum_mulVec, Finset.sum_congr rfl (fun y _ => hreturn i y),
      ← Finset.sum_smul, hq.2, one_smul]
  have hcard : Fintype.card (↥C) ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ C).trans (by simpa using hb)
  have hsmall : 2 * ((Fintype.card (↥C) - 1 : ℕ) : ℝ) * (192 * δ) < 1 := by
    have hcast : ((Fintype.card (↥C) - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast ((Nat.sub_le _ _).trans hcard)
    have hδ : 0 < δ := tuning_pos hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have he : (m : ℝ) * δ = (d : ℝ) := by
      push_cast [δ, tuning, d]
      field_simp
    have h := mul_le_mul_of_nonneg_right hcast hδ.le
    norm_num [d] at he
    linarith
  have response := irreducible_class_response U z (fun i _ => node_in_arc m i)
    (node_strictMono m).injective.injOn δ (tuning_pos hm) (tuning_le hm)
    hsmall A (B 0) hA (fun x j k => W.outcome_nonneg 0 x j k) hBA hc (fun i => q i 0)
    (fun i hi => ⟨fun j => W.state i j, fun j => hactive i hi j j.property, hstat i, hreturn i 0⟩)
    (fun i _ => hirred i)
  rcases response with h | ⟨a,b',c,hfit,hglobal⟩
  · exact (by simpa only [Fintype.card_coe] using h : U.card ≤ 8*C.card-4).trans (le_max_right _ _)
  · have hs := rare_slope_bound (tuning_pos hm) (tuning_le hm) hglobal
    have hlt : U.card ≤ 2 := by
      by_contra! hbad
      obtain ⟨j,hj,he⟩ := inflectionSeparation m hm U (by omega) a b' c hs
      rw [← hfit j hj] at he
      exact (not_lt_of_ge (herr j)) he
    exact hlt.trans (le_max_left _ _)

private theorem excluded_at_threshold {m b : ℕ} (hm : 1 ≤ m)
    (hb : b ≤ m) : ¬ ApproxFeasible (gridP m) (gridQ m) ((α : ℝ)/(m : ℝ)^4) b := by
  classical
  intro hfeasible
  obtain ⟨_, q, hq, herr, ⟨W⟩⟩ := hfeasible
  have hqpos := approx_rows_positive hm hq herr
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
  have hsum : 8 * m + 1 = ∑ S ∈ classes, (fiber S).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ) (t := classes)
        (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have huse (S : Finset (Fin b)) (hS : S ∈ classes) : (fiber S).card ≤ 8*S.card := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    have hv (j) (hj : j ∈ fiber (C i)) (z) (hz : z ∈ C i) : 0 < W.state j z := by
      have h := (Finset.mem_filter.mp hj).2
      exact hpos j z (h.symm ▸ hz)
    have h := class_cover_bound hm hb W hqpos herr _ _ (hC i) (hclosed i) hv
    have hc : 0 < (C i).card := Finset.card_pos.mpr (hC i)
    exact h.trans (max_le (by omega) (by omega))
  have hsum' := Finset.sum_le_sum huse
  rw [← Finset.mul_sum] at hsum'
  omega

/-- At any tolerance at most the threshold, every budget through `m` fails. -/
theorem not_approxFeasible {m b : ℕ} (hm : 1 ≤ m) (hb : b ≤ m)
    {ε : ℝ} (hε : ε ≤ (α : ℝ)/(m : ℝ)^4) :
    ¬ ApproxFeasible (gridP m) (gridQ m) ε b := by
  rintro ⟨hb₁,q,hq,herr,hW⟩
  exact excluded_at_threshold hm hb
    ⟨hb₁,q,hq,fun i => (herr i).trans hε,hW⟩

/-- The explicit lower bound, expressed as the minimum unrestricted label count. -/
theorem sharpLowerBound : SharpLowerBound := by
  refine ⟨alpha_pos, fun m hm => ?_⟩
  obtain ⟨hP,hQ,hW⟩ := grid_quantum hm
  refine ⟨hP,hQ,hW, ?_⟩
  intro ε hε
  apply le_sInf
  rintro n ⟨b,rfl,h⟩
  apply ENat.coe_le_coe.mpr
  by_contra! hb
  exact not_approxFeasible hm (by omega) hε h

theorem worstCost_at_least {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : ε ≤ (α : ℝ)/(m : ℝ)^4) : ((m+1 : ℕ) : ℕ∞) ≤ worstCost ε := by
  obtain ⟨_,_,hW,hcost⟩ := sharpLowerBound.2 m hm
  exact (hcost ε hε).trans (le_sSup ⟨8*m+1, by omega, gridP m, gridQ m,
    gridP_positive hm, gridQ_positive hm, hW, rfl⟩)

/-- The uniform lower bound on the supremum over all finite experiments. -/
theorem worstCost_lower {ε : ℝ} (hε : 0 < ε) (hα : ε ≤ (α : ℝ)) :
    ((⌊((α : ℝ)/ε)^(1/4 : ℝ)⌋₊+1 : ℕ) : ℕ∞) ≤ worstCost ε := by
  let x := ((α : ℝ)/ε)^(1/4 : ℝ)
  have hbase : 1 ≤ (α : ℝ)/ε := (le_div_iff₀ hε).mpr (by linarith)
  have hx : 1 ≤ x := Real.one_le_rpow hbase (by norm_num)
  let m := ⌊x⌋₊
  have hm : 1 ≤ m := (Nat.le_floor_iff (show 0 ≤ x by linarith)).2 (by simpa using hx)
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxpow : x^4 = (α : ℝ)/ε := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (α : ℝ)/ε)]
    norm_num
  have hm₄ : (m : ℝ)^4 ≤ (α : ℝ)/ε := hxpow ▸ pow_le_pow_left₀ (by positivity) hmx 4
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply worstCost_at_least hm
  apply (le_div_iff₀ (pow_pos hm' _)).mpr
  linarith [(le_div_iff₀ hε).mp hm₄]

#print axioms class_cover_bound
#print axioms not_approxFeasible
#print axioms sharpLowerBound
#print axioms worstCost_at_least
#print axioms worstCost_lower

end Release010.Sharp
