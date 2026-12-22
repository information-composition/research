import CatalystSize.TwoThirds.Classes
import CatalystSize.TwoThirds.Quantum

/-! # The universal two-thirds lower bound

Construction D2 of `proof/D2-lower-bound.md` (§3) at word length `r = 1`, with
`u = m^(-1/2)` and `8m` equally spaced nodes in `[u/4, u/2]`. For every `m ≥ 2^128` the
table has a faithful qubit witness, and at tolerance `δ = c u/m = c m^(-3/2)`,
`c = 2^-320`, no classical helper on fewer than `m` labels is feasible. Choosing
`m = ⌊(c/ε)^(2/3)⌋` gives `W(ε) ≥ (2^-320/ε)^(2/3) - 1` for `0 < ε ≤ 2^-512`. -/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.TwoThirds

open Approximate (ApproxFeasible ProbabilityRows Mε worstCost)

section
variable {m : ℕ} (hm : 2 ^ 128 ≤ m)
include hm

/-- The faithful qubit witness for the table. -/
theorem tab_quantum : Nonempty (FaithfulQubitWitness (tabP m) (tabQ m)) := by
  obtain ⟨A, hcp, htp, hret⟩ := quantum_raw hm
  refine ⟨⟨fun k => qstate (node m k), A, fun _ => qstate_posDef _, fun _ => qstate_trace _,
    hcp, htp, fun k y => ?_⟩⟩
  have ⟨h1, h2⟩ := node_bounds hm k
  have hu := uu_pos hm
  have hS := (SS_bounds hm (by linarith) h2).1
  have hSne : (SS m (node m k) : ℂ) ≠ 0 := by
    exact_mod_cast (show SS m (node m k) ≠ 0 by linarith)
  have h := hret (node m k) (by linarith) h2 y
  simp only [tabP, tabQ, pRow, qRow, Complex.ofReal_div]
  have : ∑ x, ((raw m (node m k) x : ℂ) / (SS m (node m k) : ℂ)) • A y x (qstate (node m k)) =
      (SS m (node m k) : ℂ)⁻¹ • ∑ x, (raw m (node m k) x : ℂ) • A y x (qstate (node m k)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [smul_smul, div_eq_inv_mul]
  rw [this, h, smul_smul, div_eq_inv_mul]

private theorem class_eq_of_intersection {b : ℕ} {q : Fin (8 * m) → Fin 2 → ℝ}
    (W : ClassicalWitness (Fin b) (tabP m) q) {C D : Finset (Fin b)}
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

/-- The approximating rows are strictly positive at tolerance `δ`. -/
private theorem approx_rows_positive {q : Fin (8 * m) → Fin 2 → ℝ} (hq : ProbabilityRows q)
    (herr : ∀ i, |q i 0 - tabQ m i 0| ≤ dlt m) : PositiveNormalized q := by
  refine ⟨fun i y => ?_, hq.2⟩
  have ⟨h1, h2⟩ := node_bounds hm i
  have hu := uu_pos hm
  have hu1 := uu_small hm
  have hS := SS_bounds hm (by linarith) h2
  have hsum := hq.2 i
  rw [Fin.sum_univ_two] at hsum
  have h := abs_le.mp (herr i)
  have hd : dlt m ≤ 1 / 100 := by
    rw [dlt_eq hm]
    have : uu m ^ 3 ≤ 1 := pow_le_one₀ hu.le (hu1.trans (by norm_num))
    have hc := cst_le
    have hc0 := cst_pos
    have : cst * uu m ^ 3 ≤ cst := mul_le_of_le_one_right hc0.le this
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 100 := by norm_num
    linarith
  have hta : |node m i| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hg0 := (gg_bounds 0 hta).1
  have hg1 := (gg_bounds 1 hta).1
  have hA0 := AA0_ge hm (by linarith) h2
  have hA1 := (AA1_pos hm (by linarith) h2)
  have hq0 : 1 / 4 ≤ tabQ m i 0 := by
    simp only [tabQ, qRow, rawOut]
    rw [le_div_iff₀ (by linarith)]; linarith
  have hq1 : 1 / 12 ≤ tabQ m i 1 := by
    simp only [tabQ, qRow, rawOut]
    rw [le_div_iff₀ (by linarith)]; linarith
  have hsQ := (tab_positive hm).2.2 i
  rw [Fin.sum_univ_two] at hsQ
  fin_cases y
  · change 0 < q i 0; linarith [h.1]
  · change 0 < q i 1; linarith [h.2]

/-- Every active closed class of a competitor serves at most `8n - 4` nodes. -/
theorem class_cover {b : ℕ} (hb : b ≤ m) {q : Fin (8 * m) → Fin 2 → ℝ}
    (W : ClassicalWitness (Fin b) (tabP m) q) (hq : PositiveNormalized q)
    (herr : ∀ i, |q i 0 - tabQ m i 0| ≤ dlt m)
    (C : Finset (Fin b)) (U : Finset (Fin (8 * m))) (hC : C.Nonempty) (hclosed : W.ClosedClass C)
    (hactive : ∀ i ∈ U, ∀ j ∈ C, 0 < W.state i j) :
    U.card ≤ 8 * C.card - 4 := by
  classical
  letI : Nonempty (↥C) := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have hP := (tab_positive hm).1
  let B (y : Fin 2) (x : Fin 3) : Matrix C C ℝ :=
    (W.outcome y x).submatrix Subtype.val Subtype.val
  let A (x : Fin 3) := ∑ y, B y x
  have hnoexit (j) (hj : j ∉ C) (k) (hk : k ∈ C) (y x) : W.outcome y x j k = 0 := by
    exact le_antisymm (le_of_not_gt fun h => hj (hclosed.2 k hk j ⟨y, x, h⟩))
      (W.outcome_nonneg y x j k)
  have havg (i y) (j k : C) : inputAverage (B y) (tabP m i) j k = W.average i y j k := by
    simp only [inputAverage, B, ClassicalWitness.average, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.submatrix_apply]
  have hT (i) : inputAverage A (tabP m i) = ∑ y, inputAverage (B y) (tabP m i) := by
    simp only [inputAverage, A, Finset.smul_sum]
    exact Finset.sum_comm
  have htransition (i) (j k : C) : inputAverage A (tabP m i) j k = W.transition i j k := by
    simp only [hT, ClassicalWitness.transition, Matrix.sum_apply, havg]
  have hc (x : Fin 3) (k : C) : ∑ y, ∑ j, B y x j k = 1 := by
    rw [← W.column_stochastic x k]
    apply Finset.sum_congr rfl
    intro y _
    simp only [B, Matrix.submatrix_apply]
    rw [← Finset.sum_subtype C (by simp) (fun j => W.outcome y x j k)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hnoexit j hj k k.property y x)
  have hirred (i) (j k : C) :
      Relation.ReflTransGen (fun j k : C => 0 < inputAverage A (tabP m i) k j) j k := by
    have lift {a : Fin b} (h : Relation.ReflTransGen W.Edge j a) :
        ∃ ha : a ∈ C, Relation.ReflTransGen
          (fun j k : C => 0 < inputAverage A (tabP m i) k j) j ⟨a, ha⟩ := by
      induction h with
      | refl => exact ⟨j.property, Relation.ReflTransGen.refl⟩
      | @tail a b _ he ih =>
        obtain ⟨ha, hpath⟩ := ih
        have hb := hclosed.2 a ha b he
        refine ⟨hb, hpath.tail ?_⟩
        rw [htransition]
        exact (W.transition_pos_iff hP i b a).mpr he
    exact (lift (hclosed.1 j j.property k k.property)).choose_spec
  have hreturn (i y) :
      inputAverage (B y) (tabP m i) *ᵥ (fun j : C => W.state i j) =
        q i y • (fun j : C => W.state i j) := by
    ext j
    have h := congrFun (W.return_on_closed hP hq i C hnoexit y) j.val
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, if_pos j.property] at h ⊢
    simp_rw [havg]
    rw [← h, ← Finset.sum_subtype C (by simp) (fun k => W.average i y j k * W.state i k)]
    calc
      _ = ∑ k ∈ C, W.average i y j k * (if k ∈ C then W.state i k else 0) :=
        Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by simp [hk])
  have hstat (i) :
      inputAverage A (tabP m i) *ᵥ (fun j : C => W.state i j) = fun j : C => W.state i j := by
    rw [hT, Matrix.sum_mulVec, Finset.sum_congr rfl (fun y _ => hreturn i y),
      ← Finset.sum_smul, hq.2, one_smul]
  have hcard : Fintype.card (↥C) ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ C).trans (by simpa using hb)
  have h := class_bound hm B (fun y x j k => W.outcome_nonneg y x j k) hc hcard U q hq.2 (fun i _ => herr i)
    (fun i hi => ⟨fun j => W.state i j, fun j => hactive i hi j j.property, hstat i,
      hreturn i⟩) (fun i _ => hirred i)
  simpa only [Fintype.card_coe] using h

/-- No classical helper on fewer than `m` labels is feasible at tolerance `δ`. -/
theorem not_approxFeasible {b : ℕ} (hb : b < m) {ε : ℝ} (hε : ε ≤ dlt m) :
    ¬ ApproxFeasible (tabP m) (tabQ m) ε b := by
  classical
  intro hfeasible
  obtain ⟨_, q, hq, herr', ⟨W⟩⟩ := hfeasible
  have herr (i : Fin (8 * m)) : |q i 0 - tabQ m i 0| ≤ dlt m := (herr' i).trans hε
  have hqpos := approx_rows_positive hm hq herr
  have hP := (tab_positive hm).1
  choose C hC hpos hclosed using W.exists_active_class hP hqpos
  let classes := Finset.univ.image C
  let fiber (S : Finset (Fin b)) := Finset.univ.filter (fun i => C i = S)
  have hdis : (classes : Set (Finset (Fin b))).PairwiseDisjoint id := by
    intro S hS T hT hne
    change Disjoint S T
    rw [Finset.disjoint_left]
    intro j hjS hjT
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (show S ∈ classes from hS)
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (show T ∈ classes from hT)
    exact hne (class_eq_of_intersection hm W (hclosed a) (hclosed c)
      ⟨j, Finset.mem_inter.mpr ⟨hjS, hjT⟩⟩)
  have hsize : ∑ S ∈ classes, S.card ≤ b := by
    have h := Finset.card_le_card (Finset.subset_univ (classes.biUnion id))
    rw [Finset.card_biUnion hdis] at h
    simpa using h
  have hsum : 8 * m = ∑ S ∈ classes, (fiber S).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ) (t := classes)
        (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have huse (S : Finset (Fin b)) (hS : S ∈ classes) : (fiber S).card ≤ 8 * S.card := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    have hv (j) (hj : j ∈ fiber (C i)) (z) (hz : z ∈ C i) : 0 < W.state j z := by
      have h := (Finset.mem_filter.mp hj).2
      exact hpos j z (h.symm ▸ hz)
    have h := class_cover hm hb.le W hqpos herr _ _ (hC i) (hclosed i) hv
    omega
  have hsum' := Finset.sum_le_sum huse
  rw [← Finset.mul_sum] at hsum'
  omega

/-- The explicit table forces `Mε ≥ m`, hence `W(ε) ≥ m`, at every `ε ≤ δ`. -/
theorem worstCost_ge {ε : ℝ} (hε : ε ≤ dlt m) : (m : ℕ∞) ≤ worstCost ε := by
  have hle : Mε (tabP m) (tabQ m) ε ≤ worstCost ε := by
    have hm1 : 1 ≤ 8 * m := by
      have : 1 ≤ m := le_trans (by norm_num) hm
      omega
    exact le_sSup ⟨8 * m, hm1, tabP m, tabQ m, (tab_positive hm).1, (tab_positive hm).2,
      tab_quantum hm, rfl⟩
  refine le_trans (le_sInf ?_) hle
  rintro n ⟨b, rfl, h⟩
  apply ENat.coe_le_coe.mpr
  by_contra! hb
  exact not_approxFeasible hm hb hε h

end

end Release010.TwoThirds

namespace Release010.Approximate

open TwoThirds in
/-- **Universal two-thirds lower bound.** For `0 < ε ≤ 2^-512`,
`W(ε) ≥ ⌊(2^-320/ε)^(2/3)⌋`, i.e. `W(ε) ≥ (2^-320/ε)^(2/3) - 1`. -/
theorem worstCost_lower_two_thirds {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ (2:ℝ)^(-512:ℤ)) :
    ((⌊((2:ℝ)^(-320:ℤ) / ε) ^ (2/3 : ℝ)⌋₊ : ℕ) : ℕ∞) ≤ Release010.Approximate.worstCost ε := by
  set c : ℝ := (2:ℝ)^(-320:ℤ) with hc
  have hc0 : 0 < c := by positivity
  set x : ℝ := (c / ε) ^ (2/3 : ℝ) with hx
  have hce : 0 < c / ε := div_pos hc0 hε
  have hx0 : 0 ≤ x := by positivity
  have hx3 : x ^ 3 = (c / ε) ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hce.le]
    norm_num
  -- `c/ε ≥ 2^192`
  have hbig : (2:ℝ) ^ 192 ≤ c / ε := by
    rw [le_div_iff₀ hε]
    have h1 : (2:ℝ) ^ 192 * (2:ℝ)^(-512:ℤ) = c := by
      rw [hc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    calc (2:ℝ) ^ 192 * ε ≤ (2:ℝ) ^ 192 * (2:ℝ)^(-512:ℤ) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = c := h1
  set m := ⌊x⌋₊ with hmdef
  have hm : 2 ^ 128 ≤ m := by
    apply Nat.le_floor
    by_contra hlt
    push_neg at hlt
    have h3 : x ^ 3 < ((2 ^ 128 : ℕ) : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h4 : ((2:ℝ) ^ 192) ^ 2 ≤ (c / ε) ^ 2 := pow_le_pow_left₀ (by positivity) hbig 2
    rw [hx3] at h3
    push_cast at h3
    have : ((2:ℝ) ^ 128) ^ 3 = ((2:ℝ) ^ 192) ^ 2 := by ring
    linarith
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hmpos : (0 : ℝ) < m := m_pos hm
  -- `ε ≤ δ = c u³`
  have hδ : ε ≤ dlt m := by
    rw [dlt_eq hm]
    have hcst : cst = c := by rw [hc, cst]
    rw [hcst]
    have hm3 : (m : ℝ) ^ 3 ≤ (c / ε) ^ 2 := hx3 ▸ pow_le_pow_left₀ (by positivity) hmx 3
    have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hmpos.le
    have hsp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have hu : uu m = 1 / Real.sqrt m := rfl
    rw [hu, div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
    -- (ε √m³)² = ε² m³ ≤ c²
    have hsq : (ε * Real.sqrt m ^ 3) ^ 2 ≤ c ^ 2 := by
      have : (ε * Real.sqrt m ^ 3) ^ 2 = ε ^ 2 * (m : ℝ) ^ 3 := by
        rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hs]
      rw [this]
      rw [div_pow, le_div_iff₀ (by positivity)] at hm3
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hc0.le (by norm_num)).mp hsq
  exact worstCost_ge hm hδ

end Release010.Approximate

#print axioms Release010.Approximate.worstCost_lower_two_thirds
