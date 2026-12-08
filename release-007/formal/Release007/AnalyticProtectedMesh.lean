import Release007.AnalyticGrid
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Protected finite meshes for simultaneous binary interpolation (§3.3)
A prescribed finite family of disjoint open cells is left untouched while the
remaining mesh is made arbitrarily fine. Includes a bracket lemma for every
point, not just the original anchors. No arithmetic assumptions on the knots. -/
noncomputable section
open Set Finset
namespace Release007.Analytic.Binary
variable {J : Type*} [Fintype J]

/-- Every point not at a sample has a bracketing adjacent pair of samples. -/
theorem adjacent_bracket (S : Finset ℝ) {L U t : ℝ} (hL : L∈S) (hU : U∈S)
    (ht : t∈Icc L U) (hn : t∉S) :
    ∃ a∈S, ∃b∈S, a<t ∧ t<b ∧ ∀ k∈S, k≤a ∨ b≤k := by
  classical
  let A := S.filter (·≤t)
  let B := S.filter (t≤·)
  have hA : A.Nonempty := ⟨L,Finset.mem_filter.mpr ⟨hL,ht.1⟩⟩
  have hB : B.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨hU,ht.2⟩⟩
  let a := A.max' hA
  let b := B.min' hB
  obtain ⟨ha,hat⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  obtain ⟨hb,htb⟩ := Finset.mem_filter.mp (B.min'_mem hB)
  refine ⟨a,ha,b,hb,lt_of_le_of_ne hat (fun e => hn (e ▸ ha)),
    lt_of_le_of_ne htb (fun e => hn (e ▸ hb)),?_⟩
  intro k hk
  rcases le_total k t with h|h
  · exact Or.inl (A.le_max' k (Finset.mem_filter.mpr ⟨hk,h⟩))
  · exact Or.inr (B.min'_le k (Finset.mem_filter.mpr ⟨hk,h⟩))

/-- Disjointness/compatibility is expressed by the exact precondition needed:
all cell endpoints are fixed anchors and no anchor lies inside an open cell.
The resulting grid has no sample in any protected interior, every adjacent
pair elsewhere has gap < ε, and contains every original anchor. -/
theorem protected_mesh (A : Finset ℝ) (l u : J→ℝ) {L U ε : ℝ}
    (hε : 0<ε) (hbound : ∀x∈A,x∈Icc L U)
    (hend : ∀j,l j∈A ∧ u j∈A) (hguard : ∀x∈A,∀j,x∉Ioo (l j) (u j)) :
    ∃S : Finset ℝ, A⊆S ∧ (∀x∈S,x∈Icc L U) ∧ (∀x∈S,∀j,x∉Ioo (l j) (u j)) ∧
    ∀a∈S,∀b∈S,a<b → (∀k∈S,k≤a ∨ b≤k) →
        b-a<ε ∨ ∃j,a=l j ∧ b=u j := by
  classical
  obtain ⟨D,hD,hfin,hnet⟩ := finite_cover_balls_of_compact (isCompact_Icc (α:=ℝ) (a:=L) (b:=U))
     (show 0<ε/4 by linarith)
  let E := hfin.toFinset.filter (fun x => ∀j,x∉Ioo (l j) (u j))
  let S := A ∪ E
  have hAS : A⊆S := Finset.subset_union_left
  have hbound' : ∀x∈S,x∈Icc L U := by
    intro x hx
    rcases Finset.mem_union.1 hx with h|h
    · exact hbound x h
    · exact hD (hfin.mem_toFinset.1 (Finset.mem_filter.1 h).1)
  have hguard' : ∀x∈S,∀j,x∉Ioo (l j) (u j) := by
    intro x hx
    rcases Finset.mem_union.1 hx with h|h
    · exact hguard x h
    · exact (Finset.mem_filter.1 h).2
  refine ⟨S,hAS,hbound',hguard',?_⟩
  intro a ha b hb hab hgap
  by_cases small : b-a<ε
  · exact Or.inl small
  right
  have ham := hbound' _ ha
  have hbm := hbound' _ hb
  obtain ⟨x,hx⟩ := mem_iUnion.1 (hnet (show (a+b)/2∈Icc L U from ⟨by linarith [ham.1],by linarith [hbm.2]⟩))
  obtain ⟨hxD,hxball⟩ := mem_iUnion.1 hx
  have hnear := Metric.mem_ball.1 hxball
  rw [Real.dist_eq,abs_lt] at hnear
  have hax : a<x := by linarith [hnear.2]
  have hxb : x<b := by linarith [hnear.1]
  have hbad : ¬∀j,x∉Ioo (l j) (u j) := by
    intro h
    have hxS : x∈S := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hxD,h⟩)
    rcases hgap x hxS with hc|hc <;> linarith
  push_neg at hbad
  obtain ⟨j,hlx,hxu⟩ := hbad
  have he := hend j
  obtain hla|hbl := hgap _ (hAS he.1)
  · obtain hua|hbu := hgap _ (hAS he.2)
    · linarith
    · have hla' : a=l j := by
        by_contra! hn
        exact hguard' a ha j ⟨lt_of_le_of_ne hla (Ne.symm hn),by linarith⟩
      have hub' : b=u j := by
        by_contra! hn
        exact hguard' b hb j ⟨by linarith,lt_of_le_of_ne hbu hn⟩
      exact ⟨j,hla',hub'⟩
  · linarith

#print axioms adjacent_bracket
#print axioms protected_mesh
end Release007.Analytic.Binary
