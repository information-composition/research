import Release007.AnalyticBinary
/-! # Positive two-row tables from finite convex piecewise-linear hinges (§3, Lemma 3.1)
Slope increments are extracted into genuine columns, with zero jumps and nonpositive
knots removed. Exact outer tails enforce the two prescribed row masses.
-/
noncomputable section
open scoped BigOperators
namespace Release007.Analytic.Binary

/-- Convert right-facing generated hinges to left-facing hinges plus an affine part. -/
theorem left_representation {g : ℝ→ℝ} (h : Generated g) :
    ∃ (a b : ℝ) (n : ℕ) (k d : Fin n→ℝ), (∀i,0≤d i) ∧
      ∀t,g t = a+b*t+∑i,d i*max (k i-t) 0 := by
  induction h with
  | affine A B =>
    exact ⟨A,B,0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),by simp⟩
  | step hg h d hd ih =>
    obtain ⟨a,b,n,k,w,hw,he⟩ := ih
    refine ⟨a-d*h,b+d,n+1,Fin.cons h k,Fin.cons d w,Fin.cases hd hw,?_⟩
    intro t
    rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [he]
    unfold hinge
    rcases le_total t h with ht|ht
    · rw [max_eq_right (sub_nonpos.2 ht),max_eq_left (sub_nonneg.2 ht)];ring
    · rw [max_eq_left (sub_nonneg.2 ht),max_eq_right (sub_nonpos.2 ht)];ring

/-- The zero right tail removes the affine part exactly, not asymptotically. -/
theorem left_representation_tail {g : ℝ→ℝ} (h : Generated g) (T : ℝ) (hT : ∀t≥T,g t=0) :
    ∃ (n : ℕ) (k d : Fin n→ℝ), (∀i,0≤d i) ∧ ∀t,g t = ∑i,d i*max (k i-t) 0 := by
  obtain ⟨a,b,n,k,d,hd,he⟩ := left_representation h
  let M := max T (∑i,|k i|)
  have hm : T≤M := le_max_left .. 
  have hmk (i : Fin n) : k i≤M := (le_abs_self _).trans
    ((Finset.single_le_sum (fun j (_:j∈Finset.univ) => abs_nonneg (k j)) (Finset.mem_univ i)).trans
    (le_max_right _ _))
  have hh (t : ℝ) (ht : M≤t) : a+b*t=0 := by
    have hs (i : Fin n) : max (k i-t) 0=0 := max_eq_right (sub_nonpos.2 ((hmk i).trans ht))
    have H := he t
    simp only [hs,mul_zero,Finset.sum_const_zero,add_zero,hT t (hm.trans ht)] at H
    exact H.symm
  have h1 := hh M le_rfl
  have h2 := hh (M+1) (by linarith)
  have hb : b=0 := by linarith
  have ha : a=0 := by simpa [hb] using h1
  exact ⟨n,k,d,hd,fun t => by simpa [ha,hb] using he t⟩

/-- Genuine positive columns realizing all positive thresholds; no zero
denominator columns left over even if the intermediate slope list contains them. -/
theorem positive_columns {g : ℝ→ℝ} (h : Generated g) (T : ℝ) (hT : ∀t≥T,g t=0) :
    ∃ (n : ℕ) (k d : Fin n→ℝ), (∀i,0<k i) ∧ (∀i,0<d i) ∧
      ∀t>0,g t=∑i,d i*max (k i-t) 0 := by
  classical
  obtain ⟨n,k,d,hd,he⟩ := left_representation_tail h T hT
  let live : Finset (Fin n) := Finset.univ.filter fun i => 0<k i ∧ 0<d i
  let e : Fin (Fintype.card (↥live)) ≃ ↥live := (Fintype.equivFin _).symm
  have hl (i : ↥live) : 0<k i ∧ 0<d i := (Finset.mem_filter.1 i.property).2
  refine ⟨_,fun i => k (e i),fun i => d (e i),fun i => (hl _).1,fun i => (hl _).2,?_⟩
  intro t ht
  rw [he]
  have hz {i : Fin n} (hni : i∉live) : d i*max (k i-t) 0=0 := by
    by_cases hp : 0 < d i
    · have hk : k i≤0 := le_of_not_gt fun h => hni (Finset.mem_filter.2 ⟨Finset.mem_univ _,h,hp⟩)
      rw [max_eq_right (by linarith : k i-t≤0),mul_zero]
    · have := le_antisymm (le_of_not_gt hp) (hd i)
      rw [this,zero_mul]
  calc
    _ = ∑i∈live,d i*max (k i-t) 0 := (Finset.sum_subset (Finset.subset_univ live) (fun _ _ hh => hz hh)).symm
    _ = ∑i : ↥live, d i*max (k i-t) 0 := (Finset.sum_coe_sort _ _).symm
    _ = _ := (e.sum_comp (fun i : ↥live => d i*max (k i-t) 0)).symm

/-- Exact two outer tails give positive binary table entries, exact trace masses
and the desired entire (t>0) hinge. Empty columns are represented by an empty
alphabet if the hinge is identically zero. -/
theorem realize_hinge {g : ℝ→ℝ} (h : Generated g) {L T h₁ h₂ : ℝ} (hL : 0<L)
    (left : ∀t,0<t→t<L→g t=h₁-t*h₂) (right : ∀t≥T,g t=0) :
    ∃ (n : ℕ) (P Q : Fin n→ℝ), (∀i,0<P i) ∧ (∀i,0<Q i) ∧
     (∑i,P i)=h₁ ∧ (∑i,Q i)=h₂ ∧ ∀t>0,plusTest P Q t = g t := by
  classical
  obtain ⟨n,k,d,hk,hd,he⟩ := positive_columns h T right
  let s := insert L (Finset.univ.image k)
  have hs : s.Nonempty := ⟨L,Finset.mem_insert_self ..⟩
  let m := s.min' hs
  have hm : 0 < m := by
    have hh := s.min'_mem hs
    rcases Finset.mem_insert.1 hh with h|h
    · simpa [m,h] using hL
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.1 h
      change 0 < s.min' hs
      rw [←hi]
      exact hk i
  have hmL : m≤L := s.min'_le L (Finset.mem_insert_self ..)
  have hmk (i) : m≤k i := s.min'_le (k i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have low (t : ℝ) (ht : 0<t) (ht' : t<m) :
      (∑i,d i*k i)-t*(∑i,d i) = h₁-t*h₂ := by
    have H := (he t ht).symm.trans (left t ht (ht'.trans_le hmL))
    have hh (i) : max (k i-t) 0=k i-t := max_eq_left (sub_nonneg.2 (ht'.le.trans (hmk i)))
    simp_rw [hh,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at H
    linarith
  have h1 := low (m/3) (by linarith) (by linarith)
  have h2 := low (2*m/3) (by linarith) (by linarith)
  have hmass : (∑i,d i)=h₂ := by
    apply mul_left_cancel₀ hm.ne' (b := ∑i,d i) (c := h₂)
    linarith
  have hfirst : (∑i,d i*k i)=h₁ := by rw [hmass] at h1;linarith
  refine ⟨n,fun i => d i*k i,d,fun i => mul_pos (hd i) (hk i),hd,hfirst,hmass,?_⟩
  intro t ht
  rw [he t ht,plusTest]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (hd i).le,mul_zero,mul_sub,mul_comm (d i) t]

#print axioms positive_columns
#print axioms realize_hinge
end Release007.Analytic.Binary
