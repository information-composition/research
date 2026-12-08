import Release007.InductionTags

/-! # §8.2: exact tagged classical replacement
Multiple arbitrary stochastic converters, each defined only on its active family of
hypotheses, may be used on disjoint classical tags. All physical probabilities and
local helper letters are retained; in particular the output is a product, not
merely a matching physical marginal.
-/
noncomputable section
namespace Release007.Induction
open scoped BigOperators

variable {I X Y T : Type*} {F : T → Type*}
variable [DecidableEq I] [DecidableEq T] [Fintype T] [∀ t, Fintype (F t)]

/-- The row is the unweighted disjoint union of active local rows, zero otherwise. -/
def localEntry (m : T → Finset I) (R : ∀ t, Table {i // i ∈ m t} (F t)) (i : I)
    (t : T) (a : F t) : ℝ := if hi : i ∈ m t then R t ⟨i,hi⟩ a else 0

def tagNumber (m : T → Finset I) (i : I) : ℝ :=
  ((Finset.univ.filter fun t => i ∈ m t).card : ℝ)

def taggedRow (m : T → Finset I) (R : ∀ t, Table {i // i ∈ m t} (F t)) :
    Table I (Sigma F) := fun i z => (tagNumber m i)⁻¹ * localEntry m R i z.1 z.2

/-- Keep the observed tag exactly, applying only that tag's kernel. -/
def taggedKernel (K : ∀ t, (X × F t) → (Y × F t) → ℝ) :
    (X × Sigma F) → (Y × Sigma F) → ℝ :=
  fun u v => if h : u.2.1 = v.2.1 then K _ (u.1,h ▸ u.2.2) (v.1,v.2.2) else 0

omit [DecidableEq T] in
private theorem tagNumber_pos (m : T → Finset I) (hc : ∀ i, ∃ t, i ∈ m t) (i : I) :
    0 < tagNumber m i := by
  obtain ⟨t,ht⟩ := hc i
  unfold tagNumber
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩)

omit [∀ t, Fintype (F t)] in
theorem taggedRow_pos_iff (m : T → Finset I) (R : ∀ t, Table {i // i ∈ m t} (F t))
    (hc : ∀ i, ∃ t, i ∈ m t) (hp : ∀ t, Positive (R t)) (i : I) (z : Sigma F) :
    0 < taggedRow m R i z ↔ i ∈ m z.1 := by
  by_cases hi : i ∈ m z.1
  · simp only [taggedRow,localEntry,hi,iff_true]
    exact mul_pos (inv_pos.mpr (tagNumber_pos m hc i)) (hp ..)
  · simp [taggedRow,localEntry,hi]

theorem taggedRow_normalized (m : T → Finset I) (R : ∀ t, Table {i // i ∈ m t} (F t))
    (hc : ∀ i, ∃ t, i ∈ m t) (hn : ∀ t, Normalized (R t)) : Normalized (taggedRow m R) := by
  classical
  intro i
  have hsum (t : T) : ∑ a, localEntry m R i t a = if i ∈ m t then 1 else 0 := by
    by_cases h : i ∈ m t
    · simpa [localEntry,h] using hn t ⟨i,h⟩
    · simp [localEntry,h]
  unfold taggedRow
  rw [← Finset.mul_sum, Fintype.sum_sigma]
  simp_rw [hsum]
  have hnum : (∑ t : T, (if i ∈ m t then (1 : ℝ) else 0)) = tagNumber m i := by
    simp [tagNumber]
  rw [hnum,inv_mul_cancel₀ (tagNumber_pos m hc i).ne']

theorem taggedKernel_stochastic [Fintype Y] (K : ∀ t, (X × F t) → (Y × F t) → ℝ)
    (hk : ∀ t, Stochastic (K t)) : Stochastic (taggedKernel K) := by
  classical
  constructor
  · rintro ⟨x,t,a⟩ ⟨y,s,b⟩
    by_cases h : t=s
    · subst s
      simpa [taggedKernel] using (hk t).1 (x,a) (y,b)
    · simp [taggedKernel,h]
  · rintro ⟨x,t,a⟩
    have hcut (y : Y) :
        (∑ b : Sigma F, taggedKernel K (x,⟨t,a⟩) (y,b)) = ∑ b : F t,K t (x,a) (y,b) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single t]
      · simp [taggedKernel]
      · intro s _ hs
        simp [taggedKernel,Ne.symm hs]
      · simp
    rw [Fintype.sum_prod_type]
    simp_rw [hcut]
    simpa only [Fintype.sum_prod_type] using (hk t).2 (x,a)

private theorem taggedKernel_pull [Fintype X] (g : X × Sigma F → ℝ)
    (K : ∀ t, (X × F t) → (Y × F t) → ℝ) (y : Y) (t : T) (b : F t) :
    (∑ u, g u * taggedKernel K u (y,⟨t,b⟩)) =
      ∑ z : X × F t,g (z.1,⟨t,z.2⟩) * K t z (y,b) := by
  classical
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  ext x
  rw [Fintype.sum_sigma, Finset.sum_eq_single t]
  · simp [taggedKernel]
  · intro s _ hs
    simp [taggedKernel,hs]
  · simp

theorem taggedKernel_productReturn [Fintype X] (m : T → Finset I)
    (R : ∀ t, Table {i // i ∈ m t} (F t)) (K : ∀ t, (X × F t) → (Y × F t) → ℝ)
    (P : Table I X) (Q : Table I Y)
    (he : ∀ t, Converts (product (fun i : {i // i ∈ m t} => P i) (R t))
      (product (fun i : {i // i ∈ m t} => Q i) (R t)) (K t)) :
    Converts (product P (taggedRow m R)) (product Q (taggedRow m R)) (taggedKernel K) := by
  intro i ob
  obtain ⟨y,t,b⟩ := ob
  rw [taggedKernel_pull]
  by_cases h : i ∈ m t
  · have hh := he t ⟨i,h⟩ (y,b)
    simp only [product] at hh
    simp only [product,taggedRow,localEntry,dif_pos h]
    have shift (r s k : ℝ) :
        r * ((tagNumber m i)⁻¹ * s) * k = (tagNumber m i)⁻¹ * (r * s * k) := by ring
    simp_rw [shift]
    rw [← Finset.mul_sum,hh]
    ring
  · simp [product,taggedRow,localEntry,h]

/-- Target of the shorted-face reduction, assembled in the very model used to state 007. -/
theorem glue_classical_witness [Fintype X] [Fintype Y] (m : T → Finset I)
    (R : ∀ t, Table {i // i ∈ m t} (F t)) (K : ∀ t, (X × F t) → (Y × F t) → ℝ)
    (P : Table I X) (Q : Table I Y) (hc : ∀ i, ∃ t, i ∈ m t)
    (hp : ∀ t, Positive (R t)) (hs : ∀ t, Stochastic (K t))
    (hl : ∀ t, ClassicalWitness (fun i : {i // i ∈ m t} => P i)
                (fun i : {i // i ∈ m t} => Q i) (R t) (K t)) :
    ClassicalWitness P Q (taggedRow m R) (taggedKernel K) ∧
       Stochastic (taggedKernel K) ∧ (∀ i (z : Sigma F), 0 < taggedRow m R i z ↔ i ∈ m z.1) := by
  have hs' := taggedKernel_stochastic K hs
  refine ⟨⟨?_,taggedRow_normalized m R hc (fun t => (hl t).normalized),sto_substo hs',
      taggedKernel_productReturn m R K P Q (fun t => (hl t).exactReturn)⟩,hs',
      taggedRow_pos_iff m R hc hp⟩
  intro i z
  by_cases h : i ∈ m z.1
  · exact ((taggedRow_pos_iff m R hc hp i z).2 h).le
  · simp [taggedRow,localEntry,h]

end Release007.Induction
#print axioms Release007.Induction.glue_classical_witness
