import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The row estimate for the cut-polytope inequality. The input to the
induction step is the pair of sign-restriction bounds in absolute-value form. -/
noncomputable section
namespace ReleaseThree

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowMass (c : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, c i j ^ 2

def energy (c : ι → ι → ℝ) : ℝ := (∑ i, rowMass c i) / 2

def MergeBound (c : ι → ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → 2 * |(∑ k, c i k * c j k) - 3 * c i j| ≤
    3 + 4 * c i j ^ 2 - energy c

private def kernel (c : ι → ι → ℝ) (i j k : ι) : ℝ :=
  if j = k then 2 * |c i j| else if j = i ∨ k = i then 0 else |c j k|

private theorem kernel_sq_sum (c : ι → ι → ℝ) (sym : ∀ j k, c j k = c k j)
    (diag : ∀ j, c j j = 0) (i : ι) :
    (∑ j, ∑ k, kernel c i j k ^ 2) = 2 * energy c + 2 * rowMass c i := by
  have h j k : kernel c i j k ^ 2 =
      c j k ^ 2 - (if j = i then c i k ^ 2 else 0) -
      (if k = i then c i j ^ 2 else 0) +
      (if k = j then 4 * c i j ^ 2 else 0) := by
    by_cases a : j = k
    · subst k
      by_cases b : j = i
      · subst j; simp [kernel, diag]
      · simp [kernel, diag, b, mul_pow, sq_abs]; norm_num
    · by_cases b : j = i
      · subst j; simp [kernel, a, Ne.symm a]
      · by_cases d : k = i
        · subst k; simp [kernel, b, Ne.symm b, sym j i]
        · simp [kernel, a, Ne.symm a, b, d, sq_abs]
  simp_rw [h, sum_add_distrib, sum_sub_distrib]
  simp [sum_ite_irrel, energy, rowMass, ← mul_sum]; ring

private theorem kernel_row (c : ι → ι → ℝ) (diag : ∀ j, c j j = 0)
    {i j : ι} (hne : j ≠ i) :
    (∑ k, kernel c i j k * |c i k|) = (∑ k, |c j k| * |c i k|) + 2 * c i j ^ 2 := by
  have h k : kernel c i j k * |c i k| =
      |c j k| * |c i k| + (if k = j then 2 * c i j ^ 2 else 0) := by
    by_cases a : k = j
    · subst k; simp [kernel, diag, mul_assoc, ← sq, sq_abs]
    · by_cases b : k = i
      · subst k; simp [kernel, hne, Ne.symm hne, diag]
      · simp [kernel, a, Ne.symm a, hne, b]
  simp_rw [h, sum_add_distrib]
  simp

private def pairing (c : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ∑ k, kernel c i j k * (|c i j| * |c i k|)

private theorem pairing_lower (c : ι → ι → ℝ) (diag : ∀ j, c j j = 0)
    (unit : ∀ i j, |c i j| ≤ 1) (merge : MergeBound c) (large : 3 ≤ energy c) (i : ι) :
    (energy c + 3) * rowMass c i / 2 ≤ pairing c i := by
  have each j : ((energy c + 3)/2) * c i j ^ 2 ≤
      ∑ k, kernel c i j k * (|c i j| * |c i k|) := by
    by_cases eq : j = i
    · subst j; simp [diag]
    have ht := merge i j (Ne.symm eq)
    let z := ∑ k, c i k * c j k
    have ht' : 3 * |c i j| ≤ |z-3*c i j| + |z| := by
      calc
        _ = |(3*c i j-z)+z| := by rw [sub_add_cancel, abs_mul]; norm_num
        _ ≤ |3*c i j-z| + |z| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    have bound : |z| ≤ ∑ k, |c j k| * |c i k| := by
      simpa [z, abs_mul, mul_comm] using
        (Finset.abs_sum_le_sum_abs (fun k => c i k * c j k) (Finset.univ : Finset ι))
    change 2 * |z - 3 * c i j| ≤ _ at ht
    have lin : 3 * |c i j| + (energy c-3)/2 ≤ ∑ k, kernel c i j k * |c i k| := by
      rw [kernel_row c diag eq]; linarith
    have mult := mul_le_mul_of_nonneg_left lin (abs_nonneg (c i j))
    have ux := unit i j
    have sqle : c i j ^ 2 ≤ |c i j| := by
      nlinarith [mul_nonneg (abs_nonneg (c i j)) (sub_nonneg.mpr ux), sq_abs (c i j)]
    have pos := mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr sqle)
    rw [mul_sum] at mult
    have swap k : |c i j| * (kernel c i j k * |c i k|) =
        kernel c i j k * (|c i j| * |c i k|) := by ring
    simp_rw [swap] at mult
    nlinarith [sq_abs (c i j)]
  have := Finset.sum_le_sum (s := (univ : Finset ι)) (fun j _ => each j)
  rw [← mul_sum] at this
  convert this using 1
  unfold rowMass
  ring

omit [DecidableEq ι] in
private theorem outer_sq_sum (c : ι → ι → ℝ) (i : ι) :
    (∑ j, ∑ k, (|c i j| * |c i k|)^2) = rowMass c i ^ 2 := by
  simp only [mul_pow, sq_abs]
  rw [rowMass, sq]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  ring

theorem row_bound (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1)
    (merge : MergeBound c) (large : 3 ≤ energy c) (i : ι) (active : 0 < rowMass c i) :
    (energy c + 3)^2 ≤ 4 * (2 * energy c + 2 * rowMass c i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => kernel c i p.1 p.2) (fun p => |c i p.1| * |c i p.2|)
  simp only [Fintype.sum_prod_type, kernel_sq_sum c sym diag, outer_sq_sum] at hcs
  change pairing c i ^ 2 ≤ _ at hcs
  have lower := pairing_lower c diag unit merge large i
  have hp : 0 ≤ (energy c+3)*rowMass c i/2 := by
    have : 0 ≤ energy c := by linarith
    positivity
  have hs := sq_le_sq' (by linarith : -pairing c i ≤ (energy c+3)*rowMass c i/2) lower
  apply le_of_mul_le_mul_right (a := rowMass c i ^ 2) _ (sq_pos_of_pos active)
  nlinarith [hs]

omit [DecidableEq ι] in
private theorem row_nonneg (c : ι → ι → ℝ) (i : ι) : 0 ≤ rowMass c i :=
  sum_nonneg fun j _ => sq_nonneg (c i j)

omit [DecidableEq ι] in
private theorem entry_le_row (c : ι → ι → ℝ) (i j : ι) :
    c i j ^ 2 ≤ rowMass c i :=
  single_le_sum (fun k _ => sq_nonneg (c i k)) (mem_univ j)

/-- The induction step in dimensions at least four, given the merge bound and
the Fourier bound on each coefficient. -/
theorem energy_le_three_of_merge (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1)
    (dim : 4 ≤ Fintype.card ι) (merge : MergeBound c) : energy c ≤ 3 := by
  by_contra! gt
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have big (i : ι) : energy c / 2 < rowMass c i := by
    obtain ⟨j, hj⟩ := exists_ne i
    have hne : c i j ≠ 0 := by
      intro h
      have m := merge i j (Ne.symm hj)
      rw [h] at m
      linarith [abs_nonneg ((∑ k, c i k * c j k) - 3 * (0:ℝ))]
    have act := lt_of_lt_of_le (sq_pos_of_ne_zero hne) (entry_le_row c i j)
    have row := row_bound c sym diag unit merge gt.le i act
    nlinarith [sq_pos_of_pos (sub_pos.mpr gt)]
  have h := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
    (fun i _ => big i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  have cardℝ : (4:ℝ) ≤ Fintype.card ι := by exact_mod_cast dim
  have tot : (∑ i, rowMass c i) = 2 * energy c := by unfold energy; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr cardℝ) (show 0 ≤ energy c by linarith)]

/-- An active row at equality has mass strictly larger than 3/2. The case
of equality in Cauchy–Schwarz would give only zero and unit edges. -/
theorem equality_row_strict (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1)
    (merge : MergeBound c) (exactV : energy c = 3) (i : ι) (act : 0 < rowMass c i) :
    3 / 2 < rowMass c i := by
  have bound := row_bound c sym diag unit merge exactV.ge i act
  by_contra! le
  have mass : rowMass c i = 3/2 := by rw [exactV] at bound; linarith
  have low := pairing_lower c diag unit merge exactV.ge i
  let dist (j k : ι) := (kernel c i j k - 2 * (|c i j| * |c i k|))^2
  have expand j k : dist j k = kernel c i j k ^ 2 -
      4*(kernel c i j k * (|c i j| * |c i k|)) + 4*(|c i j| * |c i k|)^2 := by
    unfold dist; ring
  have eq : (∑ j, ∑ k, dist j k) ≤ 0 := by
    simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [kernel_sq_sum c sym diag, outer_sq_sum]
    change 2 * energy c + 2 * rowMass c i - 4 * pairing c i + 4 * rowMass c i ^ 2 ≤ 0
    rw [mass, exactV] at low ⊢
    linarith
  have dn (j k : ι) : 0 ≤ dist j k := sq_nonneg _
  have binary (j : ι) : c i j ^ 2 = (if c i j = 0 then 0 else 1) := by
    have rowle : (∑ k, dist j k) ≤ ∑ x, ∑ k, dist x k :=
      single_le_sum (fun x _ => sum_nonneg (s := (univ : Finset ι)) (fun k _ => dn x k)) (mem_univ j)
    have dle : dist j j ≤ ∑ k, dist j k :=
      single_le_sum (fun k _ => dn j k) (mem_univ j)
    have dz : kernel c i j j - 2 * (|c i j| * |c i j|) = 0 := by
      apply sq_eq_zero_iff.mp
      exact le_antisymm (dle.trans (rowle.trans eq)) (sq_nonneg _)
    simp only [kernel, if_true, ← sq, sq_abs] at dz
    have hbin : |c i j| = 0 ∨ |c i j| = 1 := by
      have prod : |c i j| * (|c i j| - 1) = 0 := by nlinarith [sq_abs (c i j)]
      rcases mul_eq_zero.mp prod with e | e
      · exact Or.inl e
      · exact Or.inr (by linarith)
    split_ifs with h
    · simp [h]
    · rcases hbin with z | o
      · exact False.elim (h (abs_eq_zero.mp z))
      · nlinarith [sq_abs (c i j)]
  unfold rowMass at mass
  simp_rw [binary] at mass
  simp only [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one] at mass
  have bad : (2:ℝ) * ((univ.filter (fun j => ¬c i j = 0)).card : ℝ) = 3 := by
    linarith
  have badNat : 2 * (univ.filter (fun j => ¬c i j = 0)).card = 3 := by exact_mod_cast bad
  omega

def activeSet (c : ι → ι → ℝ) : Finset ι :=
  univ.filter fun i => 0 < rowMass c i

omit [DecidableEq ι] in
private theorem row_zero (c : ι → ι → ℝ) {i : ι} (h : i ∉ activeSet c) :
    rowMass c i = 0 := by
  simp [activeSet] at h
  exact le_antisymm h (row_nonneg c i)

omit [DecidableEq ι] in
private theorem outside_zero (c : ι → ι → ℝ) {i : ι} (h : i ∉ activeSet c) (j : ι) :
    c i j = 0 := by
  have e := entry_le_row c i j
  rw [row_zero c h] at e
  nlinarith [sq_nonneg (c i j)]

omit [DecidableEq ι] in
private theorem sum_active (c : ι → ι → ℝ) :
    (∑ i ∈ activeSet c, rowMass c i) = 2 * energy c := by
  calc
    _ = ∑ i, rowMass c i := sum_subset (subset_univ _) fun i _ hi => row_zero c hi
    _ = _ := by unfold energy; ring

private theorem row_sum_on (c : ι → ι → ℝ) (s : Finset ι) (i : ι)
    (diag : ∀ j, c j j = 0) (outside : ∀ j ∉ s, c i j = 0) :
    (∑ j ∈ s.erase i, c i j ^ 2) = rowMass c i := by
  apply sum_subset (subset_univ _)
  intro j _ hj
  by_cases eq : j = i
  · subst j; simp [diag]
  · have hj' : j ∉ s := by simpa [eq] using hj
    simp [outside j hj']

omit [Fintype ι] [DecidableEq ι] in
private theorem unit_sq (c : ι → ι → ℝ) (unit : ∀ i j, |c i j| ≤ 1) (i j : ι) :
    c i j ^ 2 ≤ 1 := by
  have u := unit i j
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 1 + |c i j| by positivity), sq_abs (c i j)]

private theorem row_le_card (c : ι → ι → ℝ) (s : Finset ι) {i : ι} (hi : i ∈ s)
    (diag : ∀ j, c j j = 0) (unit : ∀ i j, |c i j| ≤ 1) (outside : ∀ j ∉ s, c i j = 0) :
    rowMass c i + 1 ≤ (s.card : ℝ) := by
  have h := sum_le_sum (s := s.erase i) (fun j _ => unit_sq c unit i j)
  rw [row_sum_on c s i diag outside] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have card : ((s.erase i).card : ℝ) + 1 = s.card := by
    exact_mod_cast card_erase_add_one hi
  linarith

/-- The bound also holds in at most three dimensions by counting edges. -/
theorem energy_le_three (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1) (merge : MergeBound c) :
    energy c ≤ 3 := by
  by_cases dim : 4 ≤ Fintype.card ι
  · exact energy_le_three_of_merge c sym diag unit dim merge
  have dim' : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast (show Fintype.card ι ≤ 3 by omega)
  have bound (i : ι) : rowMass c i ≤ 2 := by
    have h := row_le_card c univ (mem_univ i) diag unit (by simp)
    rw [card_univ] at h
    linarith
  have sum := sum_le_sum (s := univ) (fun i _ => bound i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at sum
  unfold energy
  linarith

/-- At equality there are exactly three active vertices; every edge between two
different active vertices has coefficient of absolute value one. -/
theorem equality_support (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1)
    (merge : MergeBound c) (exactV : energy c = 3) :
    (activeSet c).card = 3 ∧
      ∀ i ∈ activeSet c, ∀ j ∈ activeSet c, i ≠ j → |c i j| = 1 := by
  let s := activeSet c
  have tot : (∑ i ∈ s, rowMass c i) = 6 := by rw [sum_active, exactV]; norm_num
  have ne : s.Nonempty := by
    by_contra! he; simp [he] at tot
  have strict := sum_lt_sum_of_nonempty ne (f := fun _ => (3:ℝ)/2)
    (fun i hi => equality_row_strict c sym diag unit merge exactV i (by simpa [s, activeSet] using hi))
  simp only [sum_const, nsmul_eq_mul, tot] at strict
  have cardnat : s.card ≤ 3 := by
    by_contra! large
    have cardℝ : (4:ℝ) ≤ s.card := by exact_mod_cast large
    linarith
  have cardℝ : (s.card : ℝ) ≤ 3 := by exact_mod_cast cardnat
  have outside i j (hj : j ∉ s) : c i j = 0 := by rw [sym i j, outside_zero c hj]
  have rowbound i (hi : i ∈ s) : rowMass c i ≤ 2 := by
    have row := row_le_card c s hi diag unit (outside i)
    linarith
  have hsum := sum_le_sum (fun i hi => rowbound i hi)
  simp only [sum_const, nsmul_eq_mul, tot] at hsum
  have card3 : (s.card : ℝ) = 3 := by linarith
  refine ⟨by exact_mod_cast card3, ?_⟩
  intro i hi j hj hij
  have rows : rowMass c i = 2 := by
    have e : (∑ k ∈ s, (2-rowMass c k)) = 0 := by
      rw [sum_sub_distrib, tot, sum_const, nsmul_eq_mul, card3]; norm_num
    have each := single_le_sum (fun k hk => sub_nonneg.mpr (rowbound k hk)) hi
    linarith [rowbound i hi]
  have e : (∑ k ∈ s.erase i, (1 - c i k^2)) = 0 := by
    have hc : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
    rw [sum_sub_distrib, row_sum_on c s i diag (outside i), rows, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have each := single_le_sum (fun k _ => sub_nonneg.mpr (unit_sq c unit i k))
    (mem_erase.mpr ⟨Ne.symm hij,hj⟩)
  nlinarith [abs_nonneg (c i j), sq_abs (c i j), unit i j]

/-- The three nonzero edges have the form σᵢ σⱼ for vertex signs σ. -/
def IsSwitchedTriangle (c : ι → ι → ℝ) : Prop :=
  ∃ s : Finset ι, s.card = 3 ∧ ∃ σ : ι → ℝ, (∀ i, |σ i| = 1) ∧
    ∀ i j, c i j = if i ∈ s ∧ j ∈ s ∧ i ≠ j then σ i * σ j else 0

private theorem signed_edge {z w : ℝ} (hz : |z| = 1) (hw : |w| = 1)
    (close : |z - 3*w| ≤ 2) : z = w := by
  have signs (x : ℝ) (h : |x| = 1) : x = 1 ∨ x = -1 := by
    have hh : (x-1)*(x+1) = 0 := by nlinarith [sq_abs x]
    rcases mul_eq_zero.mp hh with e | e <;> first | left; linarith | right; linarith
  rcases signs _ hz with h | h <;> rcases signs _ hw with g | g <;>
    subst z <;> subst w <;> norm_num at *

theorem switchedTriangle_of_equality (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1)
    (merge : MergeBound c) (exactV : energy c = 3) : IsSwitchedTriangle c := by
  obtain ⟨card, inside⟩ := equality_support c sym diag unit merge exactV
  let s := activeSet c
  have nonempty : s.Nonempty := Finset.card_pos.mp (card ▸ (by decide : 0 < 3))
  obtain ⟨a,ha⟩ := nonempty
  let σ (i : ι) : ℝ := if i = a then 1 else if i ∈ s then c a i else 1
  refine ⟨s,card,σ,?_,?_⟩
  · intro i; by_cases e : i = a <;> by_cases hi : i ∈ s <;> simp [σ,e,hi]
    exact inside a ha i hi (Ne.symm e)
  · intro i j
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · by_cases ij : i = j
        · subst j; simp [diag]
        · rw [if_pos ⟨hi,hj,ij⟩]
          by_cases ia : i = a
          · subst i; simp [σ, Ne.symm ij, hj]
          by_cases ja : j = a
          · subst j; simp [σ, ij, hi, sym i a]
          simp only [σ, if_neg ia, if_neg ja, if_pos hi, if_pos hj]
          have small : ({a,i,j} : Finset ι) ⊆ s := by
            intro l hl; simp only [mem_insert, mem_singleton] at hl
            rcases hl with h | h | h <;> subst l <;> assumption
          have full : ({a,i,j} : Finset ι) = s := by
            apply eq_of_subset_of_card_le small
            change (activeSet c).card ≤ _
            simp [card, Ne.symm ia, Ne.symm ja, ij]
          have dot : (∑ l, c i l * c j l) = c i a * c j a := by
            apply Finset.sum_eq_single a
            · intro l _ la
              by_cases hl : l ∈ s
              · rw [← full] at hl
                simp only [mem_insert, mem_singleton] at hl
                rcases hl with h | h | h
                · exact (la h).elim
                · subst l; simp [diag]
                · subst l; simp [diag]
              · rw [sym i l, outside_zero c hl, zero_mul]
            · simp
          have h := merge i j ij
          rw [dot,exactV] at h
          have mag := inside i hi j hj ij
          have mag2 : c i j ^ 2 = 1 := by rw [← sq_abs,mag]; norm_num
          rw [mag2] at h
          have other : |c i a * c j a| = 1 := by
            rw [abs_mul, inside i hi a ha ia, inside j hj a ha ja, mul_one]
          have e := signed_edge other mag (by linarith)
          rw [sym a i, sym a j]; exact e.symm
      · rw [if_neg (by simp [hj]), sym i j, outside_zero c hj]
    · rw [if_neg (by simp [hi]), outside_zero c hi]

/-- A switched triangle has energy exactly three, without extra hypotheses. -/
theorem energy_of_switchedTriangle (c : ι → ι → ℝ) (h : IsSwitchedTriangle c) :
    energy c = 3 := by
  obtain ⟨s, card, σ, unit, ed⟩ := h
  have row (i : ι) : rowMass c i = if i ∈ s then 2 else 0 := by
    by_cases hi : i ∈ s
    · rw [if_pos hi, ← row_sum_on c s i (fun i => by simp [ed]) (fun j hj => by simp [ed,hj])]
      have ones j (hj : j ∈ s.erase i) : c i j^2 = 1 := by
        obtain ⟨ne, inside⟩ := mem_erase.mp hj
        rw [ed, if_pos ⟨hi,inside,Ne.symm ne⟩, ← sq_abs, abs_mul, unit, unit]
        norm_num
      rw [sum_congr rfl ones, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hi, card]
      norm_num
    · simp [rowMass,ed,hi]
  unfold energy
  simp_rw [row]
  simp [card]

/-- Classification at equality, with the bounded-coefficient and merge
hypotheses that arise in the dimensional induction. -/
theorem energy_eq_three_iff (c : ι → ι → ℝ) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (unit : ∀ i j, |c i j| ≤ 1) (merge : MergeBound c) :
    energy c = 3 ↔ IsSwitchedTriangle c :=
  ⟨switchedTriangle_of_equality c sym diag unit merge, energy_of_switchedTriangle c⟩


/-- The converse example is genuinely nonnegative: at every sign word a
switched triangle takes the value zero or four. -/
theorem switchedTriangle_values (c : ι → ι → ℝ) (triangle : IsSwitchedTriangle c)
    (x : ι → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    let q := 1 + (∑ i, ∑ j, c i j * x i * x j) / 2
    q = 0 ∨ q = 4 := by
  obtain ⟨s, card, σ, unit, ed⟩ := triangle
  let y i := σ i * x i
  have ys i : y i ^ 2 = 1 := by
    dsimp [y]; rw [mul_pow, ← sq_abs, unit, hx]; norm_num
  have signs (i : ι) : y i = 1 ∨ y i = -1 := by
    have e : (y i - 1) * (y i + 1) = 0 := by nlinarith [ys i]
    rcases mul_eq_zero.mp e with l | r
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have oneRow (i : ι) (hi : i ∈ s) :
      (∑ j, c i j * x i * x j) = ∑ j ∈ s, (if i = j then 0 else y i * y j) := by
    have drop : (∑ j ∈ s, c i j * x i * x j) = ∑ j, c i j * x i * x j :=
      sum_subset (subset_univ _) fun j _ hj => by simp [ed,hj]
    rw [← drop]
    apply sum_congr rfl
    intro j hj
    by_cases e : i = j
    · simp [ed,e]
    · simp [ed,hi,hj,e,y]; ring
  have drop : (∑ i ∈ s, ∑ j, c i j * x i * x j) = ∑ i, ∑ j, c i j * x i * x j :=
    sum_subset (subset_univ _) fun i _ hi => by simp [ed,hi]
  dsimp only
  rw [← drop, sum_congr rfl oneRow]
  obtain ⟨a,b,d,ab,ad,bd,e⟩ := card_eq_three.mp card
  rw [e]
  simp [ab,ad,bd,Ne.symm ab,Ne.symm ad,Ne.symm bd]
  rcases signs a with ha | ha <;> rcases signs b with hb | hb <;>
    rcases signs d with hd | hd <;> rw [ha,hb,hd] <;> norm_num

#print axioms switchedTriangle_values
#print axioms energy_le_three
#print axioms energy_eq_three_iff

end ReleaseThree
