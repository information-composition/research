import PairRestriction
import ReleaseThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Sqrt

/-! Passage from nonnegative sign-cube quadratics to the row theorem. -/
noncomputable section
open Finset
namespace CutCube

variable {ι : Type*} [DecidableEq ι]

def Q (s : Finset ι) (c : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  edgeSum s fun i j => c i j * x i * x j

def V (s : Finset ι) (c : ι → ι → ℝ) : ℝ := edgeSum s fun i j => (c i j)^2

def Valid (s : Finset ι) (m : ℝ) (c : ι → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i ∈ s, x i ^ 2 = 1) → 0 ≤ m + Q s c x

omit [DecidableEq ι] in
private theorem scale_Q (s : Finset ι) (b : ℝ) (c : ι → ι → ℝ) (x : ι → ℝ) :
    Q s (fun i j => b * c i j) x = b * Q s c x := by
  unfold Q edgeSum
  simp_rw [show ∀ i j, b*c i j*x i*x j = b*(c i j*x i*x j) by intro i j; ring, ← mul_sum]
  ring

omit [DecidableEq ι] in
private theorem scale_V (s : Finset ι) (b : ℝ) (c : ι → ι → ℝ) :
    V s (fun i j => b * c i j) = b^2 * V s c := by
  unfold V edgeSum
  simp_rw [mul_pow, ← mul_sum]
  ring

private def normalizedBound (s : Finset ι) := ∀ c : ι → ι → ℝ,
  (∀ i j, c i j = c j i) → (∀ i, c i i = 0) → Valid s 1 c → V s c ≤ 3

omit [DecidableEq ι] in
private theorem homogeneous (s : Finset ι) (ih : normalizedBound s)
    (m : ℝ) (hm : 0 ≤ m) (c : ι → ι → ℝ) (sy : ∀ i j, c i j = c j i)
    (hd : ∀ i, c i i = 0) (hv : Valid s m c) : V s c ≤ 3*m^2 := by
  have pos (b : ℝ) (hb : 0 < b) (hmb : m ≤ b) : V s c ≤ 3*b^2 := by
    have h := ih (fun i j => b⁻¹*c i j) (fun i j => congrArg (b⁻¹ * ·) (sy i j))
      (fun i => by simp [hd]) (by
        intro x hx
        rw [scale_Q]
        have hval := hv x hx
        have hn : 0 ≤ b⁻¹*(b+Q s c x) := mul_nonneg (inv_nonneg.mpr hb.le) (by linarith)
        rwa [mul_add, inv_mul_cancel₀ hb.ne'] at hn)
    rw [scale_V] at h
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg b)
    simp only [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hb.ne'), one_mul] at hh
    linarith
  rcases hm.eq_or_lt with eq | gt
  · subst m
    by_contra! hp
    simp at hp
    have hs := Real.sq_sqrt hp.le
    have hh := pos (Real.sqrt (V s c)/2) (by positivity) (by positivity)
    nlinarith
  · exact pos m gt le_rfl

private def fused (c : ι → ι → ℝ) (i j : ι) (τ : ℝ) (k l : ι) :=
  if k = i then (if l = i then 0 else c i l + τ*c j l)
  else if l = i then c i k + τ*c j k else c k l

private theorem fused_sym (c : ι → ι → ℝ) (sy : ∀ i j, c i j = c j i) (i j : ι) (τ : ℝ)
    (k l : ι) : fused c i j τ k l = fused c i j τ l k := by
  by_cases a : k=i <;> by_cases b : l=i <;> simp [fused,a,b,sy k l]

private theorem fused_diag (c : ι → ι → ℝ) (hd : ∀ i, c i i=0) (i j : ι) (τ : ℝ)
    (k : ι) : fused c i j τ k k = 0 := by by_cases h : k=i <;> simp [fused,h,hd]

omit [DecidableEq ι] in
private theorem sum_congr₂ (s : Finset ι) {f g : ι → ι → ℝ}
    (eq : ∀ k ∈ s, ∀ l ∈ s, f k l = g k l) : edgeSum s f = edgeSum s g := by
  unfold edgeSum
  rw [sum_congr rfl (fun k hk => sum_congr rfl (fun l hl => eq k hk l hl))]

private theorem fuse_eval (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (i j : ι) (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j)
    (τ : ℝ) (hτ : τ^2=1) (hv : Valid (insert i (insert j s)) 1 c) :
    Valid (insert i s) (1+τ*c i j) (fused c i j τ) := by
  intro x hx
  let y := Function.update x j (τ*x i)
  have yi : y i=x i := Function.update_of_ne hne _ _
  have yj : y j=τ*x i := Function.update_self ..
  have ys (l : ι) (hl : l ∈ s) : y l=x l :=
    Function.update_of_ne (show l ≠ j from fun eq => hj (eq ▸ hl)) _ _
  have hu := hx i (mem_insert_self ..)
  have hp := hv y (by
    intro l hl
    simp only [mem_insert] at hl
    rcases hl with rfl | rfl | h
    · rwa [yi]
    · rw [yj,mul_pow,hτ,hu,mul_one]
    · rw [ys l h]; exact hx l (mem_insert_of_mem h))
  unfold Q at hp ⊢
  rw [quadratic_pair s c sy hd i j hi hj hne y, yi, yj,
      identify_signs s _ _ _ _ _ _ _ hu] at hp
  rw [edgeSum_insert _ _ (fun k l => by rw [fused_sym c sy i j τ k l];ring)
    (fun k => by simp [fused_diag c hd]) i hi]
  have h1 := sum_congr₂ s (f := fun k l => fused c i j τ k l*x k*x l)
    (g := fun k l => c k l*y k*y l) (by
      intro k hk l hl
      have ak : k ≠ i := fun eq => hi (eq ▸ hk)
      have al : l ≠ i := fun eq => hi (eq ▸ hl)
      simp [fused,ak,al,ys k hk,ys l hl])
  have h2 := sum_congr (s₁:=s) rfl (g:=fun l => x i*(c i l+τ*c j l)*y l)
    (f:=fun l => fused c i j τ i l*x i*x l) (by
      intro l hl
      have al : l ≠ i := fun eq => hi (eq ▸ hl)
      change fused c i j τ i l*x i*x l = x i*(c i l+τ*c j l)*y l
      rw [show fused c i j τ i l = c i l + τ*c j l by simp [fused, al], ys l hl]
      ring)
  rw [h1,h2]
  linarith


private theorem fuse_energy (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (i j : ι) (hi : i ∉ s) (τ : ℝ) :
    V (insert i s) (fused c i j τ) = V s c + ∑ k ∈ s, (c i k+τ*c j k)^2 := by
  unfold V
  rw [edgeSum_insert s _ (fun k l => by rw [fused_sym c sy i j τ k l])
    (fun k => by simp [fused_diag c hd]) i hi]
  congr 1
  · apply sum_congr₂
    intro k hk l hl
    have a : k ≠ i := fun eq => hi (eq ▸ hk)
    have b : l ≠ i := fun eq => hi (eq ▸ hl)
    simp [fused,a,b]
  · apply sum_congr rfl
    intro k hk
    have a : k ≠ i := fun eq => hi (eq ▸ hk)
    simp [fused,a]

private theorem two_data (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (hv : Valid s 1 c) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (ih : ∀ t : Finset ι, t.card < s.card → normalizedBound t) :
    |c i j| ≤ 1 ∧ 2*|(∑ k ∈ s, c i k*c j k)-3*c i j| ≤ 3+4*c i j^2-V s c := by
  let t := (s.erase i).erase j
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hne,hj⟩
  have hti : i ∉ t := by simp [t]
  have htj : j ∉ t := by simp [t]
  have hs : insert i (insert j t) = s := by
    dsimp [t]; rw [insert_erase hj',insert_erase hi]
  have hv' : Valid (insert i (insert j t)) 1 c := by rwa [hs]
  have bound := edge_coefficient_le t c sy hd i j hti htj hne hv'
  refine ⟨bound, ?_⟩
  have htcard : (insert i t).card < s.card := by
    rw [← hs,card_insert_of_notMem (show i ∉ insert j t by simp [hne,hti]),
      card_insert_of_notMem htj,card_insert_of_notMem hti];omega
  have hmerged (τ : ℝ) (hτ : τ^2=1) : 0 ≤ 1+τ*c i j := by
    obtain h | h := mul_eq_zero.mp (show (τ-1)*(τ+1)=0 by nlinarith)
    · have e : τ = 1 := by linarith
      rw [e]; linarith [(abs_le.mp bound).1]
    · have e : τ = -1 := by linarith
      rw [e]; linarith [(abs_le.mp bound).2]
  have hm (τ : ℝ) (hτ : τ^2=1) := homogeneous (insert i t) (ih _ htcard) (1+τ*c i j)
    (hmerged τ hτ) (fused c i j τ) (fused_sym c sy i j τ) (fused_diag c hd i j τ)
    (fuse_eval t c sy hd i j hti htj hne τ hτ hv')
  have localBound := pair_bound_of_restrictions t (c i j) (V t c) (c i) (c j)
    (fun τ hτ => by simpa only [fuse_energy t c sy hd i j hti τ] using hm τ hτ)
  rw [← hs]; unfold V
  rw [energy_pair t c sy hd i j hti htj hne, sum_insert (by simp [hne,hti]), sum_insert htj]
  simp only [hd,zero_mul,mul_zero,zero_add]
  simpa [sum_insert, hne, hti, htj, hd, V] using localBound


omit [DecidableEq ι] in
private theorem subtype_energy (s : Finset ι) (c : ι → ι → ℝ) :
    ReleaseThree.energy (fun (i j : s) => c i j) = V s c := by
  unfold ReleaseThree.energy ReleaseThree.rowMass V edgeSum
  have inner (i : s) := sum_coe_sort s (fun j : ι => c i j ^ 2)
  simp_rw [inner]
  rw [sum_coe_sort s (fun i : ι => ∑ j ∈ s, c i j ^ 2)]

private theorem cube_induction (s : Finset ι) : normalizedBound s := by
  have aux (n : ℕ) : ∀ t : Finset ι, t.card = n → normalizedBound t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs c sy hd hv
      have smaller (t : Finset ι) (ht : t.card < s.card) : normalizedBound t :=
        ih t.card (by omega) t rfl
      have pair (i j : s) (hne : i ≠ j) :=
        two_data s c sy hd hv i j i.property j.property (fun eq => hne (Subtype.ext eq)) smaller
      rw [← subtype_energy s c]
      apply ReleaseThree.energy_le_three (fun (i j : s) => c i j)
        (fun i j => sy i j) (fun i => hd i)
      · intro i j
        by_cases h : i = j
        · subst j; simp [hd]
        · exact (pair i j h).1
      · intro i j h
        rw [subtype_energy]
        change 2 * |(∑ k : s, c i k*c j k) - 3*c i j| ≤ _
        rw [sum_coe_sort s (fun k : ι => c i k * c j k)]
        exact (pair i j h).2
  exact aux s.card s rfl

/-- The sharp bound for any finite symmetric zero-diagonal system of edge weights. -/
theorem nonnegative_cube_energy_le_three (s : Finset ι) (c : ι → ι → ℝ)
    (sy : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (hv : Valid s 1 c) : V s c ≤ 3 :=
  cube_induction s c sy hd hv

/-- Equality on the whole cube is equivalent to a triangle with vertex signs. -/
theorem nonnegative_cube_equality [Fintype ι] (c : ι → ι → ℝ)
    (sy : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (hv : Valid univ 1 c) : V univ c = 3 ↔ ReleaseThree.IsSwitchedTriangle c := by
  have pair (i j : ι) (hne : i ≠ j) :=
    two_data univ c sy hd hv i j (mem_univ i) (mem_univ j) hne (fun t _ => cube_induction t)
  apply ReleaseThree.energy_eq_three_iff c sy hd
  · intro i j
    by_cases h : i = j
    · subst j; simp [hd]
    · exact (pair i j h).1
  · intro i j h; exact (pair i j h).2

end CutCube

#print axioms CutCube.nonnegative_cube_energy_le_three
#print axioms CutCube.nonnegative_cube_equality
