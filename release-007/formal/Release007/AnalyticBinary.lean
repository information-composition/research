import Release007.AnalyticHinge
/-! # Release 007 §3: two hinge pencils imply an actual substochastic binary converter
Normalization uses the posterior coordinate and allows zeros in the trash column,
including a zero-total column. No rational denominators or stricter mass inequalities
are needed. -/
noncomputable section
open scoped BigOperators
namespace Release007.Analytic.Binary
variable {X Y : Type*} [Fintype X] [Fintype Y]

def plusTest (A B : X→ℝ) (s : ℝ) : ℝ := ∑x, max (A x-s*B x) 0

def minusTest (A B : X→ℝ) (s : ℝ) : ℝ := ∑x, max (s*B x-A x) 0

theorem minusTest_eq (A B : X→ℝ) (s : ℝ) :
    minusTest A B s = plusTest A B s + s*(∑x,B x) - ∑x,A x := by
  unfold minusTest plusTest
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 0≤A x-s*B x
  · rw [max_eq_left h, max_eq_right (by linarith : s*B x-A x≤0)]; ring
  · rw [max_eq_right (by linarith : A x-s*B x≤0),max_eq_left (by linarith : 0≤s*B x-A x)]; ring

def posterior (a b : ℝ) := a/(a+b)

theorem posterior_mass {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (a+b)*posterior a b=a := by
  by_cases hz : a+b=0
  · have ha0 : a=0 := by linarith
    rw [hz,zero_mul,ha0]
  · unfold posterior
    field_simp

theorem posterior_hinge {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (k : ℝ) :
    (a+b)*hinge k (posterior a b) = max (a-k*(a+b)) 0 := by
  unfold hinge
  rw [mul_max_of_nonneg _ _ (add_nonneg ha hb),mul_zero, mul_sub,posterior_mass ha hb,mul_comm (a+b) k]

theorem posterior_calls (A B : X→ℝ) (hA : ∀x, 0≤A x) (hB : ∀x, 0≤B x) (k : ℝ) :
    (∑x, (A x+B x)*hinge k (posterior (A x) (B x))) =
    if k ≤ 0 then (∑x,A x)-k*((∑x,A x)+(∑x,B x)) else
    if 1 ≤ k then 0 else (1-k)*plusTest A B (k/(1-k)) := by
  simp_rw [fun x => posterior_hinge (hA x) (hB x)]
  by_cases hk : k≤0
  · rw [if_pos hk,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply max_eq_left
    linarith [mul_nonpos_of_nonpos_of_nonneg hk (add_nonneg (hA x) (hB x)),hA x]
  · rw [if_neg hk]
    by_cases hk1 : 1≤k
    · rw [if_pos hk1]; apply Finset.sum_eq_zero
      intro x _
      refine max_eq_right ?_
      linarith [mul_nonneg (sub_nonneg.2 hk1) (add_nonneg (hA x) (hB x)),hB x]
    · rw [if_neg hk1,plusTest,Finset.mul_sum]
      have hk' : 0<1-k := by linarith
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_max_of_nonneg _ _ hk'.le,mul_zero]
      congr 1
      field_simp
      ring

/-- Equal raw row totals and the positive-pencil tests are sufficient for an
exact finite stochastic converter for TWO classical rows (zero entries allowed). -/
theorem binary_stochastic [DecidableEq Y] [Nonempty Y]
    (A B : X→ℝ) (C D : Y→ℝ) (hA : ∀x,0≤A x) (hB : ∀x,0≤B x)
    (hC : ∀y,0≤C y) (hD : ∀y,0≤D y) (h₁ : ∑y,C y=∑x,A x) (h₂ : ∑y,D y=∑x,B x)
    (ht : ∀s>0, plusTest C D s ≤ plusTest A B s) :
    ∃ K : X→Y→ℝ, (∀x y,0≤K x y) ∧ (∀x,∑y,K x y=1) ∧
      (∀y,∑x,A x*K x y=C y) ∧ (∀y,∑x,B x*K x y=D y) := by
  have hm : (∑y,(C y+D y)) = ∑x,(A x+B x) := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h₁,h₂]
  have hmn : (∑y,(C y+D y)*posterior (C y) (D y)) =
      ∑x,(A x+B x)*posterior (A x) (B x) := by
    simp_rw [fun y => posterior_mass (hC y) (hD y),fun x => posterior_mass (hA x) (hB x)]
    exact h₁
  have hh (k : ℝ) : (∑y,(C y+D y)*hinge k (posterior (C y) (D y))) ≤
      ∑x,(A x+B x)*hinge k (posterior (A x) (B x)) := by
    rw [posterior_calls C D hC hD,posterior_calls A B hA hB,h₁,h₂]
    by_cases hk : k≤0
    · simp [hk]
    · by_cases hk' : 1≤k
      · simp [hk,hk']
      · simp only [if_neg hk,if_neg hk']
        have hpos : 0<1-k := by linarith
        exact mul_le_mul_of_nonneg_left (ht _ (div_pos (lt_of_not_ge hk) hpos)) hpos.le
  obtain ⟨K,hK,hs,hM,hZ⟩ := kernel_of_hinges (fun x => A x+B x)
    (fun x => posterior (A x) (B x)) (fun y => C y+D y) (fun y => posterior (C y) (D y))
    (fun y => add_nonneg (hC y) (hD y)) hm hmn hh
  have ha (y : Y) : (∑x,A x*K x y)=C y := calc
    _ = ∑x,(A x+B x)*K x y*posterior (A x) (B x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_right_comm (A x+B x) (K x y), posterior_mass (hA x) (hB x)]
    _ = (C y+D y)*posterior (C y) (D y) := hZ y
    _ = C y := posterior_mass (hC y) (hD y)
  refine ⟨K,hK,hs,ha,?_⟩
  intro y
  have h := hM y
  simp_rw [add_mul,Finset.sum_add_distrib,ha y] at h
  linarith

def withTrash (C : Y→ℝ) (d : ℝ) : Option Y→ℝ
  | none => d
  | some y => C y

theorem withTrash_sum (C : Y→ℝ) (d : ℝ) : (∑ y, withTrash C d y) = d+∑y,C y := by
  rw [Fintype.sum_option]; rfl

theorem withTrash_plus (C D : Y→ℝ) (d e s : ℝ) :
    plusTest (withTrash C d) (withTrash D e) s = max (d-s*e) 0+plusTest C D s := by
  unfold plusTest; rw [Fintype.sum_option]; rfl

/-- Eq. (5) for both signs, together with row-mass deficits, suffices to construct a
genuine substochastic binary kernel. The target may be empty; either deficit may vanish. -/
theorem binary_substochastic [DecidableEq Y]
    (A B : X→ℝ) (C D : Y→ℝ) (hA : ∀x,0≤A x) (hB : ∀x,0≤B x)
    (hC : ∀y,0≤C y) (hD : ∀y,0≤D y)
    (h₁ : ∑y,C y ≤ ∑x,A x) (h₂ : ∑y,D y ≤ ∑x,B x)
    (hp : ∀s>0, plusTest C D s ≤ plusTest A B s)
    (hn : ∀s>0, minusTest C D s ≤ minusTest A B s) :
    ∃ K : X→Y→ℝ, (∀x y,0≤K x y) ∧ (∀x,∑y,K x y≤1) ∧
      (∀y,∑x,A x*K x y=C y) ∧ (∀y,∑x,B x*K x y=D y) := by
  let d := (∑x,A x)-∑y,C y
  let e := (∑x,B x)-∑y,D y
  have hC' : ∀j,0≤withTrash C d j := fun j =>
    match j with | none => sub_nonneg.2 h₁ | some y => hC y
  have hD' : ∀j,0≤withTrash D e j := fun j =>
    match j with | none => sub_nonneg.2 h₂ | some y => hD y
  have ht (s : ℝ) (hs : 0<s) :
      plusTest (withTrash C d) (withTrash D e) s ≤ plusTest A B s := by
    rw [withTrash_plus]
    have hmn := hn s hs
    rw [minusTest_eq,minusTest_eq] at hmn
    have hle : d-s*e ≤ plusTest A B s-plusTest C D s := by dsimp [d,e]; linarith
    linarith [max_le hle (sub_nonneg.2 (hp s hs))]
  obtain ⟨K,hK,hSum,ha,hb⟩ := binary_stochastic A B (withTrash C d) (withTrash D e)
    hA hB hC' hD' (by rw [withTrash_sum]; dsimp [d]; ring)
    (by rw [withTrash_sum]; dsimp [e]; ring) ht
  refine ⟨fun x y => K x (some y),fun x y => hK x (some y),?_,fun y => ha (some y),fun y => hb (some y)⟩
  intro x
  have hs := hSum x
  rw [Fintype.sum_option] at hs
  linarith [hK x none]

/-- Substochastic post-processing contracts the positive-part sum for every signed pencil.
This direction needs no restrictions on the signs of the pencil entries. -/
theorem signed_contraction (Z : X→ℝ) (K : X→Y→ℝ) (hK : ∀x y,0≤K x y)
    (hs : ∀x,∑y,K x y≤1) :
    (∑y, max (∑x,Z x*K x y) 0) ≤ ∑x,max (Z x) 0 := by
  calc
    _ ≤ ∑y,∑x,max (Z x) 0*K x y := by
      apply Finset.sum_le_sum
      intro y _
      apply max_le
      · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hK x y)
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (le_max_right _ _) (hK x y)
    _ = ∑x,max (Z x) 0*(∑y,K x y) := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      simpa using mul_le_mul_of_nonneg_left (hs x) (le_max_right (Z x) 0)

theorem total_contraction (A : X→ℝ) (C : Y→ℝ) (K : X→Y→ℝ) (hA : ∀x,0≤A x)
    (hs : ∀x,∑y,K x y≤1) (hc : ∀ y,∑x,A x*K x y=C y) : (∑y,C y) ≤ ∑x,A x := by
  calc
    _ = ∑y,∑x,A x*K x y := by simp_rw [hc]
    _ = ∑x,A x*(∑y,K x y) := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun x _ => by simpa using mul_le_mul_of_nonneg_left (hs x) (hA x)

/-- Exact iff, including absent/zero trash. The necessity side holds at EVERY real threshold;
strictly positive threshold tests already suffice in the converse direction. -/
theorem binary_substochastic_iff [DecidableEq Y]
    (A B : X→ℝ) (C D : Y→ℝ) (hA : ∀x,0≤A x) (hB : ∀x,0≤B x)
    (hC : ∀y,0≤C y) (hD : ∀y,0≤D y) :
    (∃ K : X→Y→ℝ, (∀x y,0≤K x y) ∧ (∀x,∑y,K x y≤1) ∧
      (∀y,∑x,A x*K x y=C y) ∧ (∀y,∑x,B x*K x y=D y)) ↔
    ((∑y,C y) ≤ ∑x,A x) ∧ ((∑y,D y) ≤ ∑x,B x) ∧
      (∀s>0,plusTest C D s≤plusTest A B s) ∧ (∀s>0,minusTest C D s≤minusTest A B s) := by
  constructor
  · rintro ⟨K,hK,hs,ha,hb⟩
    refine ⟨total_contraction A C K hA hs ha,total_contraction B D K hB hs hb,?_,?_⟩
    · intro s _
      have he (y : Y) : (∑x,(A x-s*B x)*K x y) = C y-s*D y := by
        simp_rw [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,ha,hb]
      simpa only [he,plusTest] using signed_contraction (fun x => A x-s*B x) K hK hs
    · intro s _
      have he (y : Y) : (∑x,(s*B x-A x)*K x y) = s*D y-C y := by
        simp_rw [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,ha,hb]
      simpa only [he,minusTest] using signed_contraction (fun x => s*B x-A x) K hK hs
  · rintro ⟨hm₁,hm₂,hp,hn⟩
    exact binary_substochastic A B C D hA hB hC hD hm₁ hm₂ hp hn

#print axioms binary_substochastic_iff
#print axioms binary_stochastic
#print axioms binary_substochastic
end Release007.Analytic.Binary
