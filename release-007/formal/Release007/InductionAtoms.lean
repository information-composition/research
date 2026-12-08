import Release007.Foundations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-! Section 6.2: equal weighted likelihood atoms give actual rowwise exact
stochastic comparisons, including raw rows with nonunit total mass. The same
identity survives arbitrary restriction of hypotheses and change of anchor. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators

variable {I X Y S T : Type*} [Fintype X] [Fintype Y]

def fiberMass (w : X → ℝ) (s : X → S) (v : S) : ℝ := by
  classical
  exact ∑ x, if s x = v then w x else 0

/-- Likelihood vectors (before the injective log on strictly positive values).
Keeping the anchor coordinate, which equals 1, does not change the atoms. -/
def likelihood (P : Table I X) (b : I) (x : X) : I → ℝ := fun i => P i x / P b x

def sameAtoms (P : Table I X) (Q : Table I Y) (b : I) : Prop :=
  ∀ v, fiberMass (P b) (likelihood P b) v = fiberMass (Q b) (likelihood Q b) v

private theorem fiberMass_pos (w : X → ℝ) (s : X → S) (hw : ∀ x, 0 < w x) (x : X) :
    0 < fiberMass w s (s x) := by
  classical
  calc
    0 < w x := hw x
    _ = (if s x = s x then w x else 0) := by simp
    _ ≤ fiberMass w s (s x) :=
      Finset.single_le_sum (f := fun z => if s z=s x then w z else 0)
        (fun i _ => by dsimp only; split_ifs <;> first | exact (hw i).le | exact le_rfl) (Finset.mem_univ x)

def splitKernel (P : Table I X) (Q : Table I Y) (b : I) : X → Y → ℝ := by
  classical
  exact fun x y => if likelihood P b x = likelihood Q b y then
    Q b y / fiberMass (Q b) (likelihood Q b) (likelihood Q b y) else 0

/-- Construct the converter itself: merge by the source likelihood vector and
split using the target anchor weights inside that vector's fiber. -/
theorem sameAtoms_stochastic (P : Table I X) (Q : Table I Y) (b : I)
    (hp : Positive P) (hq : Positive Q) (ha : sameAtoms P Q b) :
    Stochastic (splitKernel P Q b) ∧ Converts P Q (splitKernel P Q b) := by
  classical
  let sp := likelihood P b
  let sq := likelihood Q b
  let m := fiberMass (Q b) sq
  have hm (y : Y) : 0 < m (sq y) := fiberMass_pos (Q b) sq (hq b) y
  have hmx (x : X) : 0 < m (sp x) := by
    change 0 < fiberMass (Q b) (likelihood Q b) (sp x)
    rw [← ha (sp x)]
    exact fiberMass_pos (P b) sp (hp b) x
  refine ⟨⟨fun x y => ?_,fun x => ?_⟩,fun i y => ?_⟩
  · change 0 ≤ if sp x=sq y then Q b y/m (sq y) else 0
    split_ifs <;> first | exact div_nonneg (hq b y).le (hm y).le | exact le_rfl
  · calc
      ∑ y, splitKernel P Q b x y = (m (sp x)) / (m (sp x)) := by
        change _ = (∑ y, if sq y = sp x then Q b y else 0) / m (sp x)
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro y _
        change (if sp x=sq y then Q b y/m (sq y) else 0) = _
        by_cases h : sp x=sq y
        · simp only [h,if_true]
        · simp only [if_neg h,if_neg (Ne.symm h),zero_div]
      _ = 1 := div_self (hmx x).ne'
  · have hpval (x : X) : sp x i * P b x = P i x := div_mul_cancel₀ _ (hp b x).ne'
    have hqval : sq y i * Q b y = Q i y := div_mul_cancel₀ _ (hq b y).ne'
    calc
      ∑ x, P i x * splitKernel P Q b x y =
          (sq y i * (Q b y / m (sq y))) * fiberMass (P b) sp (sq y) := by
        unfold fiberMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        change P i x * (if sp x=sq y then Q b y/m (sq y) else 0) = _
        by_cases h : sp x=sq y
        · simp only [h,if_true]
          rw [← hpval x,h]
          ring
        · simp [h]
      _ = (sq y i * (Q b y / m (sq y))) * m (sq y) := by rw [ha (sq y)]
      _ = Q i y := by rw [mul_assoc,div_mul_cancel₀ _ (hm y).ne',hqval]

/-- Both stochastic directions, not just equality of a scalar diagnostic. -/
theorem sameAtoms_equivalence (P : Table I X) (Q : Table I Y) (b : I)
    (hp : Positive P) (hq : Positive Q) (ha : sameAtoms P Q b) :
    (∃ K, Stochastic K ∧ Converts P Q K) ∧ (∃ K, Stochastic K ∧ Converts Q P K) :=
  ⟨⟨_,sameAtoms_stochastic P Q b hp hq ha⟩,
   ⟨_,sameAtoms_stochastic Q P b hq hp (fun v => (ha v).symm)⟩⟩

theorem sum_test_on_fibers (w : X → ℝ) (s : X → S) (C : Finset S)
    (hc : ∀ x, s x ∈ C) (f : S → ℝ) :
    (∑ x, f (s x) * w x) = ∑ v ∈ C, f v * fiberMass w s v := by
  classical
  simp only [fiberMass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  symm
  calc
    ∑ v ∈ C, f v * (if s x=v then w x else 0) =
      ∑ v ∈ C, if s x=v then f v * w x else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        split_ifs <;> simp
    _ = _ := by simp [hc x]

/-- Equal atoms give equal weighted tests. Finite *label* spaces suffice; the
likelihood space need never be discretized or made finite. -/
theorem eq_sum_test_of_fiberMass (p : X → ℝ) (q : Y → ℝ) (s : X → S) (t : Y → S)
    (h : ∀ v, fiberMass p s v = fiberMass q t v) (f : S → ℝ) :
    (∑ x, f (s x) * p x) = ∑ y, f (t y) * q y := by
  classical
  let C := (Finset.univ.image s) ∪ (Finset.univ.image t)
  have h1 (x : X) : s x ∈ C := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have h2 (y : Y) : t y ∈ C := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
  rw [sum_test_on_fibers p s C h1, sum_test_on_fibers q t C h2]
  simp_rw [h]

private def likelihoodProj {J : Type*} (sel : J → I) (j₀ : J) (r : I → ℝ) (j : J) :
    ℝ := r (sel j) / r (sel j₀)

private theorem likelihood_projection {A J : Type*} (Z : Table I A) (b : I) (sel : J → I)
    (j₀ : J) (hz : Positive Z) (a : A) :
    likelihoodProj sel j₀ (likelihood Z b a) = likelihood (fun j => Z (sel j)) j₀ a := by
  funext j
  simp only [likelihoodProj,likelihood]
  field_simp [(hz b a).ne',(hz (sel j₀) a).ne']

private theorem likelihood_reweight_test {A J : Type*} [DecidableEq (J → ℝ)] (Z : Table I A) (b : I) (sel : J → I)
    (j₀ : J) (hz : Positive Z) (a : A) (v : J → ℝ) :
    (if likelihoodProj sel j₀ (likelihood Z b a)=v then likelihood Z b a (sel j₀) else 0) * Z b a =
        (if likelihood (fun j => Z (sel j)) j₀ a=v then Z (sel j₀) a else 0) := by
  classical
  rw [likelihood_projection Z b sel j₀ hz a]
  split_ifs <;> simp [likelihood,div_mul_cancel₀ _ (hz b a).ne']

/-- Equivalence of the full atomic likelihood measures descends to any selection
of hypotheses, even when the new anchor differs from the original one.
Contrapositively: a pair defect forces a defect on every larger hypothesis set. -/
theorem sameAtoms_restrict_reanchor {J : Type*} (P : Table I X) (Q : Table I Y) (b : I)
    (hp : Positive P) (hq : Positive Q) (h : sameAtoms P Q b) (sel : J → I) (j₀ : J) :
    sameAtoms (fun j => P (sel j)) (fun j => Q (sel j)) j₀ := by
  classical
  intro v
  let test := fun r : I → ℝ => if likelihoodProj sel j₀ r = v then r (sel j₀) else 0
  have hh := eq_sum_test_of_fiberMass (P b) (Q b) (likelihood P b) (likelihood Q b) h test
  simpa only [test,likelihood_reweight_test P b sel j₀ hp,likelihood_reweight_test Q b sel j₀ hq,fiberMass] using hh

end Release007.Induction
#print axioms Release007.Induction.sameAtoms_equivalence
#print axioms Release007.Induction.sameAtoms_restrict_reanchor