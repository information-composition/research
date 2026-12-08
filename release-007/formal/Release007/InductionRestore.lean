import Release007.InductionGraded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! §7.1 and §7.3: reconstruct dropped rows, including the apex, from conserved
augmented physical grades and the surviving anchor. The result uses the *same*
actual classical substochastic map, normalized reconstructed rows, and no
assumptions on the maps outside the selected grades. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise

variable {I J X Y F G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y] [Fintype F]

def tiltMass (v : F → ℝ) (g : F → G) (L : G →+ ℝ) : ℝ :=
  ∑ f,Real.exp (L (g f))*v f

def tiltRow (v : F → ℝ) (g : F → G) (L : G →+ ℝ) (f : F) : ℝ :=
  Real.exp (L (g f))*v f / tiltMass v g L

theorem tiltMass_pos [Nonempty F] (v : F→ℝ) (hv : ∀f,0<v f) (g : F→G) (L : G→+ℝ) :
    0 < tiltMass v g L := Finset.sum_pos (fun f _ => mul_pos (Real.exp_pos _) (hv f)) Finset.univ_nonempty

theorem tiltRow_pos [Nonempty F] (v : F→ℝ) (hv : ∀f,0<v f) (g : F→G) (L : G→+ℝ) :
    ∀f,0 < tiltRow v g L f := fun f => div_pos (mul_pos (Real.exp_pos _) (hv f)) (tiltMass_pos v hv g L)

theorem tiltRow_sum [Nonempty F] (v : F→ℝ) (hv : ∀f,0<v f) (g : F→G) (L : G→+ℝ) :
    ∑ f,tiltRow v g L f = 1 := by
  simp only [tiltRow,←Finset.sum_div]
  exact div_self (tiltMass_pos v hv g L).ne'

theorem charge_joint (A : X→ℝ) (v : F→ℝ) (a : X→G) (g : F→G) (L : G→+ℝ)
    (t : G) (z : Occ a g t) :
    (Real.exp (L (a z.1.1))*A z.1.1)*tiltRow v g L z.1.2 =
      (Real.exp (L t) / tiltMass v g L) * (A z.1.1*v z.1.2) := by
  have he : L t = L (a z.1.1)+L (g z.1.2) := (congrArg L z.property.symm).trans (map_add L _ _)
  rw [he,Real.exp_add]
  unfold tiltRow
  ring

/-- Add arbitrarily many individually tilted states at once, retaining all other
old comparisons, the finite alphabet, and the original kernel at this grade. -/
theorem classicalSector_restore (P : Table I X) (Q : Table I Y)
    (a : X→G) (b : Y→G) (g : F→G) (R : Table I F) (anchor : I) (L : J→G→+ℝ) (t : G)
    (A : Table J X) (B : Table J Y)
    (hA : ∀ j x,A j x=Real.exp (L j (a x))*P anchor x)
    (hB : ∀ j y,B j y=Real.exp (L j (b y))*Q anchor y)
    (h : classicalSector P Q a b g R t) :
    classicalSector (Sum.elim P A) (Sum.elim Q B) a b g
      (Sum.elim R (fun j => tiltRow (R anchor) g (L j))) t := by
  classical
  obtain ⟨K,hK,hExact⟩ := h
  refine ⟨K,hK,?_⟩
  rintro (i|j) w
  · exact hExact i w
  · change (∑ z : Occ a g t,(A j z.1.1*tiltRow (R anchor) g (L j) z.1.2)*K z w) =
      B j w.1.1*tiltRow (R anchor) g (L j) w.1.2
    have hz (z : Occ a g t) : A j z.1.1 * tiltRow (R anchor) g (L j) z.1.2 =
        (Real.exp (L j t)/tiltMass (R anchor) g (L j))*(P anchor z.1.1*R anchor z.1.2) := by
      rw [hA]; exact charge_joint _ _ _ _ _ _ z
    have hw : B j w.1.1 * tiltRow (R anchor) g (L j) w.1.2 =
        (Real.exp (L j t)/tiltMass (R anchor) g (L j))*(Q anchor w.1.1*R anchor w.1.2) := by
      rw [hB]; exact charge_joint _ _ _ _ _ _ w
    simp_rw [hz,hw,mul_assoc (Real.exp (L j t)/tiltMass (R anchor) g (L j)),←Finset.mul_sum]
    exact congrArg ((Real.exp (L j t)/tiltMass (R anchor) g (L j))*·) (hExact anchor w)

/-- A fully normalized positive extension (36), on exactly the retained finite
letters, with no change to spectators or anchor. -/
theorem restored_rows_probability [Nonempty F] (R : Table I F) (hr : Positive R) (hn : Normalized R)
    (g : F→G) (anchor : I) (L : J→G→+ℝ) :
    Positive (Sum.elim R (fun j=>tiltRow (R anchor) g (L j))) ∧
    Normalized (Sum.elim R (fun j=>tiltRow (R anchor) g (L j))) := by
  constructor
  · rintro (i|j) f
    · exact hr i f
    · exact tiltRow_pos _ (hr anchor) _ _ f
  · rintro (i|j)
    · exact hn i
    · exact tiltRow_sum _ (hr anchor) _ _

/-- Augmented grade is (external grade,height,all relative-denominator charges).
The anchor charge is zero; keeping it as a coordinate costs no information. -/
abbrev AugGrade (G J : Type*) := G × ℝ × (J→ℝ)

def chargeCoordinate (j : J) : AugGrade G J →+ ℝ where
  toFun z := z.2.2 j
  map_zero' := rfl
  map_add' _ _ := rfl

def apexCoordinate [Fintype J] (u : J→ℝ) : AugGrade G J →+ ℝ where
  toFun z := z.2.1 + ∑j,u j*z.2.2 j
  map_zero' := by simp
  map_add' z w := by simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]; ring

def physicalAug [Fintype J] (a : X→G) (P : Table I X) (anchor apex : I)
    (den : J→I) (u : J→ℝ) (x : X) : AugGrade G J :=
  (a x,Real.log (P apex x)-∑ j,u j*Real.log (P (den j) x),
    fun j => Real.log (P (den j) x)-Real.log (P anchor x))

theorem physical_den_tilt [Fintype J] (a : X→G) (P : Table I X) (hp : Positive P)
    (anchor apex : I) (den : J→I) (u : J→ℝ) (x : X) (j : J) :
    P (den j) x = Real.exp (chargeCoordinate j (physicalAug a P anchor apex den u x)) * P anchor x := by
  change _ = Real.exp (Real.log (P (den j) x) - Real.log (P anchor x))*P anchor x
  rw [Real.exp_sub,Real.exp_log (hp _ _),Real.exp_log (hp _ _),div_mul_cancel₀ _ (hp _ _).ne']

/-- The apparent weighted geometric-mean apex tilt is exactly a linear grading
character. This identifies the physical apex recurrence in (36), not an extra
assumption that the dropped apex already has a converter. -/
theorem physical_apex_tilt [Fintype J] (a : X→G) (P : Table I X) (hp : Positive P)
    (anchor apex : I) (den : J→I) (u : J→ℝ) (hu : ∑j,u j=1) (x : X) :
    P apex x = Real.exp (apexCoordinate u (physicalAug a P anchor apex den u x)) * P anchor x := by
  have he : apexCoordinate u (physicalAug a P anchor apex den u x) =
      Real.log (P apex x)-Real.log (P anchor x) := by
    change (Real.log (P apex x)-∑j,u j*Real.log (P (den j) x))+
      (∑ j,u j*(Real.log (P (den j) x)-Real.log (P anchor x))) = _
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hu,one_mul]
    ring
  rw [he,Real.exp_sub,Real.exp_log (hp _ _),Real.exp_log (hp _ _),div_mul_cancel₀ _ (hp _ _).ne']

end Release007.Graded
#print axioms Release007.Graded.classicalSector_restore
#print axioms Release007.Graded.physical_apex_tilt