import Release007.InductionGraded
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! §7.4 neutral-sector spectator construction. The actual stochastic budget
is unchanged, the full product table is converted for arbitrary spectator
weights (they needn't have a prescribed trace/profile), and the appended
finite grade support induces precisely the universal erosion used in the paper. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise

variable {I X Y S F G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Partition a Cartesian total grade into the spectator letter and the remaining
pair at the translated total. -/
def spectatorOcc (a : X → G) (g : F → G) (d : S → G) (t : G) :
    Occ (fun z : X×S => a z.1+d z.2) g t ≃ (Σ s,Occ a g (t-d s)) where
  toFun z := ⟨z.1.1.2,⟨(z.1.1.1,z.1.2),by
    apply eq_sub_iff_add_eq.mpr
    calc
      a z.1.1.1+g z.1.2+d z.1.1.2 = a z.1.1.1+d z.1.1.2+g z.1.2 := by abel
      _=t := z.property⟩⟩
  invFun z := ⟨((z.2.1.1,z.1),z.2.1.2),by
    calc
      a z.2.1.1+d z.1+g z.2.1.2 = a z.2.1.1+g z.2.1.2+d z.1 := by abel
      _=t := eq_sub_iff_add_eq.mp z.2.property⟩
  left_inv z := rfl
  right_inv z := rfl

variable {A B : S → Type*} [DecidableEq S] [Fintype S] [∀ s,Fintype (A s)] [∀ s,Fintype (B s)]

def spectatorKernel (K : (s:S)→A s→B s→ℝ) (z : Sigma A) (w : Sigma B) : ℝ :=
  if h : z.1=w.1 then K w.1 (h ▸ z.2) w.2 else 0

theorem spectatorKernel_cap (K : (s:S)→A s→B s→ℝ) (h : ∀ s,Substochastic (K s)) :
    Substochastic (spectatorKernel K) := by
  constructor
  · rintro ⟨a,z⟩ ⟨b,w⟩
    by_cases he : a=b
    · subst b
      simpa [spectatorKernel] using (h a).1 z w
    · simp [spectatorKernel,he]
  · rintro ⟨a,z⟩
    rw [Fintype.sum_sigma,Finset.sum_eq_single a]
    · simpa [spectatorKernel] using (h a).2 z
    · intro b _ hb
      simp [spectatorKernel,Ne.symm hb]
    · simp

theorem spectatorKernel_exact (P : (s:S)→Table I (A s)) (Q : (s:S)→Table I (B s))
    (weights : Table I S) (K : (s:S)→A s→B s→ℝ) (he : ∀ s,Converts (P s) (Q s) (K s)) :
    Converts (fun i (z:Sigma A) => weights i z.1 * P z.1 i z.2)
      (fun i (w:Sigma B) => weights i w.1 * Q w.1 i w.2) (spectatorKernel K) := by
  intro i w
  obtain ⟨b,w⟩ := w
  rw [Fintype.sum_sigma,Finset.sum_eq_single b]
  · simpa only [spectatorKernel,dif_pos rfl,mul_assoc,← Finset.mul_sum] using
      congrArg (weights i b * ·) (he b i w)
  · intro a _ ha
    simp [spectatorKernel,ha]
  · simp

variable [Fintype X] [Fintype Y] [Fintype F]

/-- A selected classical comparison remains exact after tensoring *any* classical
spectator that is copied unchanged. Each label uses its own genuine old converter.
No commensurability or matching between other spectators' row weights is needed. -/
theorem classical_spectator (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G)
    (g : F → G) (R : Table I F) (d : S → G) (W : Table I S) (t : G)
    (hc : ∀ s, classicalSector P Q a b g R (t-d s)) :
    classicalSector (product P W) (product Q W)
      (fun z : X × S => a z.1+d z.2) (fun z : Y × S => b z.1+d z.2) g R t := by
  classical
  choose K hK hExact using hc
  let eX := spectatorOcc a g d t
  let eY := spectatorOcc b g d t
  let p := fun s i (z:Occ a g (t-d s)) => P i z.1.1 * R i z.1.2
  let q := fun s i (w:Occ b g (t-d s)) => Q i w.1.1 * R i w.1.2
  have hs := spectatorKernel_cap K hK
  have he := spectatorKernel_exact p q W K hExact
  let T := fun z w => spectatorKernel K (eX z) (eY w)
  refine ⟨T,⟨fun z w => hs.1 _ _,fun z => (eY.sum_comp _).le.trans (hs.2 (eX z))⟩,fun i w => ?_⟩
  let v := fun z : (Σ s,Occ a g (t-d s)) => (W i z.1 * p z.1 i z.2) * spectatorKernel K z (eY w)
  calc
    _ = ∑ z,v (eX z) := by
      apply Finset.sum_congr rfl
      intro z _
      change P i z.1.1.1 * W i z.1.1.2 * R i z.1.2 * T z w =
        W i z.1.1.2 * (P i z.1.1.1 * R i z.1.2) * T z w
      ring
    _ = ∑ z,v z := eX.sum_comp v
    _ = W i (eY w).1 * q (eY w).1 i (eY w).2 := he i (eY w)
    _ = _ := by change _ = Q i w.1.1.1 * W i w.1.1.2 * R i w.1.2; dsimp [q,eY,spectatorOcc]; ring

theorem classical_spectator_erosion (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G)
    (g : F → G) (R : Table I F) (d : S → G) (W : Table I S) (U : Set G)
    (hc : ∀ t∈U,classicalSector P Q a b g R t) :
    ∀ t∈Induction.erosion U (flagSupport d), classicalSector (product P W) (product Q W)
      (fun z : X × S => a z.1+d z.2) (fun z : Y × S => b z.1+d z.2) g R t := by
  intro t ht
  apply classical_spectator
  intro s
  exact hc _ (ht _ (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩))

end Release007.Graded
#print axioms Release007.Graded.classical_spectator_erosion