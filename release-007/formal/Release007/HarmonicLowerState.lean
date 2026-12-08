import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Module.Torsion.Pi
import Release007.HarmonicDiagnostic
import Release007.InductionEmbedding
/-! # Lower-state induction on the whole (35) selection, with exact convolution in the actual ambient group -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X Y:Type} [Fintype J] [DecidableEq J] [DecidableEq (J→ℝ)] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

def exteriorSelection (U:Set G) (D:G→ℝ→ℝ) : Set ((G×ℝ)×(J→ℝ)) :=
  {v|v.1.1∈U ∧ Induction.heightBelow (D v.1.1) v.1.2}

set_option maxHeartbeats 850000 in
theorem PrefixChoice.lower_state_replacement {R:Type} [Fintype R] [Nonempty X] [Nonempty Y] [Module.IsTorsionFree ℤ G]
    (S:PrefixChoice H row ap d u) (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdi:∀c,H.dim c≤d)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G) (U:Set G)
    (hc:∀t∈U,Graded.quantumSector p q a b H t) (keep:R→I) (ih:Graded.SelectedGradeStatement (Fintype.card R)) :
    Graded.SelectedReplacement (p ∘ keep) (q ∘ keep) (augmentedPhysical a p row ap u) (augmentedPhysical b q row ap u)
      (S.augFlags.pullRows keep) (exteriorSelection U (S.logDelta p q a b)) := by
  classical
  exact Graded.selected_torsionfree ih _ _ _ _ _ _ (fun i x=>hp (keep i) x) (fun i y=>hq (keep i) y)
    (fun z hz=>S.retained_sector hd hu hs hdi p q hp hq a b keep z.1.1 (hc _ hz.1) z.1.2 hz.2 z.2)

theorem exterior_erosion_iff (U:Set G) (D:G→ℝ→ℝ) (B:Finset ((G×ℝ)×(J→ℝ)))
    (w:{s//s∈B}→ℝ) (hw:∀s,0<w s) (T:G) (h:ℝ) (η:J→ℝ)
    (hU:∀s∈B,T-s.1.1∈U) (hl:∀t∈U,Induction.positiveTopLaw (D t)) :
    ((T,h),η)∈Induction.erosion (exteriorSelection U D) B ↔
    Induction.heightBelow (Induction.heightMix (fun s:{s//s∈B}=>D (T-s.val.1.1)) (fun s=>s.val.1.2) w) h := by
  rw [Induction.heightMix_erosion_iff _ _ _ hw (fun s=>hl _ (hU s.val s.property)) h]
  constructor
  · intro hh s
    exact (hh s.val s.property).2
  · intro hh s hs
    exact ⟨hU s hs,hh ⟨s,hs⟩⟩

end Release007.Harmonic
