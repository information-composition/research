import Release007.HarmonicActualPeel
import Release007.HarmonicSeedCore
/-! # The primary exterior input for §7.1 in actual quantum variables -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I R J G X Y:Type} [Fintype J] [DecidableEq J] [DecidableEq (J→ℝ)] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y]
abbrev rawLaw (H:Graded.Flags I (Aug G (J→ℝ))) (a:X→Aug G (J→ℝ)) (b:Y→Aug G (J→ℝ)) (p:Table I X) (q:Table I Y)
    (i:I) (t:G) :=fun h=>heightPoly a b (p i) (q i) H.grade (Graded.traceTable H i) (t,h)

structure PrimarySeed (p:Table I X) (q:Table I Y) (a:X→Aug G (J→ℝ)) (b:Y→Aug G (J→ℝ)) (i:I)
    (U:Set G) (H:Graded.Flags I (Aug G (J→ℝ))) : Prop where
  positive:∀t∈U,Induction.positiveTopLaw (rawLaw H a b p q i t)
  maps:∀t∈U,∀h,Induction.heightBelow (rawLaw H a b p q i t) h → ∀η,Graded.quantumSector p q a b H ((t,h),η)

theorem PrefixChoice.primary_seed {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}
    (S:PrefixChoice H row ap d u) (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdi:∀c,H.dim c≤d)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G) (U:Set G)
    (hc:∀t∈U,Graded.quantumSector p q a b H t) :
    PrimarySeed p q (augmentedPhysical a p row ap u) (augmentedPhysical b q row ap u) (row none) U S.augFlags := by
  constructor
  · intro t ht
    rw [show rawLaw S.augFlags (augmentedPhysical a p row ap u) (augmentedPhysical b q row ap u) p q (row none) t=_
      from S.raw_height_law a b p q hp hq t]
    exact S.log_positive_top hd hu hs hdi a b p q hp hq t (hc t ht)
  · intro t ht h hh η
    rw [show rawLaw S.augFlags (augmentedPhysical a p row ap u) (augmentedPhysical b q row ap u) p q (row none) t=_
      from S.raw_height_law a b p q hp hq t] at hh
    exact S.augmented_sector hd hu hs hdi p q hp hq a b t (hc t ht) h hh η

theorem PrimarySeed.lower [Fintype R] [Nonempty X] [Nonempty Y] [Module.IsTorsionFree ℤ G]
    {p:Table I X} {q:Table I Y} {a:X→Aug G (J→ℝ)} {b:Y→Aug G (J→ℝ)} {anchor:I} {U:Set G}
    {H:Graded.Flags I (Aug G (J→ℝ))} (S:PrimarySeed p q a b anchor U H)
    (hp:Positive p) (hq:Positive q) (keep:R→I) (ih:Graded.SelectedGradeStatement (Fintype.card R)) :
    Graded.SelectedReplacement (p ∘ keep) (q ∘ keep) a b (H.pullRows keep) (exteriorSelection U (rawLaw H a b p q anchor)) := by
  classical
  exact Graded.selected_torsionfree ih _ _ _ _ _ _ (fun i x=>hp _ _) (fun i y=>hq _ _)
    (fun v ht=>Graded.quantum_restrict_rows p q a b H v keep (S.maps v.1.1 ht.1 v.1.2 ht.2 v.2))

end Release007.Harmonic
