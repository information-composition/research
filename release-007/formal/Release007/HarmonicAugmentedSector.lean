import Release007.HarmonicTiedHeights
import Release007.HarmonicChargeEquiv
import Release007.InductionReindex
/-! # Equation (35): all augmented exterior fibers have actual finite quantum comparators -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G X Y:Type} [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]

set_option maxHeartbeats 1000000 in
theorem charge_sector_of_tied [DecidableEq (J→ℝ)] (H:Graded.Flags I G) (b:I) (den:J→I)
    (a:X→G) (a':Y→G) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (t:G)
    (h:∃r:ℕ,TiedRaw H b den (oldIndex H a t) (oldIndex H a' t) (oldTable H a p t) (oldTable H a' q t) (Fin r))
    (v:J→ℝ) : Graded.quantumSector p q (chargedPhysical a p b den) (chargedPhysical a' q b den)
      (chargedFlags H b den) (t,v) := by
  obtain ⟨r,K,ht,he,hr⟩:=h
  let gr:=chargedGrade H b den
  let si:=oldIndex H a t
  let ti:=oldIndex H a' t
  let P:=oldTable H a p t
  let Q:=oldTable H a' q t
  have cp:=actual_charge_sector H b den gr si ti P Q (fun i z=>hp i z.val.1) (fun i w=>hq i w.val.1)
    K ht he hr v
  let src:=fun z:ChargeInner H b den a p t v=>normalizedIdx H b den gr (metricLabel H b den si z.val)
  let dst:=fun w:ChargeInner H b den a' q t v=>normalizedIdx H b den gr (metricLabel H b den ti w.val)
  let pi:=fun (i:I) (z:ChargeInner H b den a p t v)=>p i z.val.1.val.1
  let qi:=fun (i:I) (w:ChargeInner H b den a' q t v)=>q i w.val.1.val.1
  let e:=chargeEquiv H b den a p t v
  let f:=chargeEquiv H b den a' q t v
  have res:=Graded.rawCP_reindex (chargedFlags H b den) src dst pi qi cp e f
  have l:(fun z=>src (e z))=fun z:ChargeOuter H b den a p t v=>z.val.2:=funext (lower_metric_flag H b den a p t v)
  have m:(fun w=>dst (f w))=fun w:ChargeOuter H b den a' q t v=>w.val.2:=funext (lower_metric_flag H b den a' q t v)
  rw [l,m] at res
  exact res

variable [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}
abbrev augmentedPhysical (a:X→G) (p:Table I X) (row:Option J→I) (ap:I) (u:J→ℝ) :=
  chargedPhysical (prefixPhysical a p row ap u) p (row none) (fun j=>row (some j))

set_option maxHeartbeats 1200000 in
/-- Every augmented degree which lies over an originally valid physical comparison
and above its last nonzero signed anchor atom has an actual raw CP/TNI converter
on all its Cartesian incidences. All original spectator equations are retained.
The same precomputed finite normalized flags serve every such degree. -/
theorem PrefixChoice.augmented_sector [DecidableEq (J→ℝ)] (S:PrefixChoice H row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdim:∀c,H.dim c≤d)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G)
    (t:G) (hc:Graded.quantumSector p q a b H t) (h:ℝ) (hv:Induction.heightBelow (S.logDelta p q a b t) h)
    (η:J→ℝ) : Graded.quantumSector p q (augmentedPhysical a p row ap u) (augmentedPhysical b q row ap u)
      S.augFlags ((t,h),η) :=
  charge_sector_of_tied S.prefixGraded (row none) (fun j=>row (some j)) (prefixPhysical a p row ap u)
    (prefixPhysical b q row ap u) p q hp hq (t,h) (S.tied_height hd hu hs hdim p q hp hq a b t hc h hv) η

theorem PrefixChoice.retained_sector {R:Type} [DecidableEq (J→ℝ)] (S:PrefixChoice H row ap d u)
    (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1) (hdim:∀c,H.dim c≤d)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G) (indices:R→I)
    (t:G) (hc:Graded.quantumSector p q a b H t) (h:ℝ) (hv:Induction.heightBelow (S.logDelta p q a b t) h)
    (η:J→ℝ) : Graded.quantumSector (p ∘ indices) (q ∘ indices) (augmentedPhysical a p row ap u)
      (augmentedPhysical b q row ap u) (S.augFlags.pullRows indices) ((t,h),η) :=
  Graded.quantum_restrict_rows _ _ _ _ _ _ indices (S.augmented_sector hd hu hs hdim p q hp hq a b t hc h hv η)

end Release007.Harmonic
