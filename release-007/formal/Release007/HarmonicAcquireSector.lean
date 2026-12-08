import Release007.HarmonicAcquisition
import Release007.HarmonicAnchorProjection
/-! # Acquired levels applied to a genuine selected external sector, in logarithmic grades -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X Y:Type} [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]
  [Fintype X] [Fintype Y] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

def dimensionBudget (H:Graded.Flags I G) := (∑c,H.dim c)+1

theorem dimension_le_budget (H:Graded.Flags I G) (c) : H.dim c≤dimensionBudget H := by
  have h:H.dim c≤∑c,H.dim c:=Finset.single_le_sum (fun c _=>Nat.zero_le (H.dim c)) (Finset.mem_univ c)
  exact h.trans (Nat.le_succ _)

abbrev PrefixChoice.sectorMemory (S:PrefixChoice H row ap d u) (a:X→G) (t:G) :=
  fun z:Graded.Occ a H.grade t=>S.memory z.val.2
abbrev sectorP (H:Graded.Flags I G) (p:Table I X) (a:X→G) (t:G) :=
  fun (i:I) (z:Graded.Occ a H.grade t)=>p i z.val.1

/-- The height measure is a signed measure formed from original occurrences,
not a comparison-dependent choice of flags. -/
def PrefixChoice.logDelta (S:PrefixChoice H row ap d u) (p:Table I X) (q:Table I Y)
    (a:X→G) (b:Y→G) (t:G) (v:ℝ) :=
  anchorDelta (S.sectorMemory a t) (S.sectorMemory b t) (sectorP H p a t) (sectorP H q b t) (Real.exp v)

lemma heightBelow_exp {μ:ℝ→ℝ} {v:ℝ} (h:Induction.heightBelow (fun w=>μ (Real.exp w)) v) :
    Induction.heightBelow μ (Real.exp v) := by
  intro z hz
  have hp:=lt_trans (Real.exp_pos v) hz
  have hlog:v<Real.log z:=(Real.lt_log_iff_exp_lt hp).mpr hz
  simpa only [Real.exp_log hp] using h _ hlog

set_option maxHeartbeats 800000 in
/-- Apply the actual coupled-acquisition theorem to the raw channel on an
external selected grade, without any hypothesis about other old grades. -/
theorem PrefixChoice.acquire_sector (S:PrefixChoice H row ap d u) (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (hdim:∀c,H.dim c≤d) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (t:G) (hc:Graded.quantumSector p q a b H t)
    (v:ℝ) (hv:Induction.heightBelow (S.logDelta p q a b t) v) :
    ∃r:ℕ,LevelRealized (S.sectorMemory a t) (S.sectorMemory b t) (sectorP H p a t) (sectorP H q b t) (Real.exp v) (Fin r) := by
  obtain ⟨r,K,ht,he⟩:=hc
  have hh:RowEvents (weightedRows (S.sectorMemory a t) (sectorP H p a t))
      (weightedRows (S.sectorMemory b t) (sectorP H q b t)) K := by
    intro i y
    simpa only [weightedRows,PrefixChoice.sectorMemory,PrefixChoice.memory,sectorP,
      Matrix.mul_smul,Matrix.smul_mul] using he i y
  have ht' : Capped (D:=fun z:Graded.Occ a H.grade t=>Fin (H.dim z.val.2)) (E:=fun w:Graded.Occ b H.grade t=>Fin (H.dim w.val.2)) K := ht
  exact ⟨r,acquire_all_heights hd hu hs (S.sectorMemory a t) (S.sectorMemory b t) (sectorP H p a t) (sectorP H q b t) (fun i z=>hp i z.val.1) (fun i w=>hq i w.val.1)
    (fun z=>hdim z.val.2) (fun w=>hdim w.val.2) K ht' hh (Real.exp v) (heightBelow_exp (μ:=anchorDelta (S.sectorMemory a t) (S.sectorMemory b t) (sectorP H p a t) (sectorP H q b t)) hv)⟩

end Release007.Harmonic
