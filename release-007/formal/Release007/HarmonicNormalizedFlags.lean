import Release007.HarmonicPoolCharges
import Release007.InductionGradeOne
/-! # Actual normalized graded flags from every multiplicity label in every prefix -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic

def finCoordinates {F:Type*} [Fintype F] (A:Operator F) : Operator (Fin (Fintype.card F)) :=
  A.submatrix (Fintype.equivFin F).symm (Fintype.equivFin F).symm

lemma finCoordinates_pd {F:Type*} [Fintype F] (A:Operator F) (h:A.PosDef) : (finCoordinates A).PosDef := by
  classical
  let e := (Fintype.equivFin F).symm
  change (A.submatrix e e).PosDef
  apply (h.posSemidef.submatrix e).posDef_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det A).mp h.isUnit

lemma finCoordinates_trace {F:Type*} [Fintype F] (A:Operator F) : (finCoordinates A).trace=A.trace :=
  Equiv.sum_comp (Fintype.equivFin F).symm (fun x => A x x)

/-- Choose all actual local types and all factor labels above one prefix. -/
abbrev PrefixPool.Flag {J C:Type} (P:PrefixPool J C) := (c:C) × (t:P.LocalTag c) × Fin (P.factorDim t.val)
noncomputable instance flagFintype {J C:Type} [Fintype C] (P:PrefixPool J C) : Fintype P.Flag :=
  inferInstanceAs (Fintype ((c:C) × (t:P.LocalTag c) × Fin (P.factorDim t.val)))

lemma PrefixPool.flag_nonempty {J C:Type} [Nonempty C] (P:PrefixPool J C) : Nonempty P.Flag := by
  classical
  let c:C := Classical.arbitrary C
  have hi : Nonempty (P.cover c).idx := by
    by_contra hn
    haveI : IsEmpty (P.cover c).idx := not_nonempty_iff.mp hn
    let i : Fin (P.dim c) := ⟨0,P.positive c⟩
    have hz := congrFun (congrFun (P.cover c).resolve i) i
    simpa using hz
  obtain ⟨a⟩ := hi
  let t : P.LocalTag c := ⟨P.atomTag c a,⟨a,rfl⟩⟩
  exact ⟨⟨c,t,⟨0,P.family.positive t.val.1.out⟩⟩⟩

variable {I J G A : Type}

/-- All indices below come from the same actual normalized experiment. -/
abbrev metricPool (H:Graded.Flags I G) (b:I) (den:J→I) := poolOfFlags H b den
abbrev MetricFlag (H:Graded.Flags I G) (b:I) (den:J→I) := (metricPool H b den).Flag

def flagState (H:Graded.Flags I G) (b:I) (den:J→I) (z:MetricFlag H b den) (i:I) :=
  metricState (H.block b z.1) ((metricPool H b den).sliceFrame z.1 z.2.1 z.2.2) (H.block i z.1)

lemma flagState_pd (H:Graded.Flags I G) (b:I) (den:J→I) (z:MetricFlag H b den) (i:I) :
    (flagState H b den z i).PosDef :=
  metricState_pd _ (H.faithful _ _) _ ((metricPool H b den).slice_iso _ _ _) _ (H.faithful _ _)

def rowBudget (H:Graded.Flags I G) (b:I) (den:J→I) (i:I) :=
  ∑z:MetricFlag H b den,(flagState H b den z i).trace.re

theorem rowBudget_pos (H:Graded.Flags I G) (b:I) (den:J→I) (i:I) : 0<rowBudget H b den i := by
  haveI : Nonempty I := ⟨b⟩
  haveI : Nonempty (Fin H.count) := ⟨⟨0,Graded.flags_count_pos H⟩⟩
  haveI : Nonempty (MetricFlag H b den) := (metricPool H b den).flag_nonempty
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro z _
  haveI := multiplicity_nonempty (metricPool H b den) z.1 z.2.1
  exact (Complex.pos_iff.mp (flagState_pd H b den z i).trace_pos).1

/-- By the exact anchor completeness of every prefix, the anchor's
normalizer is exactly one, not merely an unknown positive constant. -/
theorem anchorBudget_one (H:Graded.Flags I G) (b:I) (den:J→I) : rowBudget H b den b=1 := by
  unfold rowBudget
  rw [← H.normalized b]
  simp only [MetricFlag,PrefixPool.Flag,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  have h := congrArg Complex.re ((metricPool H b den).anchor_complete c (H.block b c) (H.faithful b c))
  simpa only [flagState,Complex.re_sum] using h

/-- A genuine Graded.Flags with the exact finite trace normalization required
by the lower-state induction. All finite physical or augmented grades may
be installed; no grade commensurability or fidelity is assumed. -/
def normalizedFlags (H:Graded.Flags I G) (b:I) (den:J→I) (gr : MetricFlag H b den→A) : Graded.Flags I A where
  count := Fintype.card (MetricFlag H b den)
  dim k := Fintype.card ((metricPool H b den).Multiplicity
    ((Fintype.equivFin (MetricFlag H b den)).symm k).1 ((Fintype.equivFin (MetricFlag H b den)).symm k).2.1)
  dim_pos k := by
    let z := (Fintype.equivFin (MetricFlag H b den)).symm k
    haveI := multiplicity_nonempty (metricPool H b den) z.1 z.2.1
    exact Fintype.card_pos
  grade k := gr ((Fintype.equivFin (MetricFlag H b den)).symm k)
  block i k := ((rowBudget H b den i)⁻¹:ℂ) • finCoordinates (flagState H b den ((Fintype.equivFin _).symm k) i)
  faithful i k := (finCoordinates_pd _ (flagState_pd H b den _ i)).smul (by
    simpa only [←Complex.ofReal_inv,Complex.zero_lt_real] using inv_pos.mpr (rowBudget_pos H b den i))
  normalized i := by
    let e := (Fintype.equivFin (MetricFlag H b den)).symm
    let u := fun z : MetricFlag H b den => (flagState H b den z i).trace.re
    calc
      _ = ∑k,(rowBudget H b den i)⁻¹*u (e k) := by
        simp only [e,u,Matrix.trace_smul,smul_eq_mul,←Complex.ofReal_inv,Complex.mul_re,
          Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,finCoordinates_trace]
      _ = (rowBudget H b den i)⁻¹*rowBudget H b den i := by rw [←Finset.mul_sum,e.sum_comp];rfl
      _ = 1 := inv_mul_cancel₀ (rowBudget_pos H b den i).ne'

end Release007.Harmonic
