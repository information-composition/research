import Release007.HarmonicAnchorProjection
import Release007.HarmonicGradeRestriction
import Release007.HarmonicConservedGrades
/-! # Exact normalized raw/finite interfaces for recursive application to real grade groups -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G A X Y N:Type} [Fintype X] [Fintype Y] [Fintype N]

abbrev MetricCoord (H:Graded.Flags I G) (b:I) (den:J→I) (z:MetricFlag H b den) :=
  (poolOfFlags H b den).Multiplicity z.1 z.2.1
def normalizedIdx (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A) (z:MetricFlag H b den) :
    Fin (normalizedFlags H b den gr).count := Fintype.equivFin _ z

lemma normalizedCoord_exists (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (k:Fin (normalizedFlags H b den gr).count) (z:MetricFlag H b den)
    (hz:(Fintype.equivFin (MetricFlag H b den)).symm k=z) :
    ∃e:Fin ((normalizedFlags H b den gr).dim k) ≃ MetricCoord H b den z,
    ∀i,(normalizedFlags H b den gr).block i k=((rowBudget H b den i)⁻¹:ℂ) •
      (flagState H b den z i).submatrix e e := by
  subst z
  exact ⟨(Fintype.equivFin _).symm,fun _=>rfl⟩

def normalizedCoord (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A) (z:MetricFlag H b den) :
    Fin ((normalizedFlags H b den gr).dim (normalizedIdx H b den gr z)) ≃ MetricCoord H b den z :=
  (normalizedCoord_exists H b den gr (normalizedIdx H b den gr z) z ((Fintype.equivFin _).symm_apply_apply z)).choose

theorem normalized_dim (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A) (z:MetricFlag H b den) :
    (normalizedFlags H b den gr).dim (normalizedIdx H b den gr z)=Fintype.card (MetricCoord H b den z) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (normalizedCoord H b den gr z)

/-- In the actual finite ordinal basis the normalized state is exactly the
raw metric state divided by the same strictly positive row budget. -/
theorem normalized_block (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (z:MetricFlag H b den) (i:I) :
    (normalizedFlags H b den gr).block i (normalizedIdx H b den gr z)=
      ((rowBudget H b den i)⁻¹:ℂ) • (flagState H b den z i).submatrix
        (normalizedCoord H b den gr z) (normalizedCoord H b den gr z) :=
  (normalizedCoord_exists H b den gr (normalizedIdx H b den gr z) z ((Fintype.equivFin _).symm_apply_apply z)).choose_spec i

/-- A real HasRawCP witness for the **normalized** metric flags on arbitrary
selected occurrences when the raw operators are given. Actual original
matrices are independently renumbered to Fin on each flag. -/
theorem hasRaw_of_metric {N:ℕ} (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (src:X→MetricFlag H b den) (dst:Y→MetricFlag H b den) (p:Table I X) (q:Table I Y)
    (K:Channel (fun x=>MetricCoord H b den (src x)) (fun y=>MetricCoord H b den (dst y)) (Fin N))
    (hc:Capped K)
    (he:RowEvents (fun i x=>(p i x:ℂ) • flagState H b den (src x) i)
      (fun i y=>(q i y:ℂ) • flagState H b den (dst y) i) K) :
    Graded.HasRawCP (normalizedFlags H b den gr) (normalizedIdx H b den gr ∘ src)
      (normalizedIdx H b den gr ∘ dst) p q := by
  let e:=fun x=>normalizedCoord H b den gr (src x)
  let f:=fun y=>normalizedCoord H b den gr (dst y)
  obtain ⟨hc',he'⟩:=change_channel_coords e f K hc _ _ he
  let L := fun x y n=>(K x y n).submatrix (f y) (e x)
  refine ⟨N,L,hc',?_⟩
  have h:=rows_rescale L _ _ (fun i=>((rowBudget H b den i)⁻¹:ℂ)) he'
  intro i y
  have t:=h i y
  simp only [Graded.HReturn,Function.comp_apply,normalized_block,Matrix.submatrix_smul,
    Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm,e,f] at t ⊢
  exact t

def totalCharge (H:Graded.Flags I G) (b:I) (den:J→I) {X:Type} (src:X→Fin H.count) (p:Table I X)
    (z:localMetricFlags H b den src) : J→ℝ :=
  logRay (poolOfFlags H b den) (src z.1) z.2 (fun j=>p (den j) z.1/p b z.1)

set_option maxHeartbeats 650000 in
/-- Each selected total charge carries an actual normalized finite comparison
on *all* of its rectangular Cartesian incidences above an acquired height. -/
theorem actual_charge_sector {N:ℕ} (H:Graded.Flags I G) (b:I) (den:J→I) (gr:MetricFlag H b den→A)
    (src:X→Fin H.count) (dst:Y→Fin H.count) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (K:Channel (fun x=>Fin (H.dim (src x))) (fun y=>Fin (H.dim (dst y))) (Fin N)) (ht:Capped K)
    (he:RowEvents (fun i x=>(p i x:ℂ) • H.block i (src x)) (fun i y=>(q i y:ℂ) • H.block i (dst y)) K)
    (hphys:∀x y n j,(K x y n)ᴴ*((H.block (den j) (dst y))⁻¹*H.block b (dst y))=
      (physicalRatio p q b den x y j:ℂ) • (((H.block (den j) (src x))⁻¹*H.block b (src x))*(K x y n)ᴴ))
    [DecidableEq (J→ℝ)] (v:J→ℝ) :
    Graded.HasRawCP (normalizedFlags H b den gr)
      (fun z:GradeFiber (totalCharge H b den src p) v=>normalizedIdx H b den gr (metricLabel H b den src z.val))
      (fun w:GradeFiber (totalCharge H b den dst q) v=>normalizedIdx H b den gr (metricLabel H b den dst w.val))
      (fun i z=>p i z.val.1) (fun i w=>q i w.val.1) := by
  let K':=rawRouted H b den src dst K
  let gi:=totalCharge H b den src p
  let go:=totalCharge H b den dst q
  obtain ⟨ht',he'⟩:=physical_refinement H b den src dst p q K ht he
    (physicalRatio p q b den) (physicalRatio_pos p q b den hp hq) hphys
  have hn (z w n) (h:K' z w n≠0) : gi z=go w :=
    actual_log_conservation H b den src dst p q hp hq K hphys z w n h
  let s : GradeFiber gi v → MetricFlag H b den := fun z => metricLabel H b den src z.val
  let t : GradeFiber go v → MetricFlag H b den := fun w => metricLabel H b den dst w.val
  let pp : Table I (GradeFiber gi v) := fun i z => p i z.val.1
  let qq : Table I (GradeFiber go v) := fun i w => q i w.val.1
  let La : Channel (fun z:GradeFiber gi v => MetricCoord H b den (s z))
      (fun w:GradeFiber go v => MetricCoord H b den (t w)) (Fin N) := onGrade K' gi go v
  have ht'' : Capped La := capped_on_grade K' gi go v hn ht'
  let MM := fun (i:I) (z:localMetricFlags H b den src) => (p i z.1:ℂ) • flagState H b den (metricLabel H b den src z) i
  let QQ := fun (i:I) (w:localMetricFlags H b den dst) => (q i w.1:ℂ) • flagState H b den (metricLabel H b den dst w) i
  have broad : RowEvents MM QQ K' := he'
  have localized := rows_on_grade K' gi go v hn MM QQ broad
  have he'' : RowEvents (fun i z => (pp i z:ℂ) • flagState H b den (s z) i)
      (fun i w => (qq i w:ℂ) • flagState H b den (t w) i) La :=
    localized
  exact hasRaw_of_metric H b den gr s t pp qq La ht'' he''

end Release007.Harmonic




