import Release007.HarmonicGluingCalibrated
import Release007.HarmonicGluingEdges
/-! # The eventual scalar expression required from compact Bernstein approximation
One bank has COMMON ordinary letters and positive raw denominator, but its samples
may be independent at each original flag. No matrix/comparison properties are built in. -/
noncomputable section
open scoped BigOperators Topology
namespace Release007.Graded
open StrictRaw Harmonic
structure SampleBank (I C:Type) where
  F:Type
  [finite:Fintype F]
  [inhabited:Nonempty F]
  [decEq:DecidableEq F]
  den:Table I F
  positive:Positive den
  sample:C→F→ℝ
  sample_pos:∀c f,0<sample c f
attribute [instance] SampleBank.finite SampleBank.inhabited SampleBank.decEq
namespace SampleBank
open RawFlagTable
variable {I C:Type} [Fintype I] [DecidableEq I] [Fintype C]
def numerators (Z:SampleBank I C):RawFlagTable I C:=calibrate Z.den Z.positive Z.sample Z.sample_pos
def common (Z:SampleBank I C):Table I Z.F:=commonSpectator Z.den
def bias (Z:SampleBank I C):C→I→ℝ:=tilt Z.den Z.sample
def small (Z:SampleBank I C):Prop:=∀c i,|Z.bias c i|≤1
def ratio (Z:SampleBank I C) (c:C) (α:I→ℝ):ℝ:=Analytic.moment (Z.numerators.row c) α/Analytic.moment Z.den α
end SampleBank

namespace RareAtlas
open RawFlagTable Filter
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
def nearBudget (L ε:ℝ):Prop:=∀c i,|Real.log (R.reserve L ε i c/traceTable H i c)|≤1
theorem nearBudget_at_zero (L:ℝ):∀ᶠ ε:ℝ in 𝓝 0,R.nearBudget L ε:=by
  change ∀ᶠ ε:ℝ in 𝓝 0,∀c i,|Real.log (R.reserve L ε i c/traceTable H i c)|≤1
  refine Filter.eventually_all.2 fun c=>Filter.eventually_all.2 fun i=>?_
  have hp:=traceTable_pos H i c
  have he:R.reserve L 0 i c/traceTable H i c=1:=by rw [R.reserve_at_zero,div_self hp.ne']
  have h:ContinuousAt (fun ε:ℝ=>|Real.log (R.reserve L ε i c/traceTable H i c)|) 0:=by
    apply ContinuousAt.abs
    exact ((R.reserve_continuous L i c).continuousAt.div_const _).log (he ▸ one_ne_zero)
  have hb:|Real.log (R.reserve L 0 i c/traceTable H i c)|<1:=by simp [he]
  exact (h.eventually_lt_const hb).mono (fun _ h=>h.le)

def effectiveProfile (L ε:ℝ) (Z:SampleBank I (Fin H.count)) (z:RareAtlas.Z (V:=V)) (α:I→ℝ):ℝ:=
   (∑c,(gradeMoment p a (z.1-H.grade c) α-gradeMoment q b (z.1-H.grade c) α)*
      (Real.exp (score α (R.reserve L ε) c)*Z.ratio c α))+ε*R.rareGap L z α

def bulk (L ε:ℝ) (reservePos:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count)):RawFlagTable I (Fin H.count):=
  correctedBulk (single _ reservePos) Z.numerators Z.den Z.positive
def assembled (L ε:ℝ) (he:0<ε) (reservePos:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count)):RawFlagTable I (Fin H.count):=
  bulkRare (R.bulk L ε reservePos Z) R.table (R.rareRates L ε) Z.common (R.rareRates_pos L he) (common_pos Z.den Z.positive)
def actualPeel (L ε:ℝ) (he:0<ε) (reservePos:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count))
    (z:RareAtlas.Z (V:=V)):SectorPeel p q a b (flagGrades H.grade (R.assembled L ε he reservePos Z).label) (flagRows (R.assembled L ε he reservePos Z).row) z.1:=
  bulkRarePeel (R.bulk L ε reservePos Z) R.table (R.rareRates L ε) Z.common (R.rareRates_pos L he) (common_pos Z.den Z.positive)
    H.grade p q a b z.1 (fun m=>R.k m z)

theorem assembled_mass (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count)):
    ∀c i,mass ((R.assembled L ε he hr Z).row c) i=traceTable H i c:=by
  apply bulkRare_exact _ _ _ _ _ _ (common_norm Z.den Z.positive)
  intro c i
  unfold bulk SampleBank.numerators
  rw [correctedBulk_mass _ _ _ _ (calibrate_mass Z.den Z.positive Z.sample Z.sample_pos),single_mass];rfl
theorem assembled_gap (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count)) (z:RareAtlas.Z (V:=V))
    (hD:∀m,(R.k m z).Conserves) (i:I):
    mass (R.actualPeel L ε he hr Z z).leftoverSource i-mass (R.actualPeel L ε he hr Z z).leftoverTarget i=
     occMass p a H i z.1-occMass q b H i z.1:=by
  refine (bulkRare_residual_exact_mass _ _ _ _ _ _ _ _ _ _ _ _ _ hD i).trans ?_
  show mass ((R.assembled L ε he hr Z).sector p a H.grade z.1) i-mass ((R.assembled L ε he hr Z).sector q b H.grade z.1) i=_
  rw [sector_mass_from_flag H _ p a _ (R.assembled_mass L ε he hr Z),sector_mass_from_flag H _ q b _ (R.assembled_mass L ε he hr Z)]
theorem assembled_effective (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count)) (z:RareAtlas.Z (V:=V))
    (hp:Positive p) (hq:Positive q) (α:I→ℝ) (hα:∑i,α i=1):
    effective (R.actualPeel L ε he hr Z z).leftoverSource (R.actualPeel L ε he hr Z z).leftoverTarget Z.common α
     =R.effectiveProfile L ε Z z α:=by
  refine (actual_ratio (single _ hr) R.table (R.rareRates L ε) (R.rareRates_pos L he) H.grade p q a b z.1
      (fun j=>R.k j z) Z.numerators Z.den Z.positive hp hq α).trans ?_
  unfold bulkSignal effectiveProfile
  rw [R.scaled_gap L he z hp hq α hα]
  simp only [single_moment,SampleBank.ratio]

/-- Any positive large separation as delivered by the actual atlas proves the tropical
test for the completed table, with all cutoffs and all finite Bernstein samples independent. -/
theorem assembled_tropical (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count)) (z:RareAtlas.Z (V:=V))
    (hp:Positive p) (hq:Positive q) (hn:R.nearBudget L ε) (hz:Z.small)
    (margin:∀D:ExteriorData I,∃u:R.allSrc z,bulkBudget q (traceTable H)<score (dir D) (R.shiftedSource L z) u ∧
         ∀y:R.allTgt z,score (dir D) (R.shiftedTarget L z) y<score (dir D) (R.shiftedSource L z) u):
    Tropical (R.actualPeel L ε he hr Z z).leftoverSource (R.actualPeel L ε he hr Z z).leftoverTarget:=by
  intro β hβ
  obtain ⟨D,rfl⟩:=(mem_dir_iff β).mp hβ
  apply real_tropical (R.bulk L ε hr Z) R.table (R.rareRates L ε) Z.common (R.rareRates_pos L he) (common_pos Z.den Z.positive)
    H.grade p q a b z.1 (fun m=>R.k m z) hp hq (dir D) (bulkBudget q (traceTable H))
  · exact true_bulk_bound q hq b H.grade _ _ _ (traceTable_pos H) hr Z.den Z.positive Z.sample Z.sample_pos hn hz D
  · obtain ⟨⟨j,u⟩,hb,haa⟩:=margin D
    have source(m:R.J)(u:R.Src m z):score (dir D) (R.rareRates L ε) m+score (dir D) (R.k m z).leftoverSource u=
        score (dir D) (R.shiftedSource L z) ⟨m,u⟩:=by
      rw [R.rareRates_log L he,dir_sum,zero_mul,zero_add]
      exact (score_slice (fun j=>R.srcRows j z) (fun i m=>R.rate L m i) (fun _ _=>Real.exp_pos _) (fun j=>R.src_pos hp j z) (dir D) ⟨m,u⟩).symm
    have target(m:R.J)(y:R.Tgt m z):score (dir D) (R.rareRates L ε) m+score (dir D) (R.k m z).leftoverTarget y=
        score (dir D) (R.shiftedTarget L z) ⟨m,y⟩:=by
      rw [R.rareRates_log L he,dir_sum,zero_mul,zero_add]
      exact (score_slice (fun j=>R.tgtRows j z) (fun i m=>R.rate L m i) (fun _ _=>Real.exp_pos _) (fun j=>R.tgt_pos hq j z) (dir D) ⟨m,y⟩).symm
    exact ⟨j,u,by rw [source];exact hb,fun m y=>by rw [source,target];exact haa ⟨m,y⟩⟩

end RareAtlas
end Release007.Graded
#print axioms Release007.Graded.RareAtlas.assembled_effective
#print axioms Release007.Graded.RareAtlas.assembled_tropical

