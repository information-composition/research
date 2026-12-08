import Release007.HarmonicGluingSelection
import Release007.AnalyticCentralSector
/-! # Actual perturbed sector profile and its exact intercepted masses
Choosing the one-column physical carrier at the reserved mass makes the target
Bernstein ratio M / geometric(trace) *independent of ε and the atlas scale*. -/
noncomputable section
open scoped BigOperators Topology
namespace Release007.Graded
open StrictRaw Harmonic RawFlagTable
variable {I C X Y G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

theorem gradeMoment_smooth (p:Table I X) (a:X→G) (u:G) :ContDiff ℝ 1 (gradeMoment p a u):=by
  unfold gradeMoment
  apply ContDiff.sum
  intro x _
  by_cases hx:a x=u
  · simp only [hx,if_true];unfold score;fun_prop
  · simp only [hx,if_false];exact contDiff_const

theorem trueCenter_grades (p:Table I X) (a:X→G) (H:Flags I G) (t:G) (α:I→ℝ):
    trueCenter p a H t α=∑c,gradeMoment p a (t-H.grade c) α*Analytic.Center.moment (fun i=>H.block i c) α:=by
  change (∑z:Occ a H.grade t,Real.exp (score α p z.val.1)*Analytic.Center.moment (fun i=>H.block i z.val.2) α)=_
  rw [occ_sum_flag (V:=fun (x:X) (c:Fin H.count)=>Real.exp (score α p x)*Analytic.Center.moment (fun i=>H.block i c) α)]
  apply Finset.sum_congr rfl;intro c _
  unfold gradeMoment;rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro x _
  by_cases hh:a x=t-H.grade c <;> simp only [hh,if_true,if_false,zero_mul]

def idealRatio (h:Table I C) (M:C→(I→ℝ)→ℝ) (c:C) (α:I→ℝ):ℝ:=M c α/Real.exp (score α h c)
theorem score_vertex (m:Table I C) (i:I) (c:C):score (Analytic.vertex i) m c=Real.log (m i c):=by
  simp [score,Analytic.vertex,ite_mul]
def identityBank (I C:Type):SampleBank I C where
  F:=Unit
  den _ _:=1
  positive _ _:=zero_lt_one
  sample _ _:=1
  sample_pos _ _:=zero_lt_one

theorem unit_ratio_vertex (p:SampleBank I C) (i:I) (c:C):p.ratio c (Analytic.vertex i)=1:=by
  rw [SampleBank.ratio,Analytic.moment_vertex _ (p.numerators.pos c),Analytic.moment_vertex _ p.positive]
  change mass ((RawFlagTable.calibrate p.den p.positive p.sample p.sample_pos).row c) i/mass p.den i=1
  have pn:0<mass p.den i:=Analytic.mass_pos p.den p.positive i
  rw [calibrate_mass,div_self pn.ne']

namespace RareAtlas
open Filter
variable [Nonempty I]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
def formal (L ε:ℝ) (M:Fin H.count→(I→ℝ)→ℝ) (z:RareAtlas.Z (V:=V)) (α:I→ℝ):ℝ:=
   (∑c,(gradeMoment p a (z.1-H.grade c) α-gradeMoment q b (z.1-H.grade c) α)*
       (Real.exp (score α (R.reserve L ε) c)*idealRatio (traceTable H) M c α))+ε*R.rareGap L z α
def centerProfile (H:Flags I G) (c:Fin H.count) (α:I→ℝ):ℝ:=Analytic.Center.moment (fun i=>H.block i c) α
def centerFormal (L:ℝ) (z:RareAtlas.Z (V:=V)) (u:ℝ×(I→ℝ)):ℝ:=R.formal L u.1 (centerProfile H) z u.2

theorem formal_zero (L:ℝ) (M:Fin H.count→(I→ℝ)→ℝ) (z:RareAtlas.Z (V:=V)) (α:I→ℝ):
    R.formal L 0 M z α=∑c,(gradeMoment p a (z.1-H.grade c) α-gradeMoment q b (z.1-H.grade c) α)*M c α:=by
  simp only [formal,R.reserve_at_zero,idealRatio,zero_mul,add_zero]
  apply Finset.sum_congr rfl;intro c _
  field_simp [(Real.exp_pos _).ne']
theorem center_zero (L:ℝ) (z:RareAtlas.Z (V:=V)) (α:I→ℝ):
    R.centerFormal L z (0,α) = trueCenter p a H z.1 α-trueCenter q b H z.1 α:=by
  rw [centerFormal,R.formal_zero,trueCenter_grades,trueCenter_grades,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun c _=>sub_mul ..)

theorem center_vertex_profile (c:Fin H.count) (i:I):centerProfile H c (Analytic.vertex i)=traceTable H i c:=by
  have he:Analytic.vertex i=Pi.single i (1:ℝ):=by
    funext j;by_cases hj:j=i
    · subst j;simp [Analytic.vertex]
    · simp [Analytic.vertex,hj,Pi.single_eq_of_ne hj]
  rw [centerProfile,Analytic.Center.moment,he,Analytic.Center.optimizer_at_vertex _ (fun i=>H.faithful i c)]
  rfl

theorem formal_vertex (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (M:Fin H.count→(I→ℝ)→ℝ)
    (hM:∀c i,M c (Analytic.vertex i)=traceTable H i c) (z:RareAtlas.Z (V:=V))
    (co:∀j,(R.k j z).Conserves) (hp:Positive p) (hq:Positive q) (i:I):
    R.formal L ε M z (Analytic.vertex i)=occMass p a H i z.1-occMass q b H i z.1:=by
  let Z:=identityBank I (Fin H.count)
  let D:=R.actualPeel L ε he hr Z z
  have wh(c):idealRatio (traceTable H) M c (Analytic.vertex i)=1:=by
    rw [idealRatio,hM,score_vertex,Real.exp_log (traceTable_pos H i c),div_self (traceTable_pos H i c).ne']
  have eq:R.formal L ε M z (Analytic.vertex i)=R.effectiveProfile L ε Z z (Analytic.vertex i):=by
    simp only [formal,effectiveProfile,wh,unit_ratio_vertex]
  rw [eq,←R.assembled_effective L ε he hr Z z hp hq _ (Analytic.vertex_sum i)]
  have sp:=D.leftover_source_pos ((R.assembled L ε he hr Z).sector_positive _ _ _ _ hp)
  have sq:=D.leftover_target_pos ((R.assembled L ε he hr Z).sector_positive _ _ _ _ hq)
  change (Analytic.moment D.leftoverSource _-Analytic.moment D.leftoverTarget _)/Analytic.moment Z.common _=_
  have cf:Positive Z.common:=common_pos Z.den Z.positive
  have cn:Normalized Z.common:=common_norm Z.den Z.positive
  rw [Analytic.moment_vertex _ sp,Analytic.moment_vertex _ sq,Analytic.moment_vertex _ cf,cn i,div_one]
  exact R.assembled_gap L ε he hr Z z co i

end RareAtlas
end Release007.Graded
#print axioms Release007.Graded.RareAtlas.formal_vertex



