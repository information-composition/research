import Release007.HarmonicGluingFactor
import Release007.HarmonicGluingMix
import Release007.HarmonicRawTelescope
import Release007.InductionPositiveComplete
/-! # The one scalar finite-table gluing certificate suffices for both headline statements
The hypotheses on a residual below are concrete mass, moment, entropy and tropical
inequalities, never a statement that a desired catalyst or converter exists. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
variable {I X Y:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y]
/-- Includes an actually empty target residual, a raw all-strict loss, or a raw balanced residual. -/
def ResidualCertificate (p:Table I X) (q:Table I Y):Prop:=
  IsEmpty Y ∨ (Nonempty X ∧ Nonempty Y ∧
    (((∀i,mass q i<mass p i) ∧ ExteriorMoments p q ∧ Tropical p q) ∨
     ((∀i,mass p i=mass q i) ∧ Tests p q)))

theorem feasible_to_faithful (p:Table I X) (q:Table I Y) (hp:Positive p) (h:Feasible p q):
    FaithfulReplacement p q:=by
  classical
  let U:Table I Unit:=fun _ _=>1
  obtain ⟨K,hK,hE⟩:=h.carry U
  apply recode p q U K (fun _ _=>zero_lt_one) (fun _=>by simp [U]) hK hE
  intro e
  let i:=Classical.choice ‹Nonempty I›
  apply stochastic_of_mass_eq hK hE i (fun z=>mul_pos (hp _ _) zero_lt_one)
  change mass (product p U) i=mass (product q U) i
  rw [mass_product,mass_product,e i]

theorem residual_to_faithful (ffht:NormalizedComparison I) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (h:ResidualCertificate p q):FaithfulReplacement p q:=by
  rcases h with he|⟨nx,ny,h|h⟩
  · letI:=he
    exact feasible_to_faithful p q hp ⟨fun _ _=>0,⟨fun _ _=>le_rfl,fun _=>by simp⟩,fun _ y=>isEmptyElim y⟩
  · exact raw_of_normalized ffht p q hp hq h.1 h.2.1 h.2.2
  · exact equal_of_normalized ffht p q hp hq h.1 h.2
end Release007.StrictRaw

namespace Release007.Graded
open StrictRaw
open RawFlagTable
def FiniteResidualGate (I:Type) [Fintype I] [DecidableEq I] : Prop:=
  ∀{X Y G:Type} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
  (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G),
  Positive p→Positive q→(∀t∈V,Nonempty (Occ b H.grade t))→
  (∀t∈V,quantumSector p q a b H t ∧ (AllDeficit p q a b H t ∨
     (TightSector p q a b H t ∧ ∀i j:I,i≠j→StrictPair p q a b H i j t)))→
  (∀β∈exterior I, ∃L:RawFlagTable I (Fin H.count),
    ∀t∈V,∃k:SectorPeel p q a b (flagGrades H.grade L.label) (flagRows L.row) t,k.Strict (coords β))→
  ∃R:RawFlagTable I (Fin H.count),(∀c i,∑v,R.row c i v=traceTable H i c) ∧
    ∀t∈V,∃D:SectorPeel p q a b (flagGrades H.grade R.label) (flagRows R.row) t,
      ResidualCertificate D.leftoverSource D.leftoverTarget

theorem strict_of_residual_gate {I:Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ffht:NormalizedComparison I) (gl:FiniteResidualGate I):StrictGluing I:=by
  classical
  intro X Y G fx fy ag dg p q a b H V hp hq hocc hquant hdir
  obtain ⟨R,hR,hD⟩:=gl p q a b H V hp hq hocc hquant hdir
  obtain ⟨W,hW,hK⟩:=R.actual_common_on_flags p q a b H.grade V (by
    intro t ht
    obtain ⟨D,cert⟩:=hD t ht
    have sp:Positive (R.sector p a H.grade t):=fun i z=>mul_pos (hp _ _) (R.pos _ _ _)
    have sq:Positive (R.sector q b H.grade t):=fun i z=>mul_pos (hq _ _) (R.pos _ _ _)
    exact D.restore_witness sp (residual_to_faithful ffht _ _ (D.leftover_source_pos sp) (D.leftover_target_pos sq) cert))
  exact ⟨W,fun c i=>(hW c i).trans (hR c i),hK⟩

/-- No §3 interpolation hypothesis. All flag, grade, induction, raw lifting, telescope, singular
face and operational finite-catalyst assembly steps are theorems; just the two displayed, separate
mathematical propositions remain premised: normalized FFHT large-sample theorem and residual tests. -/
theorem both_of_classical_tests (ffht:∀n,1<n→LargeSampleComparison (Fin n)) (gl:∀n,1<n→FiniteResidualGate (Fin n)):
    Theorem1Statement ∧ Theorem2Statement:=by
  apply both_of_strict
  intro n hn
  haveI:NeZero n:=⟨by omega⟩
  intro X Y G fx fy ag dg
  exact @strict_of_residual_gate (Fin n) _ _ _ (normalized_of_large_sample (I:=Fin n) (ffht n hn)) (gl n hn) X Y G fx fy ag dg

end Release007.Graded
#print axioms Release007.Graded.both_of_classical_tests

