import Release007.HarmonicGluingBank
import Release007.AnalyticNormalization
/-! # A purely scalar approximation problem produces the actual two theorems
The only project-specific statement now requested is the sign of ONE scalar
function built from our pre-existing quantum §§4.1, Sobolev/Bernstein profiles,
the chosen finite rare atlas, and one set of positive samples. There are no
channels, entropy tests, tropical tests, physical sector maps, or unknown
final helper reductions in its conclusion. -/
noncomputable section
open scoped BigOperators Topology
namespace Release007.StrictRaw
open Harmonic
variable {I X Y F:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [Fintype F] [Nonempty F]
theorem sum_edge (i j:I) (s:ℝ):∑a,edge i j s a=1:=by simp only [edge,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,Analytic.vertex_sum,sub_self,mul_zero,add_zero]
theorem certificate_on_plane (p:Table I X) (q:Table I Y) (F₀:Table I F)
    (hp:Positive p) (hq:Positive q) (hf:Positive F₀) (nf:Normalized F₀)
    (Φ:(I→ℝ)→ℝ) (eq:∀α,(∑i,α i)=1→effective p q F₀ α=Φ α)
    (he:∀D:ExteriorData I,∀s>0,0<Φ (ray D s)) (ht:Tropical p q)
    (caseH:(∀i,mass q i<mass p i) ∨
      ((∀i,mass p i=mass q i) ∧ (∀α,Central α→Φ α<0) ∧
        ∀i j:I,i≠j→deriv (fun s:ℝ=>Φ (edge i j s)) 0<0)) : ResidualCertificate p q:=by
  classical
  let Ψ(α:I→ℝ):ℝ:=if (∑i,α i)=1 then Φ α else effective p q F₀ α
  apply certificate_of_effective p q F₀ hp hq hf nf Ψ _ _ ht
  · rcases caseH with hd|⟨hm,hc,hk⟩
    · exact Or.inl hd
    · refine Or.inr ⟨hm,fun α hα=>by simpa only [Ψ,if_pos hα.1.2] using hc α hα,?_⟩
      intro i j hij;simpa only [Ψ,if_pos (sum_edge i j _)] using hk i j hij
  · intro α;unfold Ψ;split_ifs with hh
    · exact eq α hh
    · rfl
  · intro D s hs;simpa only [Ψ,if_pos (ray_sum D s)] using he D s hs
end Release007.StrictRaw

namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
def SignalSigns (L ε:ℝ) (Z:SampleBank I (Fin H.count)):Prop:=
  ∀z:RareAtlas.Z (V:=V),
    (∀D:ExteriorData I,∀s>0,0<R.effectiveProfile L ε Z z (ray D s)) ∧
    (TightSector p q a b H z.1→
      (∀α,Central α→R.effectiveProfile L ε Z z α<0) ∧
      ∀i j:I,i≠j→deriv (fun s:ℝ=>R.effectiveProfile L ε Z z (edge i j s)) 0<0)
theorem certificate_of_signs (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count))
    (hp:Positive p) (hq:Positive q) (hn:R.nearBudget L ε) (hz:Z.small) (co:∀j z,(R.k j z).Conserves)
    (margin:∀(D:ExteriorData I) (z:RareAtlas.Z (V:=V)),∃u:R.allSrc z,bulkBudget q (traceTable H)<score (dir D) (R.shiftedSource L z) u ∧
         ∀y:R.allTgt z,score (dir D) (R.shiftedTarget L z) y<score (dir D) (R.shiftedSource L z) u)
    (massCase:∀z:RareAtlas.Z (V:=V),AllDeficit p q a b H z.1 ∨ TightSector p q a b H z.1)
    (hs:R.SignalSigns L ε Z) (z:RareAtlas.Z (V:=V)):
    let k:=R.actualPeel L ε he hr Z z
    ResidualCertificate k.leftoverSource k.leftoverTarget:=by
  intro k
  have ss:=hs z
  apply certificate_on_plane _ _ Z.common (k.leftover_source_pos ((R.assembled L ε he hr Z).sector_positive _ _ _ _ hp))
    (k.leftover_target_pos ((R.assembled L ε he hr Z).sector_positive _ _ _ _ hq)) (common_pos Z.den Z.positive)
    (common_norm Z.den Z.positive) (R.effectiveProfile L ε Z z) (R.assembled_effective L ε he hr Z z hp hq) ss.1
    (R.assembled_tropical L ε he hr Z z hp hq hn hz (fun D=>margin D z))
  rcases massCase z with hd|hm
  · exact Or.inl (fun i=>by have s:=R.assembled_gap L ε he hr Z z (fun j=>co j z) i;change mass k.leftoverSource i-mass k.leftoverTarget i=_ at s;linarith [hd i])
  · exact Or.inr ⟨fun i=>by have s:=R.assembled_gap L ε he hr Z z (fun j=>co j z) i;change mass k.leftoverSource i-mass k.leftoverTarget i=_ at s;linarith [hm i],ss.2 hm⟩

end Release007.Graded.RareAtlas

namespace Release007.Graded
open StrictRaw Harmonic RawFlagTable
/-- The independent analytic lane must produce only finite **positive sample values**
on a common positive denominator, with stated numerical tilt and scalar sign margins.
The rare pool/atlas is chosen from the real input beforehand. -/
def ScalarInterpolation (I:Type) [Fintype I] [DecidableEq I]:Prop:=
  ∀[Nonempty I] {X Y G:Type} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
  (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G),
  Positive p→Positive q→(∀t∈V,Nonempty (Occ b H.grade t))→
  (∀t∈V,quantumSector p q a b H t ∧ (AllDeficit p q a b H t ∨
     (TightSector p q a b H t ∧ ∀i j:I,i≠j→StrictPair p q a b H i j t)))→
  ∀R:RareAtlas p q a b H V,(∀j z,(R.k j z).Conserves)→
    ∃M:ℝ,bulkBudget q (traceTable H)≤M ∧ ∀L>0,∀c>0,∀T:ℝ,1≤T→
       (∀(D:ExteriorData I) (z:RareAtlas.Z (V:=V)) s,s≥T→c*Real.exp (s*M)≤R.rareGap L z (ray D s))→
       ∃(ε:ℝ) (Z:SampleBank I (Fin H.count)),0<ε ∧ Positive (R.reserve L ε) ∧
         R.nearBudget L ε ∧ Z.small ∧ R.SignalSigns L ε Z

theorem residual_of_scalar {I:Type} [Fintype I] [DecidableEq I] [Nonempty I] (sig:ScalarInterpolation I):FiniteResidualGate I:=by
  intro X Y G fx fy ag dg p q a b H V hp hq hocc hqnt hloc
  obtain ⟨R,co,prep⟩:=rare_preparation p q a b H V hp hq hloc
  obtain ⟨M,hM,small⟩:=sig p q a b H V hp hq hocc hqnt R co
  obtain ⟨L,hL,g,hg,c,hc,T,hT,margin,tail⟩:=prep M
  obtain ⟨ε,Z,hε,hr,hn,hz,hs⟩:=small L hL c hc T hT tail
  refine ⟨R.assembled L ε hε hr Z,R.assembled_mass L ε hε hr Z,?_⟩
  intro t ht
  let z:RareAtlas.Z (V:=V):=⟨t,ht⟩
  refine ⟨R.actualPeel L ε hε hr Z z,R.certificate_of_signs L ε hε hr Z hp hq hn hz co ?_ ?_ hs z⟩
  · intro D z
    obtain ⟨u,hu,hu'⟩:=margin D z
    exact ⟨u,hM.trans_lt hu,fun y=>by linarith [hu' y]⟩
  · intro z;exact (hqnt z.1 z.2).2.imp_right And.left

theorem both_of_scalar_interpolation (ffht:∀n,1<n→LargeSampleComparison (Fin n))
    (interp:∀n,1<n→ScalarInterpolation (Fin n)):Theorem1Statement ∧ Theorem2Statement:=by
  apply both_of_classical_tests ffht
  intro n hn
  haveI:NeZero n:=⟨by omega⟩
  intro X Y G fx fy ag dg
  exact @residual_of_scalar (Fin n) _ _ _ (interp n hn) X Y G fx fy ag dg
end Release007.Graded
#print axioms Release007.Graded.both_of_scalar_interpolation

