import Release007.InductionActivePair
import Release007.InductionLocalWindow
import Release007.InductionBallSeparators
/-! Compile fixed directional first-stage maps into a genuinely finite cover;
the exterior directions lie on the actual Euclidean unit sphere. -/
noncomputable section
namespace Release007.Graded
open Induction Set Metric
open scoped BigOperators Pointwise
set_option maxHeartbeats 800000
variable {I X Y G:Type*} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

structure Packet (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (U:Set G) (C:Finset G) where
  B:Finset G
  Bpos:B.Nonempty
  W:PositiveFactor I G
  support:flagSupport W.grade=C+B
  A:Finset G
  pair:∃i j:I,i≠j ∧ (pairDef P Q a b i j).support⊆A
  O:Set (I→ℝ)
  isOpen:IsOpen O
  Wmap:LocalWindow P Q a b W.grade W.row (erosion U B) A (C+B) O

theorem packet_of_center (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (U:Set G) (C:Finset G)
    (β:I→ℝ) (A B:Finset G) (hs:B.Nonempty) (W:PositiveFactor I G) (su:flagSupport W.grade=C+B)
    (pair:∃i j:I,i≠j ∧ (pairDef P Q a b i j).support⊆A)
    (D:(t:G)→(h:t∈erosion U B)→SectorPeel P Q a b W.grade W.row t)
    (hw:∀t (ht:t∈erosion U B),(D t ht).Full ∨ (D t ht).Strict β)
    (ss:∀t (ht:t∈erosion U B),t∈A+(C+B)→(D t ht).Strict β):
    ∃M:Packet P Q a b U C,β∈M.O := by
  obtain ⟨O,ho,hm,⟨LM⟩⟩:=start_window P Q a b W.grade W.row _ A _ β D hw ss
  exact ⟨⟨B,hs,W,su,A,pair,O,ho,LM⟩,hm⟩

abbrev coords (e:EuclideanSpace ℝ I): I→ℝ:=e.ofLp
theorem coords_continuous : Continuous (coords (I:=I)) := by fun_prop [coords]

theorem packet_atlas (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (U:Set G) (C:Finset G)
    (hc:∀z∈exterior I,∃M:Packet P Q a b U C,coords z ∈ M.O):
    ∃(A:BallAtlas (EuclideanSpace ℝ I) (exterior I)) (M:Fin A.n→Packet P Q a b U C),
      ∀j,∀x∈closedBall (A.center j).1 (2*A.radius j),coords x∈(M j).O := by
  classical
  choose M hm using fun z:exterior I=>hc z.1 z.2
  let O:=fun z:exterior I=>coords ⁻¹' (M z).O
  obtain ⟨A,hA⟩:=compact_double_cover (exterior I) isCompact_exterior O (fun z=>(M z).isOpen.preimage coords_continuous) hm
  exact ⟨A,fun k=>M (A.center k),fun j _ hx=>hA j hx⟩

end Release007.Graded
#print axioms Release007.Graded.packet_atlas