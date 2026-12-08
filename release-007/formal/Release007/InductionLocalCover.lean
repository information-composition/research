import Release007.InductionPartialLift
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A center owns one fixed set of actual maps. Only finitely many total
grades can have a residual source, even if the selected set is infinite. A
finite compact subcover can therefore keep all its maps and both ball radii. -/
noncomputable section
namespace Release007.Graded
open Induction Set Metric
open scoped BigOperators Pointwise
set_option maxHeartbeats 700000
variable {I X Y F G:Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype F] [AddCommGroup G] [DecidableEq G]

theorem simultaneous_peel_neighborhood (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (g:F→G) (R:Table I F)
    (U:Set G) (D:(t:G)→(h:t∈U)→SectorPeel P Q a b g R t) (β:I→ℝ) :
    ∃O:Set (I→ℝ),IsOpen O ∧ β∈O ∧ ∀θ∈O,∀t (h:t∈U),(D t h).Strict β→(D t h).Strict θ := by
  classical
  let Z:= (flagSupport (extGrade a g)).filter (·∈U)
  have valid(z:{t:G//t∈Z}):z.1∈U:=(Finset.mem_filter.mp z.2).2
  let O:Set (I→ℝ):={θ| ∀z:{t:G//t∈Z},(D z.1 (valid z)).Strict β→(D z.1 (valid z)).Strict θ}
  refine ⟨O,?_,fun _ h=>h,?_⟩
  · unfold O;rw [Set.setOf_forall];apply isOpen_iInter_of_finite;intro z
    by_cases h:(D z.1 (valid z)).Strict β
    · simpa only [h,true_implies] using (D z.1 (valid z)).isOpen_strict
    · simp [h]
  · intro θ hθ t ht h
    obtain ⟨x,_⟩:=h.1
    have hZ:t∈Z:=Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,x.2⟩,ht⟩
    exact hθ ⟨t,hZ⟩ h

structure BallAtlas (E:Type*) [PseudoMetricSpace E] (K:Set E) where
  n:ℕ
  center:Fin n→K
  radius:Fin n→ℝ
  positive:∀j,0<radius j
  small:∀j,radius j<1/4
  cover:∀x∈K,∃j,dist x (center j).1<radius j

theorem compact_double_cover {E:Type*} [PseudoMetricSpace E] (K:Set E) (hc:IsCompact K)
    (O:K→Set E) (ho:∀x,IsOpen (O x)) (hx:∀x,x.1∈O x):
    ∃A:BallAtlas E K,∀j,closedBall (A.center j).1 (2*A.radius j)⊆O (A.center j) := by
  classical
  choose d hd hs using fun x:K=>Metric.isOpen_iff.mp (ho x) x.1 (hx x)
  let r:K→ℝ:=fun x=>min (d x/3) (1/8)
  have rpos(x:K):0<r x:=lt_min (div_pos (hd x) (by norm_num)) (by norm_num)
  have rs(x:K):r x<1/4:=(min_le_right _ _).trans_lt (by norm_num)
  have rr(x:K):2*r x<d x:=by have h:r x≤d x/3:=min_le_left _ _;linarith [hd x]
  have sub(x:K):closedBall x.1 (2*r x)⊆O x:=fun y hy=>hs x ((mem_closedBall.mp hy).trans_lt (rr x))
  obtain ⟨L,hL⟩:=hc.elim_finite_subcover (fun x:K=>ball x.1 (r x)) (fun _=>isOpen_ball)
    (fun y hy=>Set.mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (rpos _)⟩)
  let e:Fin (Fintype.card {x:K//x∈L})≃{x:K//x∈L}:=(Fintype.equivFin _).symm
  let c:=fun j=>(e j).1
  refine ⟨⟨_,c,fun j=>r (c j),fun _=>rpos _,fun _=>rs _,?_⟩,fun _=>sub _⟩
  intro x hx'
  obtain ⟨k,hk⟩:=Set.mem_iUnion.mp (hL hx')
  obtain ⟨hkL,hkball⟩:=Set.mem_iUnion.mp hk
  refine ⟨e.symm ⟨k,hkL⟩,?_⟩
  simpa only [c,e.apply_symm_apply] using hkball

/-- Actual Euclidean exterior direction set: one possible positive apex,
all the other entries nonpositive, coordinate sum zero and unit norm. -/
def exterior (I:Type*) [Fintype I] : Set (EuclideanSpace ℝ I):=
  {β | ‖β‖=1 ∧ (∑i,β i)=0 ∧ ∃a:I,∀j,j≠a→β j≤0}

theorem isCompact_exterior : IsCompact (exterior I) := by
  classical
  have cl : IsClosed {β:EuclideanSpace ℝ I | (∑i,β i)=0 ∧ ∃a:I,∀j,j≠a→β j≤0} := by
    apply IsClosed.and
    · apply isClosed_eq _ continuous_const;fun_prop
    · rw [Set.setOf_exists];apply isClosed_iUnion_of_finite;intro a
      rw [Set.setOf_forall];apply isClosed_iInter;intro j
      by_cases h:j=a
      · simp [h]
      · change IsClosed {x:EuclideanSpace ℝ I| j≠a → x j ≤ 0}
        rw [show {x:EuclideanSpace ℝ I|j≠a → x j≤0}={x:EuclideanSpace ℝ I|x j≤0} from
          Set.ext fun _=>⟨fun hh=>hh h,fun hh _=>hh⟩]
        apply isClosed_le _ continuous_const;fun_prop
  have eq:exterior I=sphere (0:EuclideanSpace ℝ I) 1∩{β | (∑i,β i)=0 ∧ ∃a:I,∀j,j≠a→β j≤0}:=by
    ext x;simp [exterior,Metric.mem_sphere,dist_zero_right]
  rw [eq];exact (isCompact_sphere _ _).inter_right cl

end Release007.Graded
#print axioms Release007.Graded.compact_double_cover
#print axioms Release007.Graded.isCompact_exterior