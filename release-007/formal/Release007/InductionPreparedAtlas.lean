import Release007.InductionDirectionPacket
import Release007.HarmonicAllDirections
/-! §7.1→§7.2, from genuinely smaller positive-state selected problems.
No hypothesis about a zero-state helper is needed (the retained anchor is
always present). The result provides one actual common first pad and a finite
ball atlas with one fixed table and actual partial maps at every center. -/
noncomputable section
namespace Release007.Graded
open Induction Set Metric
open scoped BigOperators Pointwise
set_option maxHeartbeats 900000
variable {I X Y r:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [DecidableEq (r→ℤ)] [Nonempty X] [Nonempty Y]

theorem all_exterior_positive (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X → r → ℤ) (b:Y → r → ℤ) (H:Flags I (r→ℤ)) (U:Set (r→ℤ)) (hc:∀t∈U,quantumSector p q a b H t)
    (ih:∀m,0 < m → m < Fintype.card I → SelectedGradeStatement m) :
    ∃(S:Finset (r→ℤ)) (hS:S.Nonempty),Signatures p q a b (uniformPad H S hS) (erosion U S) ∧
      ∀β∈Harmonic.exteriorDirections I,∃i j:I,i≠j ∧ Harmonic.LocalDirection p q a b (flagSupport H.grade+S) (erosion U S)
        (pairDef p q a b i j).support β := by
  classical
  obtain ⟨S,hS,sig,absorb⟩:=Harmonic.exists_common_primary_pad p q hp hq a b H U hc
  refine ⟨S,hS,sig,?_⟩
  intro β hβ
  obtain ⟨D,hd⟩:=Harmonic.exterior_charts hβ
  let L:=D.layout
  have hj:L.apex≠L.keep L.anchor:=D.anchor_ne.symm
  refine ⟨L.apex,L.keep L.anchor,hj,?_⟩
  rw [←hd]
  letI:Nonempty D.Retain:=⟨D.retainAnchor⟩
  have h:=L.direction_from_valid_grades D.weights D.weights_pos D.weights_lt_one p q hp hq a b H U hc
    S hS (absorb _ (Harmonic.activeDefect_support_subset a b p q L.denom L.apex)) (ih _ Fintype.card_pos L.fewer)
  exact h.weaken (Harmonic.pairDef_subset_active p q a b L.denom L.apex)

theorem normalize_direction (x:EuclideanSpace ℝ I) (hx:x∈exterior I) :
    ∃(v:I→ℝ) (s:ℝ),v∈Harmonic.exteriorDirections I ∧ 0<s ∧ coords x=fun i=>s*v i := by
  classical
  obtain ⟨hn,hs,a,ha⟩:=hx
  have ap:0<x a:=by
    by_contra! neg
    have nn(i:I):x i≤0:=by by_cases h:i=a;simpa only [h] using neg;exact ha i h
    have zz:∀i,x i=0:=by
      have hpos(i:I):0≤ -x i:=neg_nonneg.mpr (nn i)
      have sum:(∑i,-x i)=0:=by rw [Finset.sum_neg_distrib,hs,neg_zero]
      have he:=Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈Finset.univ)=>hpos i) |>.mp sum
      exact fun i=>neg_eq_zero.mp (he i (Finset.mem_univ _))
    have z:x=0:=by ext i;exact zz i
    simpa [z] using hn
  let v:I→ℝ:=fun i=>x i/x a
  let w:I→ℝ:=fun i=>Harmonic.ExteriorLayout.spike a 1 i-v i
  have vz:v a=1:=div_self ap.ne'
  have vzs:(∑i,v i)=0:= by simp only [v,←Finset.sum_div,hs,zero_div]
  have wn(i:I):0≤w i:=by
    by_cases hi:i=a
    · subst i;simp [w,Harmonic.ExteriorLayout.spike,vz]
    · simp only [w,Harmonic.ExteriorLayout.spike,if_neg hi,zero_sub,neg_nonneg,v];exact div_nonpos_of_nonpos_of_nonneg (ha _ hi) ap.le
  have ws:(∑i,w i)=1:=by simp [w,Finset.sum_sub_distrib,Harmonic.ExteriorLayout.spike,vzs]
  have ev:(fun k:I=>Harmonic.ExteriorLayout.spike a 1 k-w k)=v:=by funext i;simp [w]
  refine ⟨v,x a,Set.mem_iUnion.mpr ⟨a,⟨w,⟨⟨wn,ws⟩,by simp [w,Harmonic.ExteriorLayout.spike,vz]⟩,ev⟩⟩,ap,?_⟩
  funext i;change x i = x a*(x i/x a);field_simp [ap.ne']

theorem prepared_atlas (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a:X → r → ℤ) (b:Y → r → ℤ) (H:Flags I (r→ℤ)) (U:Set (r→ℤ)) (hc:∀t∈U,quantumSector P Q a b H t)
    (ih:∀m,0 < m → m < Fintype.card I → SelectedGradeStatement m) :
    ∃(S:Finset (r→ℤ)) (hS:S.Nonempty),Signatures P Q a b (uniformPad H S hS) (erosion U S) ∧
    ∃(A:BallAtlas (EuclideanSpace ℝ I) (exterior I)) (M:Fin A.n→Packet P Q a b (erosion U S) (flagSupport (uniformPad H S hS).grade)),
      ∀j,∀x∈closedBall (A.center j).1 (2*A.radius j),coords x∈(M j).O := by
  classical
  obtain ⟨S,hS,sig,loc⟩:=all_exterior_positive P Q hp hq a b H U hc ih
  refine ⟨S,hS,sig,?_⟩
  apply packet_atlas
  intro z hz
  obtain ⟨v,s,hv,hs,he⟩:=normalize_direction z hz
  obtain ⟨i,j,hij,B,hB,n,hn,g,D,hD,hN,hsu,hw⟩:=loc v hv
  choose k weak strong using hw
  let W:PositiveFactor I (r→ℤ):=⟨n,hn,g,D,hD,hN⟩
  rw [uniformPad_support]
  apply packet_of_center P Q a b _ _ _ (pairDef P Q a b i j).support B hB W hsu ⟨i,j,hij,Finset.Subset.refl _⟩ k
  · intro t ht;rw [he];exact (weak t ht).imp_right (fun h=>(k t ht).strict_scale s hs v h)
  · intro t ht ha;rw [he];exact (k t ht).strict_scale s hs v (strong t ht ha)

end Release007.Graded
#print axioms Release007.Graded.prepared_atlas