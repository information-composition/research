import Release007.InductionRareCutoffs
import Release007.AnalyticHockeyClosedSector
import Release007.AnalyticHockeyClosedScale
/-! The global cutoff plan instantiated with the actual noncommuting
closed-face Dirichlet/testing functions. No spectral approximation, tautological
strictness premise, or continuity across arbitrary active-list order is assumed. -/
noncomputable section
namespace Release007.Graded.RareBounds
open Analytic.Hockey StrictRaw Harmonic
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {n:ℕ} {X Y G:Type} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
local notation "I" => Fin (n+1)
def quantumProfile (H:Flags I G):Profile I (Fin H.count):=fun D t c=>
  closedProfile (H.block D.apex c) n (fun j=>H.block j c) t D.w

theorem ray_score {J:Type} [Fintype J] [DecidableEq J] {U:Type} (p:Table J U)
    (D:ExteriorData J) (t:ℝ) (x:U):
    score (ray D t) p x=(1+t)*Real.log (p D.apex x)-t*∑j,D.w j*Real.log (p j x):=by
  change (∑j,(Analytic.vertex D.apex j+t*(ExteriorLayout.spike D.apex 1 j-D.w j))*Real.log (p j x))=_
  simp only [add_mul,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,
    Analytic.vertex,ExteriorLayout.spike,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem ray_weight (p:Table I X) (pp:Positive p) (D:ExteriorData I) (t:ℝ) (x:X):
    Real.exp (score (ray D t) p x)=exteriorWeight (fun i=>p i x) D.apex id t D.w:=by
  rw [ray_score]
  unfold exteriorWeight
  simp only [id_eq,Real.rpow_def_of_pos (pp _ _),←Real.exp_sum,←Real.exp_add]
  apply congrArg Real.exp
  rw [Finset.mul_sum];simp only [mul_neg]
  rw [Finset.sum_neg_distrib]
  have h:(∑i,Real.log (p i x)*(t*D.w i))=∑i,t*(D.w i*Real.log (p i x)):=by
    apply Finset.sum_congr rfl;intro i _;ring
  rw [h];ring

theorem quantum_bulk (p:Table I X) (pp:Positive p) (a:X→G) (H:Flags I G) (z:G) (D:ExteriorData I) (t:ℝ):
    bulk p a H.grade z (quantumProfile H D t) (ray D t)=closedExterior p a H z D.apex n id t D.w:=by
  unfold bulk closedExterior;apply Finset.sum_congr rfl;intro u _
  rw [ray_weight p pp];rfl

theorem quantum_profile_bound (H:Flags I G):∃C:ℝ,0≤C ∧
    ∀D t,t>0→∀c,0<quantumProfile H D t c ∧ |Real.log (quantumProfile H D t c/baseline (traceTable H) D t c)|≤C*(1+t):=by
  classical
  have one (c:Fin H.count):∃C:ℝ,0<C ∧ ∀D (t:ℝ),0<t→0<quantumProfile H D t c ∧
      |Real.log (quantumProfile H D t c/baseline (traceTable H) D t c)|≤C*(1+t):=by
    letI:Nonempty (Fin (H.dim c)):=⟨⟨0,H.dim_pos c⟩⟩
    obtain ⟨C,hC,b⟩:=closed_log_envelope (fun i=>H.block i c) (fun i=>H.faithful i c)
    obtain ⟨m,_,L,hm,_,_,bound⟩:=closed_mass_envelope (fun i=>H.block i c) (fun i=>H.faithful i c)
    refine ⟨C,hC,?_⟩;intro D t ht
    have pos:=(mul_pos hm (Real.exp_pos _)).trans_le (bound D.apex n id t ht D.w D.nonneg D.sum_one).1
    refine ⟨pos,?_⟩
    have eq:baseline (traceTable H) D t c=oneColumn (H.block D.apex c) (fun i=>H.block i c) t D.w:=by
      unfold baseline oneColumn;rw [ray_score];rfl
    rw [eq];exact b D.apex n id t ht D.w D.nonneg D.sum_one
  choose C cp tight using one
  obtain ⟨K,hK,bd⟩:=finite_upper C
  refine ⟨K,hK,?_⟩;intro D t ht c
  obtain ⟨pos,cap⟩:=tight c D t ht
  exact ⟨pos,cap.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bd c)) (by linarith))⟩

theorem quantum_bulk_strict (p:Table I X) (q:Table I Y) (pp:Positive p) (pq:Positive q)
    (a:X→G) (b:Y→G) (H:Flags I G) (z:G)
    (s:quantumSector p q a b H z ∧ (AllDeficit p q a b H z ∨
      (TightSector p q a b H z ∧ ∀i j:I,i≠j→StrictPair p q a b H i j z)))
    (D:ExteriorData I) (t:ℝ) (ht:0<t):
    bulk q b H.grade z (quantumProfile H D t) (ray D t)<bulk p a H.grade z (quantumProfile H D t) (ray D t):=by
  rw [quantum_bulk q pq,quantum_bulk p pp]
  apply closedExterior_strict p q pp pq a b H z s.1 D.apex n id ht D.w D.nonneg D.sum_one
  rcases s.2 with deficit | ⟨_,pair⟩
  · exact Or.inl (deficit _)
  · exact Or.inr ⟨D.anchor,D.anchor_pos,(pair D.apex D.anchor (Ne.symm D.anchor_ne)).1⟩

/-- Solved outer tail of §4.3 for the *actual* raw quantum/strict-sector data.
Approximant may have an arbitrarily prescribed margin `W≥0` on top of the
true quantum log ratio constant. -/
theorem quantum_cutoffs (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G)
    (hp:Positive p) (hq:Positive q)
    (st:∀z∈V,quantumSector p q a b H z ∧ (AllDeficit p q a b H z ∨
      (TightSector p q a b H z ∧ ∀i j:I,i≠j→StrictPair p q a b H i j z)))
    (loc:∀β∈exterior I,∃W:RawFlagTable I (Fin H.count),∀t∈V,∃k:SectorPeel p q a b (flagGrades H.grade W.label) (flagRows W.row) t,k.Strict (coords β)):
    ∃C:ℝ,0≤C ∧ RatioBound (quantumProfile H) (traceTable H) C ∧
      ∀W:ℝ,0≤W→∃R:RareAtlas p q a b H V,(∀j z,(R.k j z).Conserves) ∧
        Nonempty (RareAtlas.TailPlan R (quantumProfile H) (C+W)):=by
  obtain ⟨C,cn,cap⟩:=quantum_profile_bound H
  have ratio:RatioBound (quantumProfile H) (traceTable H) C:=fun D t ht=>cap D t (zero_lt_one.trans_le ht)
  refine ⟨C,cn,ratio,?_⟩;intro W wn
  exact RareAtlas.select_cutoffs p q a b H V hp hq loc _ cn (add_nonneg cn wn) ratio
    (fun z D t ht=>(quantum_bulk_strict p q hp hq a b H z.1 (st _ z.2) D t (zero_lt_one.trans_le ht)).le)

end Release007.Graded.RareBounds
#print axioms Release007.Graded.RareBounds.quantum_bulk_strict
#print axioms Release007.Graded.RareBounds.quantum_cutoffs