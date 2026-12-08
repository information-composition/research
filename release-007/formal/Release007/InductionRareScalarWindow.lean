import Release007.InductionRareBankTail
import Release007.InductionRareQuantumTail
/-! Exact seam to the remaining bounded-window compact + vertex approximation.
No infinities in its requested sign tests; the numerical range cost is for the
actual atom samples of one bank, uniformly before the truncation is selected. -/
noncomputable section
namespace Release007.Graded
open StrictRaw Harmonic RareBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {n:ℕ}
local notation "I" => Fin (n+1)

def WindowSigns {X Y G:Type} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
    {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
    (R:RareAtlas p q a b H V) (L ε B:ℝ) (Z:SampleBank I (Fin H.count)):Prop:=
  ∀z:RareAtlas.Z (V:=V),
    (∀D:ExteriorData I,∀t:ℝ,0<t→t≤B→0<R.effectiveProfile L ε Z z (ray D t)) ∧
    (TightSector p q a b H z.1→(∀α,Central α→R.effectiveProfile L ε Z z α<0) ∧
      ∀i j:I,i≠j→deriv (fun s:ℝ=>R.effectiveProfile L ε Z z (edge i j s)) 0<0)

/-- This is an ordinary finite-window approximation task: choose small
ε before B, finite positive samples after B, uniformly controlled by one
exp(J(1+B)) bound. The supplied true-formal-positive outer tail may be used
when approximating the long but *compact* interval [T₀,B]. -/
def BoundedWindow (k:ℕ):Prop:=
  ∀{X Y G:Type} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
  (p:Table (Fin (k+1)) X) (q:Table (Fin (k+1)) Y) (a:X→G) (b:Y→G) (H:Flags (Fin (k+1)) G) (V:Finset G),
  Positive p→Positive q→(∀t∈V,Nonempty (Occ b H.grade t))→
  (∀z∈V,quantumSector p q a b H z ∧ (AllDeficit p q a b H z ∨
     (TightSector p q a b H z ∧ ∀i j:(Fin (k+1)),i≠j→StrictPair p q a b H i j z)))→
  ∀R:RareAtlas p q a b H V,(∀j z,(R.k j z).Conserves)→
    ∃J:ℝ,0≤J ∧ ∀L>0,∀T₀:ℝ,1≤T₀→∀δ:ℝ,0<δ→
    (∀ε:ℝ,0<ε→ε≤δ→∀(D:ExteriorData (Fin (k+1))) (z:RareAtlas.Z (V:=V)) t,t≥T₀→
          0<R.formalGap (quantumProfile H) L ε z D t)→
    ∃ε:ℝ,0<ε ∧ ε≤δ ∧ ∀B≥T₀,∃Z:SampleBank (Fin (k+1)) (Fin H.count),
      Z.small ∧ (∀c f,Z.sample c f≤Real.exp (J*(1+B))) ∧ WindowSigns R L ε B Z

theorem scalar_of_bounded (hwin:BoundedWindow n):ScalarInterpolation I:=by
  intro ni X Y G fx fy ag dg p q a b H V hp hq hocc s R co
  obtain ⟨J,jn,compact⟩:=hwin p q a b H V hp hq hocc s R co
  obtain ⟨C,cn,amp⟩:=quantum_profile_bound H
  have ratio:RatioBound (quantumProfile H) (traceTable H) C:=fun D t ht=>amp D t (zero_lt_one.trans_le ht)
  obtain ⟨K,bounds⟩:=bounds_of_ratio p q a b H.grade (traceTable H) (quantumProfile H) cn ratio
  let M:=max (RawFlagTable.bulkBudget q (traceTable H)) (K+8+2*J)
  have en:K+2<M:=(show K+2<K+8+2*J by linarith only [jn]).trans_le (le_max_right _ _)
  have dn:K+6+2*J<M:=(show K+6+2*J<K+8+2*J by linarith).trans_le (le_max_right _ _)
  refine ⟨M,le_max_left _ _,?_⟩
  intro L lp c cp T _ sur
  obtain ⟨η,pη,δ,pδ,res⟩:=R.budget_uniform L
  obtain ⟨T₀,t1,win⟩:=R.formal_tail _ (L:=L) bounds (fun z D t ht=>
    (quantum_bulk_strict p q hp hq a b H z.1 (s _ z.2) D t (zero_lt_one.trans_le ht)).le) sur en cp pη.le
  obtain ⟨ε,ep,es,ready⟩:=compact L lp T₀ t1 δ pδ (fun ε ep es=>by
    obtain ⟨ηε,small⟩:=res ε ep.le es
    exact win ε ep ηε (fun i c=>(small i c).2))
  obtain ⟨ηε,small⟩:=res ε ep.le es
  have hr:Positive (R.remaining L ε):=fun i c=>(small i c).1
  have tsmall:∀i c,|R.tilt L ε c i|≤1:=fun i c=>((small i c).2).trans ηε
  obtain ⟨B₀,_,actual⟩:=R.bank_outer hp hq bounds sur cp dn jn ep hr tsmall
  let B:=max T₀ B₀
  obtain ⟨Z,zsmall,cap,signed⟩:=ready B (le_max_left _ _)
  refine ⟨ε,Z,ep,(R.remaining_reserve L ε) ▸ hr,?_,zsmall,?_⟩
  · intro c i
    simpa only [RareAtlas.tilt,R.remaining_reserve] using tsmall i c
  · intro z;refine ⟨?_,(signed z).2⟩
    intro D t h
    by_cases hb:t≤B
    · exact (signed z).1 D t h hb
    · exact actual B (le_max_right _ _) Z zsmall cap D z t (le_of_not_ge hb)

/-- Two precisely separated proof obligations left: a classical published
large-sample theorem, and the bounded compact positivity-preserving sampling
of the explicit quantum profiles. Every outer/unbounded test is now a theorem. -/
theorem both_of_bounded_window (ffht:∀n,1<n→LargeSampleComparison (Fin n)) (window:∀n,0<n→BoundedWindow n):
    Theorem1Statement ∧ Theorem2Statement:=by
  apply both_of_scalar_interpolation ffht
  intro k hk
  cases k with
  | zero => omega
  | succ n => exact scalar_of_bounded (window n (by omega))
end Release007.Graded
#print axioms Release007.Graded.scalar_of_bounded
#print axioms Release007.Graded.both_of_bounded_window