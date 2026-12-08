import Release007.AnalyticGridRows
/-! # Fully assembled finite physical binary interpolation
A finite collection of arbitrary shifted, signed tests is treated at all
positive thresholds. Results are finite strictly positive atom lists with the
prescribed row masses; there is no supplied candidate classical interpolant. -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary
variable {F M T J:Type*} [Fintype F] [Fintype M] [Fintype T] [Fintype J]

theorem interpolation_with_knots [Nonempty F] [Nonempty M] (P:J→TestBand F M) (f:F→ℝ→ℝ)
    (hf:∀i,ConvexOn ℝ univ (f i)) (hc:∀i,Continuous (f i))
    (hn:∀k x,x∈(P k).band→0≤(P k).eval f x)
    (hpieces:∀k,(P k).fibers f ∨ {x | x∈(P k).band ∧ (P k).eval f x=0}.Finite)
    (W:Finset ℝ) (hW:∀x∈W,0<x) :
    ∃(S:Finset ℝ)(g:F→ℝ→ℝ),W⊆S ∧ (∀i,GeneratedOn (S:Set ℝ) (g i)) ∧
      (∀i x,x∈S→g i x=f i x) ∧ ∀k x,x∈(P k).band→0≤(P k).eval g x := by
  classical
  let D (w:W):TestBand F M:=⟨fun _=>Classical.arbitrary F,fun _=>0,fun _=>1,0,0,w,w,
    fun _=>one_pos,hW _ w.2,le_rfl⟩
  let Q:J⊕W→TestBand F M:=Sum.elim P D
  have hQ (k:J⊕W) (x:ℝ)(hx:x∈(Q k).band):0≤(Q k).eval f x:=by
    cases k with
    | inl j=>exact hn j x hx
    | inr w=>simp [Q,D,TestBand.eval,signedTest]
  have hh (k:J⊕W) : (Q k).fibers f ∨ {x | x∈(Q k).band ∧ (Q k).eval f x=0}.Finite := by
    cases k with
    | inl j=>exact hpieces j
    | inr w=>
      right
      apply (finite_singleton (w:ℝ)).subset
      intro x hx
      exact (le_antisymm hx.1.2 hx.1.1 : x=(w:ℝ))
  obtain ⟨S,g,hg,fit,ends,nn,_⟩:=simultaneous_interpolation Q f hf hc hQ hh
  refine ⟨S,g,?_,hg,fit,fun j=>nn (Sum.inl j)⟩
  intro x hx
  simpa [Q,D] using (ends (Sum.inr ⟨x,hx⟩) (Classical.arbitrary M)).1

structure ShiftTest (F M:Type*) where
  flag:M→F
  coeff:M→ℝ
  scale:M→ℝ
  offset:ℝ
  slope:ℝ
  pos:∀i,0<scale i
def ShiftTest.eval [Fintype M] (P:ShiftTest F M) (f:F→ℝ→ℝ) :=
  signedTest P.coeff P.scale (fun i=>f (P.flag i)) P.offset P.slope
def ShiftTest.bandTest (P:ShiftTest F M) (l u:ℝ) (h:0<l) (lr:l≤u) : TestBand F M:=
  ⟨P.flag,P.coeff,P.scale,P.offset,P.slope,l,u,P.pos,h,lr⟩

theorem ShiftTest.eval_congr (P:ShiftTest F M) (f g:F→ℝ→ℝ) (x:ℝ)
    (h:∀i,f (P.flag i) (x/P.scale i)=g (P.flag i) (x/P.scale i)) : P.eval f x=P.eval g x := by
  simp only [ShiftTest.eval,signedTest,h]

/-- Three positive windows: [l,u] is the native nonaffine region, [d,D]
the outer envelope of the shifted physical tests, [L,U] the envelope of all
back-shifted interior arguments. Slice regions may differ from test to test.
The only non-generic input is the finite-zero / scale-balance alternative for
the true functions, exactly what the equality-class mechanism must supply. -/
theorem finite_shared_rows [Nonempty F] [Nonempty M] (P:T→ShiftTest F M) (f:F→ℝ→ℝ)
    (a b:F→ℝ) (hf:∀i,ConvexOn ℝ univ (f i)) (hc:∀i,Continuous (f i))
    {L l u U d D:ℝ} (hL:0<L) (hLl:L≤l) (hlu:l<u) (huU:u≤U)
    (low:∀i x,x≤l→f i x=a i-x*b i) (high:∀i x,u≤x→f i x=0)
    (bounds:∀k i x,0<x→((x<d→x/(P k).scale i≤l) ∧ (D<x→u≤x/(P k).scale i) ∧
        (x∈Icc d D→x/(P k).scale i∈Icc L U)))
    (which:J→T) (left right:J→ℝ) (pos:∀j,0<left j) (lr:∀j,left j≤right j)
    (cover:∀k x,x∈Icc d D→∃j,which j=k ∧ x∈Icc (left j) (right j))
    (nn:∀k x,0<x→0≤(P k).eval f x)
    (pieces:∀j,((P (which j)).bandTest (left j) (right j) (pos j) (lr j)).fibers f ∨
       {x | x∈Icc (left j) (right j) ∧ (P (which j)).eval f x=0}.Finite) :
    ∃(n:F→ℕ)(p q:(i:F)→Fin (n i)→ℝ),(∀i k,0<p i k) ∧ (∀i k,0<q i k) ∧
      (∀i,∑k,p i k=a i) ∧ (∀i,∑k,q i k=b i) ∧
      ∀k x,0<x→0≤(P k).eval (fun i=>plusTest (p i) (q i)) x := by
  classical
  let B (j:J):=(P (which j)).bandTest (left j) (right j) (pos j) (lr j)
  let W:Finset ℝ:={L,l,u,U}
  have hp:∀z∈W,0<z:=by
    intro z hz
    simp [W] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> linarith
  obtain ⟨S,g,hW,G,fit,ng⟩:=interpolation_with_knots B f hf hc
    (fun j x hx=>nn _ _ ((pos j).trans_le hx.1)) pieces W hp
  have rows (i:F):=grid_rows_with_tails (f i) (g i) (hf i) (G i) (fit i) hL hLl hlu huU
    (hW (by simp [W])) (hW (by simp [W])) (hW (by simp [W])) (hW (by simp [W])) (low i) (high i)
  choose n p q pp qp ma mb ll hh mid using rows
  refine ⟨n,p,q,pp,qp,ma,mb,?_⟩
  intro k x hx
  by_cases xd:x<d
  · rw [(P k).eval_congr _ f x (fun i=>(ll _ _ (div_pos hx ((P k).pos i)) ((bounds k i x hx).1 xd)).trans
      (low _ _ ((bounds k i x hx).1 xd)).symm)]
    exact nn k x hx
  by_cases xD:D<x
  · rw [(P k).eval_congr _ f x (fun i=>(hh _ _ (div_pos hx ((P k).pos i)) ((bounds k i x hx).2.1 xD)).trans
      (high _ _ ((bounds k i x hx).2.1 xD)).symm)]
    exact nn k x hx
  have hwin:x∈Icc d D:=⟨le_of_not_gt xd,le_of_not_gt xD⟩
  obtain ⟨j,hj,hit⟩:=cover k x hwin
  rw [(P k).eval_congr _ g x (fun i=>mid _ _ (div_pos hx ((P k).pos i)) ((bounds k i x hx).2.2 hwin))]
  simpa only [←hj] using ng j x hit

#print axioms finite_shared_rows
end Release007.Analytic.Binary