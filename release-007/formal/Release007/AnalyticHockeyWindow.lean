import Release007.AnalyticHockeyRate
import Release007.AnalyticExteriorWindow
/-! # The same actual finite POVM for every apex and active denominator face
A stronger quantifier order than selecting fresh measurements for each face.
Constants may depend on the finite choice of active rows but not on the order
or the direction within the face. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
theorem uniform_exterior_window {K:Type*} [Fintype K] (H:K→Mat I) (h:∀i,(H i).PosDef) {δ:ℝ}
    (hδ:0<δ) :
    ∃(G:Finset (UnitRay I))(D:RayPOVM I (G⊕I)),∀a:K,∀n:ℕ,∀b:Fin (n+1)→K,∃C:ℝ,∀t≥1,
      ∀u:Fin (n+1)→ℝ,(∀i,0<u i)→(∑i,u i=1)→
        |Real.log (profile (H a) n (H ∘ b) t u/D.tableExterior (H a) (H ∘ b) u t)|≤
         C+δ*t+(2*Fintype.card I)*Real.log (1+t) := by
  classical
  obtain ⟨G,D,hd⟩:=uniform_measurement_tropical H h hδ
  refine ⟨G,D,?_⟩
  intro a n b
  obtain ⟨c,C,hc,hC,rate⟩:=exterior_rate_uniform (h a) n (H ∘ b) (fun i=>h _)
  obtain ⟨m,hm,cl⟩:=D.tableExterior_bounds (J:=Fin (n+1)) (h a)
  have hT:0<(H a).trace.re:=(Complex.pos_iff.mp (h a).trace_pos).1
  refine ⟨|Real.log (c/(H a).trace.re)|+|Real.log (C/m)|,?_⟩
  intro t ht u hu hs
  have t':0≤t:=by linarith
  obtain ⟨upper,lower⟩:=hd a b u (fun i=>(hu i).le) hs
  obtain ⟨zl,zu⟩:=cl _ u t _ δ t' upper lower
  obtain ⟨ml,mu⟩:=rate t ht u hu hs
  have eq:=log_window ((mul_pos hc (Real.exp_pos _)).trans_le ml) ((mul_pos hm (Real.exp_pos _)).trans_le zl)
    hc hC hm hT t' hδ.le ml mu zl zu
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using eq

#print axioms uniform_exterior_window
end Release007.Analytic.Hockey