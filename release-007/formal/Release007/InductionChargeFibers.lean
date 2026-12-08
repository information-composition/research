import Release007.InductionChargeChannel

/-! Full Cartesian fibers by added real charge. The original physical
incidence may repeat flags or have many Kraus summands. Charge selection
preserves TP and every actual raw spectator equation across the original
source/target sums. -/
noncomputable section
namespace Release007.Induction.Neutral.Family.Display
open Matrix Quadratic
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 650000
variable {C:Type*} [Fintype C] [DecidableEq C] {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
  {A B:(c:C)→Operator (D c)} {F:Family A B} {L:F.Cover} {ha:∀c,(A c).PosDef} {hb:∀c,(B c).PosDef}
variable (G:Family.Display F L ha hb)
abbrev In (g:F.Sector):=Σz:F.Z g,G.Letter (F.src g z)
abbrev Out (g:F.Sector):=Σw:F.W g,G.Letter (F.dst g w)
def ingrade (g:F.Sector) (z:G.In g):ℝ:=logRatio (F.p g) (F.q g) z.1+G.charge z.2
def outgrade (g:F.Sector) (w:G.Out g):ℝ:=logRatio (F.r g) (F.u' g) w.1+G.charge w.2
abbrev InAt (g:F.Sector) (s:ℝ):={z:G.In g//G.ingrade g z=s}
abbrev OutAt (g:F.Sector) (s:ℝ):={w:G.Out g//G.outgrade g w=s}

def subK (g:F.Sector) (z:G.In g) (w:G.Out g) (k:F.V g):Matrix (Fin (G.dimension w.2)) (Fin (G.dimension z.2)) ℂ :=
  G.code ⟨g,z.1,w.1,k⟩ z.2 w.2

theorem edge_charge (g:F.Sector) (z:G.In g) (w:G.Out g) (k:F.V g) (h:G.subK g z w k≠0) :
    G.ingrade g z=G.outgrade g w := by
  have hh:=(G.code_grade ⟨g,z.1,w.1,k⟩ z.2 w.2 h).2
  change G.charge w.2=G.charge z.2+(logRatio (F.p g) (F.q g) z.1-logRatio (F.r g) (F.u' g) w.1) at hh
  unfold ingrade outgrade
  rw [hh]; abel

def fiberK (g:F.Sector) (s:ℝ) (z:G.InAt g s) (w:G.OutAt g s) (k:F.V g) :=
  G.subK g z.1 w.1 k

theorem restrict_sum {Z M:Type*} [Fintype Z] [AddCommMonoid M] (a:Z→ℝ) (s:ℝ) (f:Z→M)
    (hoff:∀z,a z≠s→f z=0) : (∑z:{x:Z//a x=s},f z.1)=∑z:Z,f z := by
  classical
  have h:=Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset Z)) f (p:=fun x=>a x=s)
  calc _=∑z,if a z=s then f z else 0 := by simpa only [Finset.sum_filter,Finset.subtype_univ] using h
       _=_ := Finset.sum_congr rfl (fun z _=>by by_cases he:a z=s <;> simp [he,hoff])

theorem fiber_tp (g:F.Sector) (s:ℝ) : tpFamily (G.fiberK g s) := by
  classical
  intro z
  let f:=fun (w:G.Out g) (k:F.V g)=>(G.subK g z.1 w k)ᴴ*G.subK g z.1 w k
  have hz (w:G.Out g) (hw:G.outgrade g w≠s) (k:F.V g) : G.subK g z.1 w k=0 := by
    by_contra h; exact hw ((G.edge_charge g z.1 w k h).symm.trans z.2)
  change (∑w:G.OutAt g s,∑k,f w.1 k)=1
  rw [restrict_sum (G.outgrade g) s (fun w=>∑k,f w k) (fun w hw=>by simp [f,hz w hw])]
  rw [Fintype.sum_sigma]
  have eh (w:F.W g) : (∑y:G.Letter (F.dst g w),∑k,f ⟨w,y⟩ k)=
      ∑k,(G.U z.1.2)ᴴ*((F.K g z.1.1 w k)ᴴ*F.K g z.1.1 w k)*G.U z.1.2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _=>G.code_budget ⟨g,z.1.1,w,k⟩ z.1.2)
  simp_rw [eh]
  calc _=(G.U z.1.2)ᴴ*(∑w,∑k,(F.K g z.1.1 w k)ᴴ*F.K g z.1.1 w k)*G.U z.1.2 := by
          simp only [Matrix.mul_sum,Matrix.sum_mul]
       _=1 := by rw [F.tp g,Matrix.mul_one,G.U_iso]

theorem fiber_maps (g:F.Sector) (s:ℝ) (X:(z:F.Z g)→Operator (D (F.src g z)))
    (Y:(w:F.W g)→Operator (D (F.dst g w))) (hm:∀w,mapped (F.K g) X w=Y w) (w:G.OutAt g s) :
    mapped (G.fiberK g s) (fun z=>(G.U z.1.2)ᴴ*X z.1.1*G.U z.1.2) w=(G.U w.1.2)ᴴ*Y w.1.1*G.U w.1.2 := by
  classical
  let f:=fun (z:G.In g) (k:F.V g)=>G.subK g z w.1 k*((G.U z.2)ᴴ*X z.1*G.U z.2)*(G.subK g z w.1 k)ᴴ
  have hz (z:G.In g) (h:G.ingrade g z≠s) (k:F.V g) : G.subK g z w.1 k=0 := by
    by_contra he; exact h ((G.edge_charge g z w.1 k he).trans w.2)
  change (∑z:G.InAt g s,∑k,f z.1 k)=_
  rw [restrict_sum (G.ingrade g) s (fun z=>∑k,f z k) (fun z h=>by simp [f,hz z h])]
  rw [Fintype.sum_sigma]
  have eh (z:F.Z g) : (∑x:G.Letter (F.src g z),∑k,f ⟨z,x⟩ k)=
      ∑k,(G.U w.1.2)ᴴ*(F.K g z w.1.1 k*X z*(F.K g z w.1.1 k)ᴴ)*G.U w.1.2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _=>G.code_output ⟨g,z,w.1.1,k⟩ w.1.2 (X z))
  simp_rw [eh]
  rw [←hm]
  simp only [mapped,Matrix.mul_sum,Matrix.sum_mul]
end Release007.Induction.Neutral.Family.Display
#print axioms Release007.Induction.Neutral.Family.Display.fiber_maps
#print axioms Release007.Induction.Neutral.Family.Display.fiber_tp