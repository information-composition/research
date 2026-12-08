import Release007.InductionPartialLift

/-! Split each true source or target occurrence into a different finite,
nonempty number of copies with arbitrary fixed positive probabilities. The
row-substochastic partial map is explicit. All residual zero-sum-direction
scores are exactly preserved, not just ordered approximately. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators
set_option maxHeartbeats 700000
variable {I X Y:Type*} [Fintype I] [Fintype X] [Fintype Y]
variable {C:X→Type*} {B:Y→Type*} [∀x,Fintype (C x)] [∀y,Fintype (B y)]

def splitTable (p:Table I X) (u:(x:X)→C x→ℝ) : Table I (Sigma C):=fun i x=>p i x.1*u x.1 x.2

def Peel.clone {p:Table I X} {q:Table I Y} (D:Peel p q)
    (u:(x:X)→C x→ℝ) (v:(y:Y)→B y→ℝ) (vu:∀x,∑c,u x c=1) (vv:∀y,∑b,v y b=1) (hv:∀y b,0≤v y b):
    Peel (splitTable p u) (splitTable q v) where
  frac x:=D.frac x.1
  frac_nonneg x:=D.frac_nonneg _
  frac_le_one x:=D.frac_le_one _
  filled y:=D.filled y.1
  K x y:=D.K x.1 y.1*v y.1 y.2
  nonneg x y:=mul_nonneg (D.nonneg _ _) (hv _ _)
  budget x:=by
    rw [Fintype.sum_sigma];simpa only [← Finset.mul_sum,vv,mul_one] using D.budget x.1
  exact_col i y:=by
    change (∑x:Sigma C,p i x.1*u x.1 x.2*(D.K x.1 y.1*v y.1 y.2))=_
    simp_rw [show ∀x:Sigma C, p i x.1*u x.1 x.2*(D.K x.1 y.1*v y.1 y.2)=
      ((p i x.1*D.K x.1 y.1)*v y.1 y.2)*u x.1 x.2 from fun x=>by ring]
    rw [Fintype.sum_sigma];simp only [← Finset.mul_sum,vu,mul_one,← Finset.sum_mul,D.exact_col]
    split <;> simp [splitTable]

theorem Peel.clone_full {p:Table I X} {q:Table I Y} (D:Peel p q)
    (u:(x:X)→C x→ℝ) (v:(y:Y)→B y→ℝ) (vu:∀x,∑c,u x c=1) (vv:∀y,∑b,v y b=1) (hv:∀y b,0≤v y b)
    (h:D.Full):(D.clone u v vu vv hv).Full:=⟨fun x=>h.1 _,fun y=>h.2 _⟩

theorem score_split (p:Table I X) (u:(x:X)→C x→ℝ) (hp:Positive p) (hu:∀x c,0<u x c)
    (β:I→ℝ) (hβ:∑i,β i=0) (z:Sigma C): score β (splitTable p u) z=score β p z.1 := by
  simp only [score,splitTable,Real.log_mul (hp _ _).ne' (hu _ _).ne',mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hβ,zero_mul,add_zero]

theorem Peel.clone_strict [∀x,Nonempty (C x)] {p:Table I X} {q:Table I Y} (D:Peel p q)
    (u:(x:X)→C x→ℝ) (v:(y:Y)→B y→ℝ) (vu:∀x,∑c,u x c=1) (vv:∀y,∑b,v y b=1) (hu:∀x c,0<u x c) (hv:∀y b,0<v y b)
    (hp:Positive p) (hq:Positive q) (β:I→ℝ) (hβ:∑i,β i=0) (h:D.Strict β):
    (D.clone u v vu vv (fun y b=>(hv y b).le)).Strict β := by
  obtain ⟨x,hx⟩:=h.1
  refine ⟨⟨⟨x,Classical.choice inferInstance⟩,hx⟩,?_⟩
  intro y hy
  obtain ⟨z,hz,hg⟩:=h.2 y.1 hy
  exact ⟨⟨z,Classical.choice inferInstance⟩,hz,by simpa only [score_split p u hp hu β hβ,score_split q v hq hv β hβ] using hg⟩

end Release007.Graded
#print axioms Release007.Graded.Peel.clone_strict