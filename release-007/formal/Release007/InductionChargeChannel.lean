import Release007.InductionChargeLetters

/-! Per old physical Kraus branch, the finite refined charge-letter blocks
preserve both its input budget and its output on every spectator Hermitian
matrix (indeed on every matrix). Off-diagonal spectator coherences require
the one-preimage proof; this is not a naive pinching assumption. -/
noncomputable section
namespace Release007.Induction.Neutral.Family.Display
open Matrix Quadratic
open scoped BigOperators MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
variable {C:Type*} [Fintype C] [DecidableEq C] {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]
  {A B:(c:C)→Operator (D c)} {F:Family A B} {L:F.Cover} {ha:∀c,(A c).PosDef} {hb:∀c,(B c).PosDef}
variable (G:Family.Display F L ha hb)

theorem code_budget (e:F.Edge) (x:G.Letter (F.source e)) :
    (∑y:G.Letter (F.target e),(G.code e x y)ᴴ*G.code e x y)=
      (G.U x)ᴴ*((F.edge e)ᴴ*F.edge e)*G.U x := by
  calc _=(G.U x)ᴴ*(F.edge e)ᴴ*(∑y:G.Letter (F.target e),G.U y*(G.U y)ᴴ)*F.edge e*G.U x := by
          simp only [code,Matrix.conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
       _=_ := by rw [G.U_resolve,Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem code_output (e:F.Edge) (y:G.Letter (F.target e)) (X:Operator (D (F.source e))) :
    (∑x:G.Letter (F.source e),G.code e x y*((G.U x)ᴴ*X*G.U x)*(G.code e x y)ᴴ)=
      (G.U y)ᴴ*(F.edge e*X*(F.edge e)ᴴ)*G.U y := by
  classical
  let T:=(G.U y)ᴴ*F.edge e
  have resolve : (∑x:G.Letter (F.source e),G.code e x y*(G.U x)ᴴ)=T := by
    calc _=T*(∑x:G.Letter (F.source e),G.U x*(G.U x)ᴴ) := by simp only [T,code,Matrix.mul_sum,Matrix.mul_assoc]
         _=_ := by rw [G.U_resolve,Matrix.mul_one]
  have hb' : (G.U y)ᴴ*(F.edge e*X*(F.edge e)ᴴ)*G.U y = T*X*Tᴴ := by
    simp only [T,Matrix.conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hb']
  by_cases ex:∃x:G.Letter (F.source e),G.code e x y≠0
  · obtain ⟨x,hx⟩:=ex
    have other (x':G.Letter (F.source e)) (hn:x'≠x) : G.code e x' y=0 := by
      by_contra hh; exact hn (G.unique_input e y x' x hh hx)
    have cut:T=G.code e x y*(G.U x)ᴴ := by
      rw [←resolve]
      apply Finset.sum_eq_single x
      · intro x' _ hn; simp [other x' hn]
      · simp
    rw [Finset.sum_eq_single x,cut]
    · simp only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    · intro x' _ hn; simp [other x' hn]
    · simp
  · have hz (x:G.Letter (F.source e)) : G.code e x y=0 := by simpa using (not_exists.mp ex x)
    have ht:T=0 := by rw [←resolve]; simp [hz]
    simp [hz,ht]

end Release007.Induction.Neutral.Family.Display
#print axioms Release007.Induction.Neutral.Family.Display.code_budget
#print axioms Release007.Induction.Neutral.Family.Display.code_output