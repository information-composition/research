import Release007.InductionQuiver

/-! End-to-end simultaneous irreducible reduction of a heterogeneous family:
each old flag is resolved by concrete orthogonal isometries; every individual
rectangular arrow and its adjoint reduce on these same isometries; the only
reduced Hermitian arrow-conserved family on each component is scalar. -/
noncomputable section
namespace Release007.Induction
open Matrix FlagChart
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 600000
variable {C N:Type*} [Fintype C] [DecidableEq C] {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]

structure ArrowCover (s t:N→C) (M:(n:N)→Matrix (D (t n)) (D (s n)) ℂ) where
  idx:Type
  [finiteIdx:Fintype idx]
  size:idx→C→ℕ
  frame:(b:idx)→(c:C)→Matrix (D c) (Fin (size b c)) ℂ
  iso:∀b c,(frame b c)ᴴ*frame b c=1
  orth:∀b d c,b≠d→(frame b c)ᴴ*frame d c=0
  resolve:∀c,(∑b,frame b c*(frame b c)ᴴ)=1
  reduce:∀b n,M n*frame b (s n)=frame b (t n)*((frame b (t n))ᴴ*M n*frame b (s n))
  reduceStar:∀b n,(M n)ᴴ*frame b (t n)=frame b (s n)*((frame b (s n))ᴴ*(M n)ᴴ*frame b (t n))
  scalar:∀b,(∀(B:(c:C)→Operator (Fin (size b c))), (∀c,(B c).IsHermitian) →
    (∀n,B (t n)*((frame b (t n))ᴴ*M n*frame b (s n))=((frame b (t n))ᴴ*M n*frame b (s n))*B (s n)) →
    ∃r:ℂ,∀c,B c=r • (1:Operator (Fin (size b c))))
attribute [instance] ArrowCover.finiteIdx

theorem exists_arrowCover [Nonempty (Σc,D c)] (s t:N→C) (M:(n:N)→Matrix (D (t n)) (D (s n)) ℂ) :
    Nonempty (ArrowCover s t M) := by
  classical
  let k:=Fintype.card (Σc,D c)
  let J:= (sigmaChart C D).reindex (Fintype.equivFin (Σc,D c)).symm
  let P:=J.arrows s t M
  obtain ⟨L⟩:=simultaneous_irreducible k Fintype.card_pos P (arrows_closed J s t M)
  let H (b:L.idx) : Cut J (L.frame b) := Classical.choice (exists_cut J (L.frame b) (L.iso b)
    (fun c=>L.intertwine (.inl c) b))
  have cross (b d:L.idx) (c:C) (hne:b≠d) : ((H b).original c)ᴴ*(H d).original c=0 := by
    let B:=H b
    let E:=H d
    calc _=(J.inc c*B.original c)ᴴ*(J.inc c*E.original c) := by
           simp only [B,E,Matrix.conjTranspose_mul,Matrix.mul_assoc,
             ←Matrix.mul_assoc (J.inc c)ᴴ (J.inc c) _,J.gram,Matrix.one_mul]
         _=(B.chart.inc c)ᴴ*((L.frame b)ᴴ*L.frame d)*E.chart.inc c := by
           rw [←B.square,←E.square]; simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
         _=0 := by rw [L.orth b d hne,Matrix.mul_zero,Matrix.zero_mul]
  have tot (c:C) : (∑b,(H b).original c*((H b).original c)ᴴ)=1 := by
    simp_rw [Cut.localProj]
    calc _=(J.inc c)ᴴ*(∑b,L.frame b*(L.frame b)ᴴ)*J.inc c := by simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
         _=1 := by rw [L.resolve,Matrix.mul_one,J.gram]
  refine ⟨⟨L.idx,fun b=>(H b).size,fun b=>(H b).original,fun b=>(H b).iso,cross,tot,?_,?_,?_⟩⟩
  · intro b n
    exact (H b).reduces (M n) (L.intertwine (.inr (.inl n)) b)
  · intro b n
    exact (H b).reduces (M n)ᴴ (L.intertwine (.inr (.inr n)) b)
  · intro b B hb hm
    haveI:Nonempty (Fin (L.dim b)):=⟨⟨0,L.dim_pos b⟩⟩
    exact (H b).conserved_scalar s t M (L.irred b) B hb hm

end Release007.Induction
#print axioms Release007.Induction.exists_arrowCover