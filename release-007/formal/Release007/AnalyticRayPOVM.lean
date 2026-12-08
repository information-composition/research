import Release007.AnalyticExteriorRate
/-! # A genuine finite rank-one POVM augmenting any finite list of rays

Instead of leaving a single opaque remainder, diagonalize the remainder. Every
new atom is then also a ray, so its tropical score is automatically bounded by
the genuine quantum maximum. The resulting weighted ray family is an actual
resolution of the identity, not just an approximation to trace masses. -/
noncomputable section
set_option maxHeartbeats 1400000
open Matrix Unitary Set
open scoped BigOperators MatrixOrder ComplexOrder
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

def rayAtom (v : I→ℂ) : Mat I := Matrix.vecMulVec v (star v)
theorem rayAtom_psd (v : I→ℂ) : (rayAtom v).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v

theorem rayAtom_trace (A : Mat I) (v : I→ℂ) : ((rayAtom v)*A).trace.re=rayValue A v := by
  simp only [rayAtom,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,vecMulVec_apply,Pi.star_apply,
    Complex.re_sum,rayValue,dotProduct,mulVec,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  congr 1;ring

def unitColumn (U : unitary (Mat I)) (j : I) : UnitRay I :=
  ⟨(U:Mat I)*ᵥ(Pi.single j (1:ℂ)),(ray_unitary _ _).trans (ray_single_mass j)⟩
@[simp] theorem unitColumn_entry (U : unitary (Mat I)) (j i : I) :
    (unitColumn U j : I→ℂ) i=(U:Mat I) i j := by
  change ((U:Mat I)*ᵥ(Pi.single j (1:ℂ))) i=_
  simp [mulVec_single_one]

theorem weighted_columns (U : unitary (Mat I)) (a : I→ℝ) :
    ∑j,a j • rayAtom (unitColumn U j)=conjStarAlgAut ℂ (Mat I) U (diagonalPencil a) := by
  ext i k
  simp only [Matrix.sum_apply,Matrix.smul_apply,rayAtom,vecMulVec_apply,Pi.star_apply,unitColumn_entry,
    conjStarAlgAut_apply,diagonalPencil,Matrix.mul_apply,Matrix.mul_diagonal,
    Matrix.star_apply,Complex.real_smul,smul_eq_mul]
  apply Finset.sum_congr rfl;intro j _
  simp [Matrix.diagonal_apply];ring

/-- A finite rank-one POVM, with weights strictly positive and effects summing
to the identity. The sum is operator equality, not merely trace equality. -/
structure RayPOVM (I O : Type*) [Fintype I] [DecidableEq I] [Fintype O] where
  vec : O→UnitRay I
  weight : O→ℝ
  pos : ∀o,0<weight o
  complete : ∑o,weight o • rayAtom (vec o)=(1:Mat I)

variable {O : Type*} [Fintype O]
def RayPOVM.row (D : RayPOVM I O) (A : Mat I) (o : O) := D.weight o*rayValue A (D.vec o)
theorem RayPOVM.row_pos (D : RayPOVM I O) {A : Mat I} (ha : A.PosDef) (o : O) :
    0<D.row A o := mul_pos (D.pos o) (ray_pos ha _)
theorem RayPOVM.row_mass (D : RayPOVM I O) (A : Mat I) : ∑o,D.row A o=A.trace.re := by
  have h := congrArg (fun T : Mat I=>(T*A).trace.re) D.complete
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,
    Complex.real_smul,smul_eq_mul,Complex.re_ofReal_mul,rayAtom_trace,one_mul] at h
  exact h

/-- Complete a prescribed finite ray list to a finite POVM. Every ray in the
original list remains as a positive atom, including repeated rays. -/
def completeRays {G : Type*} [Fintype G] (g : G→UnitRay I) : RayPOVM I (G⊕I) := by
  classical
  let S : Mat I := ∑k,rayAtom (g k)
  have hs : S.IsHermitian := by
    apply Matrix.IsHermitian.ext;intro i j
    simp only [S,Matrix.sum_apply,star_sum,rayAtom,vecMulVec_apply,Pi.star_apply,StarMul.star_mul,star_star]
  let eig := hs.eigenvalues; let V := hs.eigenvectorUnitary
  let a : ℝ := 1+∑i,|eig i|
  have ha : 0<a := by dsimp only [a]; linarith [Finset.sum_nonneg (fun i (_ : i∈Finset.univ)=>abs_nonneg (eig i))]
  have hlt (i : I) : eig i<a := by
    have h := Finset.single_le_sum (fun j (_ : j∈Finset.univ)=>abs_nonneg (eig j)) (Finset.mem_univ i)
    dsimp only [a];linarith [le_abs_self (eig i)]
  let v : G⊕I→UnitRay I := Sum.elim g (unitColumn V)
  let w : G⊕I→ℝ := Sum.elim (fun _=>1/a) (fun i=>(a-eig i)/a)
  refine ⟨v,w,fun o=>?_,?_⟩
  · cases o with
    | inl k => exact one_div_pos.mpr ha
    | inr i => exact div_pos (sub_pos.mpr (hlt i)) ha
  · simp only [Fintype.sum_sum_type,v,w,Sum.elim_inl,Sum.elim_inr]
    have hbase : ∑j,rayAtom (unitColumn V j)=(1:Mat I) := by
      simpa [diagonalPencil] using weighted_columns V (fun _=>1)
    have hs' : ∑j,eig j • rayAtom (unitColumn V j)=S :=
      (weighted_columns V eig).trans hs.spectral_theorem.symm
    have hrem : ∑j,(a-eig j) • rayAtom (unitColumn V j)=a • (1:Mat I)-S := by
      simp only [sub_smul,Finset.sum_sub_distrib,←Finset.smul_sum,hbase,hs']
    simp_rw [show ∀i,(a-eig i)/a=(1/a)*(a-eig i) by intro i;ring,SemigroupAction.mul_smul]
    rw [←Finset.smul_sum,←Finset.smul_sum,hrem]
    change (1/a) • S+(1/a) • (a • (1:Mat I)-S)=1
    rw [←smul_add,add_sub_cancel,←SemigroupAction.mul_smul]
    simp [ha.ne']
#print axioms rayAtom_trace
#print axioms weighted_columns
#print axioms RayPOVM.row_mass
#print axioms completeRays
end Release007.Analytic.QuantumHinge