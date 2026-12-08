import Release007.Mass
import Mathlib.Tactic.Abel

/-! §7.3 positive-pair neutral sectors. An elementary quadratic equality
criterion for every ACTUAL rectangular Kraus branch. It is proved by a finite
sum of positive weighted squared defects, without invoking any unformalized
Petz equality, holomorphic continuation, or equality under the reverse channel.
The ratios are generally nonnormal. -/
noncomputable section
namespace Release007.Induction.Quadratic
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {Z W V : Type*} [Fintype Z] [Fintype W] [Fintype V]
    {D : Z→Type*} {E : W→Type*} [∀z,Fintype (D z)] [∀w,Fintype (E w)]
    [∀z,DecidableEq (D z)] [∀w,DecidableEq (E w)]

abbrev KFamily (D : Z→Type*) (E : W→Type*) (V:Type*) :=
  (z:Z)→(w:W)→V→Matrix (E w) (D z) ℂ

def mapped (K : KFamily D E V) (B : (z:Z)→Operator (D z)) (w:W) :=
  ∑ z,∑ j,K z w j*B z*(K z w j)ᴴ

def tpFamily (K : KFamily D E V) := ∀z,(∑ w,∑ j,(K z w j)ᴴ*K z w j)=(1:Operator (D z))

theorem trace_budget (K : KFamily D E V) (hk : tpFamily K) (B : (z:Z)→Operator (D z)) :
    ∑ w,(mapped K B w).trace=∑ z,(B z).trace := by
  simp only [mapped,Matrix.trace_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = ∑ w,∑ j,((K z w j)ᴴ*K z w j*B z).trace := by
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_cycle _ _ _
    _ = ((∑ w,∑ j,(K z w j)ᴴ*K z w j)*B z).trace := by simp only [Matrix.sum_mul,Matrix.trace_sum]
    _ = _ := by rw [hk,Matrix.one_mul]

/-- Matrix variance gap at one output flag. Input "ratios" R satisfy R B =
B R*, and the two transported rows are B and R B. -/
theorem ratio_variance (K : KFamily D E V) (B R : (z:Z)→Operator (D z)) (C T : (w:W)→Operator (E w))
    (hbal : ∀z,R z*B z=B z*(R z)ᴴ)
    (hmass : ∀w,mapped K B w=C w)
    (hmap : ∀w,mapped K (fun z=>R z*B z) w=T w*C w)
    (htbal : ∀w,T w*C w=C w*(T w)ᴴ) (w : W) :
    (∑z,∑j,(T w*K z w j-K z w j*R z)*B z*(T w*K z w j-K z w j*R z)ᴴ) =
      mapped K (fun z=>R z*B z*(R z)ᴴ) w-T w*C w*(T w)ᴴ := by
  have hex (z:Z) (j:V) :
      (T w*K z w j-K z w j*R z)*B z*(T w*K z w j-K z w j*R z)ᴴ =
      (T w*(K z w j*B z*(K z w j)ᴴ))*(T w)ᴴ - T w*(K z w j*(R z*B z)*(K z w j)ᴴ) -
        (K z w j*(R z*B z)*(K z w j)ᴴ)*(T w)ᴴ + K z w j*(R z*B z*(R z)ᴴ)*(K z w j)ᴴ := by
    have hflip : B z*((R z)ᴴ*(K z w j)ᴴ)=(R z*B z)*(K z w j)ᴴ := by rw [← Matrix.mul_assoc,←hbal]
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    rw [hflip]
    simp only [Matrix.mul_assoc]
    abel
  simp_rw [hex]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [←Matrix.sum_mul,←Matrix.mul_sum]
  change T w*mapped K B w*(T w)ᴴ - T w*mapped K (fun z=>R z*B z) w -
    mapped K (fun z=>R z*B z) w*(T w)ᴴ + mapped K (fun z=>R z*B z*(R z)ᴴ) w=_
  rw [hmass,hmap,htbal]
  simp only [Matrix.mul_assoc]
  have hid : T w*(C w*(T w)ᴴ)=C w*((T w)ᴴ*(T w)ᴴ) := by rw [← Matrix.mul_assoc,htbal,Matrix.mul_assoc]
  rw [hid]
  abel

/-- Equality of ONE explicit total quadratic diagnostic forces exact algebraic
transport of the full, noncommuting ratios, individually at every branch. -/
theorem quadratic_equality_intertwines (K : KFamily D E V) (hk : tpFamily K)
    (B R : (z:Z)→Operator (D z)) (C T : (w:W)→Operator (E w)) (hb : ∀z,(B z).PosDef)
    (hbal : ∀z,R z*B z=B z*(R z)ᴴ) (hmass : ∀w,mapped K B w=C w)
    (hmap : ∀w,mapped K (fun z=>R z*B z) w=T w*C w) (htbal : ∀w,T w*C w=C w*(T w)ᴴ)
    (hq : (∑ z,(R z*B z*(R z)ᴴ).trace.re)=(∑ w,(T w*C w*(T w)ᴴ).trace.re)) :
    ∀z w j,T w*K z w j=K z w j*R z := by
  let Q := fun (z:Z) (w:W) (j:V)=>T w*K z w j-K z w j*R z
  let v := fun z w j=>((Q z w j)ᴴ*Q z w j*B z).trace.re
  have hv (z:Z) (w:W) (j:V) : 0≤v z w j := (Complex.nonneg_iff.mp
      (traceProduct_nonneg (hb z).posSemidef (posSemidef_conjTranspose_mul_self _))).1
  have hsum (w:W) : (∑z,∑j,v z w j) =
      (mapped K (fun z=>R z*B z*(R z)ᴴ) w).trace.re - (T w*C w*(T w)ᴴ).trace.re := by
    have h := congrArg (fun M:Operator (E w)=>M.trace.re) (ratio_variance K B R C T hbal hmass hmap htbal w)
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_sub,Complex.sub_re] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg Complex.re (Matrix.trace_mul_cycle _ _ _).symm
  have hz : (∑w,∑z,∑j,v z w j)=0 := by
    simp_rw [hsum]
    rw [Finset.sum_sub_distrib,←Complex.re_sum,trace_budget K hk,Complex.re_sum,hq,sub_self]
  have hn1 : ∀w,0≤∑z,∑j,v z w j := fun w=>Finset.sum_nonneg fun z _=>Finset.sum_nonneg fun j _=>hv z w j
  have hn2 (w:W) : ∀z,0≤∑j,v z w j := fun z=>Finset.sum_nonneg fun j _=>hv z w j
  intro z w j
  have z1 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _=>hn1 w)).mp hz w (Finset.mem_univ _)
  have z2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _=>hn2 w z)).mp z1 z (Finset.mem_univ _)
  have z3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hv z w j)).mp z2 j (Finset.mem_univ _)
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp ((re_traceProduct_zero_iff (hb z)
    (posSemidef_conjTranspose_mul_self _)).mp z3))

end Release007.Induction.Quadratic
#print axioms Release007.Induction.Quadratic.quadratic_equality_intertwines