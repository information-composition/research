import Mathlib.Analysis.CStarAlgebra.Matrix
import Release007.InductionRefinement
import Release007.InductionMomentSupport
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Tactic.Ring

/-! §7.3 raw, unnormalized Umegaki entropy in physical/quantum Cartesian
blocks. Physical neutrality and matched per-flag anchor masses force exact
aggregate KL equality, also for blocks obtained from arbitrary reductions. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 600000

variable {D I X Y G : Type*} [Fintype D] [DecidableEq D]

def rawKL (A B : Operator D) : ℝ := (A*(CFC.log A-CFC.log B)).trace.re

theorem rawKL_scaled (A B : Operator D) (ha : A.PosDef) (hb : B.PosDef)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    rawKL (p • A) (q • B) = p * Real.log (p/q) * A.trace.re + p*rawKL A B := by
  unfold rawKL
  rw [CFC.log_smul' A hp ha.isStrictlyPositive,CFC.log_smul' B hq hb.isStrictlyPositive,
    Real.log_div hp.ne' hq.ne']
  simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_add,
    Complex.smul_re,Complex.sub_re,Complex.add_re,smul_eq_mul]
  ring

theorem occ_sum_flag {F : Type*} [Fintype F] [Fintype X] [AddCommGroup G] [DecidableEq G]
    (a : X→G) (g : F→G) (t : G) (V : X→F→ℝ) :
    (∑ z:Occ a g t,V z.1.1 z.1.2) = ∑ f,∑ x, if a x=t-g f then V x f else 0 := by
  classical
  have hsub : (∑ z : Occ a g t,V z.1.1 z.1.2) =
      ∑ z : X×F,if a z.1+g z.2=t then V z.1 z.2 else 0 := by
    let s := (Finset.univ : Finset (X×F))
    let p := fun z : X×F => a z.1+g z.2=t
    have hh := Finset.sum_subtype_eq_sum_filter (s:=s) (fun z:X×F=>V z.1 z.2) (p:=p)
    simpa [s,p,Finset.sum_filter] using hh
  rw [hsub,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro x _
  simp only [eq_sub_iff_add_eq]

def sectorKL [Fintype X] [AddCommGroup G] [DecidableEq G] (P : Table I X) (a : X→G)
    (H : Flags I G) (i j : I) (t : G) : ℝ :=
  ∑ z:Occ a H.grade t,rawKL (P i z.1.1 • H.block i z.1.2) (P j z.1.1 • H.block j z.1.2)

theorem sectorKL_expand [Fintype X] [AddCommGroup G] [DecidableEq G] (P : Table I X) (a : X→G)
    (H : Flags I G) (hp : Positive P) (i j : I) (t : G) :
    sectorKL P a H i j t = ∑ c : Fin H.count,
      ((Induction.fiberMass (fun x=>P i x*Induction.logRatio (P i) (P j) x) a (t-H.grade c))*
        traceTable H i c +
      (Induction.fiberMass (P i) a (t-H.grade c))*rawKL (D:=Fin (H.dim c)) (H.block i c) (H.block j c)) := by
  classical
  unfold sectorKL
  rw [occ_sum_flag (V:=fun (x:X) (c:Fin H.count)=>rawKL (D:=Fin (H.dim c)) (P i x • H.block i c) (P j x • H.block j c))]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Induction.fiberMass,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hh : a x=t-H.grade c
  · simp only [if_pos hh]
    exact rawKL_scaled _ _ (H.faithful i c) (H.faithful j c) _ _ (hp i x) (hp j x)
  · simp [hh]

theorem subtype_fiberMass {Z : Type*} [Fintype Z] [DecidableEq G] (k: Z→G) (v:Z→ℝ) (q : G) :
    (∑z:{u:Z//k u=q},v z.1) = Induction.fiberMass v k q := by
  have hh := Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset Z)) v (p:=fun z=>k z=q)
  simp only [Finset.sum_filter] at hh
  have ht : (∑z:{u:Z//k u=q},v z.1) = ∑ z,if k z=q then v z else 0 := by simpa using hh
  apply ht.trans
  unfold Induction.fiberMass
  exact Finset.sum_congr rfl fun x _=>by by_cases h:k x=q <;> simp [h]

/-- At a factorwise neutral sector, equal per-physical-grade weighted likelihood
atoms give equality of the *actual* aggregate quantum KL, for any raw faithful
helper. The anchor is the first row, so atomic neutrality gives its mass too. -/
theorem sectorKL_of_neutral [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
    (P : Table I X) (Q : Table I Y) (a : X→G) (b : Y→G) (H : Flags I G)
    (hp : Positive P) (hq : Positive Q) (i j : I) (t : G)
    (hn : ∀ c,∀ v:ℝ,
      Induction.fiberMass (fun x: {x:X//a x=t-H.grade c} => P i x.1)
        (fun x=>Induction.logRatio (P i) (P j) x.1) v =
      Induction.fiberMass (fun y: {y:Y//b y=t-H.grade c} => Q i y.1)
        (fun y=>Induction.logRatio (Q i) (Q j) y.1) v) :
    sectorKL P a H i j t = sectorKL Q b H i j t := by
  classical
  rw [sectorKL_expand P a H hp,sectorKL_expand Q b H hq]
  apply Finset.sum_congr rfl
  intro c _
  have test (f : ℝ→ℝ) :
      Induction.fiberMass (fun x=>f (Induction.logRatio (P i) (P j) x)*P i x) a (t-H.grade c) =
      Induction.fiberMass (fun y=>f (Induction.logRatio (Q i) (Q j) y)*Q i y) b (t-H.grade c) := by
    have h := Induction.eq_sum_test_of_fiberMass _ _ _ _ (hn c) f
    calc
      _ = _ := (subtype_fiberMass a (fun x=>f (Induction.logRatio (P i) (P j) x)*P i x) _).symm
      _ = _ := h
      _ = _ := subtype_fiberMass b (fun y=>f (Induction.logRatio (Q i) (Q j) y)*Q i y) _
  have hm := test (fun _=>1)
  have hl := test id
  simp only [one_mul] at hm
  simp only [id_eq,mul_comm] at hl
  rw [hm,hl]

end Release007.Graded
#print axioms Release007.Graded.rawKL_scaled
#print axioms Release007.Graded.sectorKL_of_neutral