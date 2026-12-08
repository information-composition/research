import Release007.InductionQuantumSpectator
import Release007.InductionHeights

/-! §§6.3 & 7.2, actual helper-side dummy padding. We construct literal
normalized positive quantum matrices, prove exact grade-mass convolution, and
give genuine heterogeneous Kraus converters in precisely the universally eroded
selection even when several dummy labels project to the same grade. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped ComplexOrder BigOperators Pointwise

variable {I G X Y S : Type*} [Fintype S] [AddCommGroup G]

def padEquiv (H : Flags I G) (S : Type*) [Fintype S] :=
  (Fintype.equivFin (Fin H.count × S)).symm

def padFlags (H : Flags I G) (d : S→G) (V : Table I S) (hv : Positive V) (hn : Normalized V) :
    Flags I G where
  count := Fintype.card (Fin H.count × S)
  dim c := H.dim ((padEquiv H S c).1)
  dim_pos c := H.dim_pos _
  grade c := H.grade ((padEquiv H S c).1)+d ((padEquiv H S c).2)
  block i c := (V i ((padEquiv H S c).2) : ℂ) • H.block i ((padEquiv H S c).1)
  faithful i c := (H.faithful i _).smul (Complex.zero_lt_real.mpr (hv i _))
  normalized i := by
    let e := padEquiv H S
    let m := fun z:Fin H.count×S => V i z.2*(H.block i z.1).trace.re
    calc
      _ = ∑ c,m (e c) := by simp [m,e,trace_smul,smul_eq_mul]
      _ = ∑ z,m z := e.sum_comp m
      _ = 1 := by
        simp only [Fintype.sum_prod_type,m,←Finset.sum_mul,hn i,one_mul,H.normalized]

theorem padFlags_trace (H : Flags I G) (d : S→G) (V : Table I S)
    (hv : Positive V) (hn : Normalized V) (i : I) (z : Fin (padFlags H d V hv hn).count) :
    traceTable (padFlags H d V hv hn) i z =
      traceTable H i (padEquiv H S z).1 * V i (padEquiv H S z).2 := by
  simp [traceTable,padFlags,Matrix.trace_smul,smul_eq_mul,mul_comm]

theorem padFlags_trace_poly (H : Flags I G) (d : S→G) (V : Table I S)
    (hv : Positive V) (hn : Normalized V) (i : I) :
    Induction.gradePoly (padFlags H d V hv hn).grade (traceTable (padFlags H d V hv hn) i) =
      Induction.gradePoly H.grade (traceTable H i)*Induction.gradePoly d (V i) := by
  classical
  let e := padEquiv H S
  let m := fun z:Fin H.count×S => AddMonoidAlgebra.single (H.grade z.1+d z.2) (traceTable H i z.1*V i z.2)
  calc
    _ = ∑ c,m (e c) := by unfold Induction.gradePoly; simp only [padFlags_trace]; rfl
    _ = ∑ z,m z := e.sum_comp m
    _ = _ := Induction.gradePoly_mul .. 

theorem gradePoly_fiberMass [DecidableEq G] {F : Type*} [Fintype F] (k : F→G) (v : F→ℝ) (y : G) :
    Induction.gradePoly k v y=Induction.fiberMass v k y := by
  rw [Induction.gradePoly_coeff,Induction.fiberMass]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : k x=y <;> simp [h]

theorem padFlags_grade_mass [DecidableEq G] (H : Flags I G) (d : S→G) (V : Table I S)
    (hv : Positive V) (hn : Normalized V) (i : I) (t : G) :
    flagMass (padFlags H d V hv hn).grade (traceTable (padFlags H d V hv hn)) i t =
      ∑ s,V i s*flagMass H.grade (traceTable H) i (t-d s) := by
  classical
  have hh := congrArg (fun p:AddMonoidAlgebra ℝ G => p t) (padFlags_trace_poly H d V hv hn i)
  have he := Induction.poly_shift_mix (Induction.gradePoly H.grade (traceTable H i)) d (V i) t
  calc
    _ = _ := (gradePoly_fiberMass (padFlags H d V hv hn).grade (traceTable (padFlags H d V hv hn) i) t).symm
    _ = _ := hh.trans he
    _ = _ := Finset.sum_congr rfl fun s _ => congrArg (V i s*·) (gradePoly_fiberMass H.grade (traceTable H i) (t-d s))

theorem padFlags_support [DecidableEq G] (H : Flags I G) (d : S→G) (V : Table I S)
    (hv : Positive V) (hn : Normalized V) :
    flagSupport (padFlags H d V hv hn).grade = flagSupport H.grade + flagSupport d := by
  classical
  let e := padEquiv H S
  ext t
  constructor
  · rintro ht
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_add.mpr ⟨_,Finset.mem_image.mpr ⟨(e c).1,Finset.mem_univ _,rfl⟩,
      _,Finset.mem_image.mpr ⟨(e c).2,Finset.mem_univ _,rfl⟩,rfl⟩
  · rintro ht
    obtain ⟨_,ha,_,hb,rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨e.symm (c,s),Finset.mem_univ _,?_⟩
    change H.grade (e (e.symm (c,s))).1+d (e (e.symm (c,s))).2=_
    rw [e.apply_symm_apply]

def padOcc (a : X → G) (H : Flags I G) (d : S→G) (V : Table I S)
    (hv : Positive V) (hn : Normalized V) (t : G) :
    Occ a (padFlags H d V hv hn).grade t ≃ Occ (fun z:X×S=>a z.1+d z.2) H.grade t where
  toFun z := ⟨((z.1.1,(padEquiv H S z.1.2).2),(padEquiv H S z.1.2).1),by
    calc
      _=a z.1.1+(H.grade ((padEquiv H S z.1.2).1)+d ((padEquiv H S z.1.2).2)) := by simp [add_assoc,add_comm,add_left_comm]
      _=t := z.property⟩
  invFun z := ⟨(z.1.1.1,(padEquiv H S).symm (z.1.2,z.1.1.2)),by
    change a z.1.1.1+(H.grade ((padEquiv H S) ((padEquiv H S).symm _)).1+
      d ((padEquiv H S) ((padEquiv H S).symm _)).2)=t
    rw [Equiv.apply_symm_apply]
    calc
      _=a z.1.1.1+d z.1.1.2+H.grade z.1.2 := by abel
      _=t := z.property⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

/-- Padding the *helper itself* by a scalar dummy. This is stronger than tensoring
the physical table alone: the new normalized quantum matrices are scaled while
the raw physical weights are unchanged. -/
theorem padFlags_channel [Fintype X] [Fintype Y] [DecidableEq G] [DecidableEq S]
    (P : Table I X) (Q : Table I Y) (a : X→G) (b : Y→G) (H : Flags I G)
    (d : S→G) (V : Table I S) (hv : Positive V) (hn : Normalized V) (U : Set G)
    (h : ∀t∈U,quantumSector P Q a b H t) :
    ∀t∈Induction.erosion U (flagSupport d),quantumSector P Q a b (padFlags H d V hv hn) t := by
  intro t ht
  let D := padFlags H d V hv hn
  let e := padOcc a H d V hv hn t
  let f := padOcc b H d V hv hn t
  have hq := quantum_spectator_erosion P Q a b H d V U h t ht
  have hraw := rawCP_reindex H _ _ _ _ hq e f
  change HasRawCP H (fun z:Occ a D.grade t => (padEquiv H S z.1.2).1)
    (fun w:Occ b D.grade t => (padEquiv H S w.1.2).1)
    (fun i z=>P i z.1.1*V i (padEquiv H S z.1.2).2)
    (fun i w=>Q i w.1.1*V i (padEquiv H S w.1.2).2) at hraw
  obtain ⟨r,K,hk,he⟩ := hraw
  refine ⟨r,K,hk,?_⟩
  intro i w
  have hh := he i w
  change (∑ z : Occ a D.grade t,∑ j,(P i z.1.1:ℂ) •
    (K z w j*((V i (padEquiv H S z.1.2).2 : ℂ) • H.block i (padEquiv H S z.1.2).1)*
      (K z w j)ᴴ)) =
    (Q i w.1.1:ℂ) • ((V i (padEquiv H S w.1.2).2 : ℂ) • H.block i (padEquiv H S w.1.2).1)
  change (∑ z : Occ a D.grade t,∑ j,((P i z.1.1 * V i (padEquiv H S z.1.2).2:ℝ):ℂ) •
    (K z w j*H.block i (padEquiv H S z.1.2).1*(K z w j)ᴴ)) =
    ((Q i w.1.1 * V i (padEquiv H S w.1.2).2:ℝ):ℂ) • H.block i (padEquiv H S w.1.2).1 at hh
  simpa only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.ofReal_mul] using hh

end Release007.Graded
#print axioms Release007.Graded.padFlags_grade_mass
#print axioms Release007.Graded.padFlags_channel