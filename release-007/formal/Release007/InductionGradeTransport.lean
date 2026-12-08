import Release007.InductionForget
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The lattice-graded formulation really applies to the augmented charges:
finitely generated subgroups of real-coordinate grade spaces have abstract
integer coordinates. All selected-sector constraints, finite shift supports,
and row-specific grade probabilities are transported, not just the set of grades. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
open Induction Module

variable {I X Y F A G : Type*} [Fintype X] [Fintype Y] [Fintype F]
  [AddCommGroup A] [DecidableEq A] [AddCommGroup G] [DecidableEq G]

theorem flagSupport_comp (v : F→A) (φ : A→G) : flagSupport (φ ∘ v)=(flagSupport v).image φ := by
  classical
  rw [flagSupport,flagSupport,Finset.image_image]

theorem image_minkowski (S T : Finset A) (φ : A→+G) :
    (S+T).image φ=S.image φ+T.image φ := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨_,hu,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,hs,t,ht,rfl⟩ := Finset.mem_add.mp hu
    exact Finset.mem_add.mpr ⟨_,Finset.mem_image.mpr ⟨_,hs,rfl⟩,_,Finset.mem_image.mpr ⟨_,ht,rfl⟩,(map_add φ s t).symm⟩
  · intro h
    obtain ⟨_,hs,_,ht,rfl⟩ := Finset.mem_add.mp h
    obtain ⟨s,hss,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t,htt,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨s+t,Finset.mem_add.mpr ⟨s,hss,t,htt,rfl⟩,map_add φ s t⟩

def shiftEquiv (e : A ≃+ G) (T : Finset G) :
    {a : A // a∈T.image e.symm} ≃ {g : G // g∈T} where
  toFun z := ⟨e z,by
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp z.property
    rw [←he,e.apply_symm_apply];exact hg⟩
  invFun z := ⟨e.symm z,Finset.mem_image.mpr ⟨z.1,z.2,rfl⟩⟩
  left_inv z := Subtype.ext (e.symm_apply_apply _)
  right_inv z := Subtype.ext (e.apply_symm_apply _)

theorem flagMass_equiv (e : A≃+G) (v : F→A) (R : Table I F) (i:I) (t:A) :
    flagMass (e ∘ v) R i (e t) = flagMass v R i t := by
  classical
  unfold flagMass fiberMass
  exact Finset.sum_congr rfl fun x _ => by simp [Function.comp_apply]

/-- Selected replacement transports back over an additive equivalence in full,
including the probability attached to each individual shift in each hypothesis. -/
theorem selected_back_equiv (e : A≃+G) (P : Table I X) (Q : Table I Y) (a:X→A) (b:Y→A)
    (H : Flags I A) (U : Set A)
    (h : SelectedReplacement P Q (e ∘ a) (e ∘ b) (H.regrade e.toAddMonoidHom)
      {g|e.symm g∈U}) : SelectedReplacement P Q a b H U := by
  classical
  obtain ⟨T,hT,u,hu,hun,n,hn,γ,R,hR,hRn,hSup,hMass,hSec⟩ := h
  let S := T.image e.symm
  let k := shiftEquiv e T
  let u' := fun i (s:{a:A//a∈S})=>u i (k s)
  let γ' := e.symm ∘ γ
  refine ⟨S,hT.image _,u',fun i s=>hu i (k s),fun i=>(k.sum_comp (u i)).trans (hun i),
    n,hn,γ',R,hR,hRn,?_,?_,?_⟩
  · rw [flagSupport_comp,hSup]
    change (flagSupport (H.regrade e.toAddMonoidHom).grade + T).image e.symm.toAddMonoidHom = _
    rw [image_minkowski]
    have hh : (flagSupport (H.regrade e.toAddMonoidHom).grade).image e.symm=flagSupport H.grade := by
      rw [←flagSupport_comp]
      congr 1
      funext z
      exact e.symm_apply_apply _
    exact congrArg (·+S) hh
  · intro i t
    have hleft : flagMass γ' R i t=flagMass γ R i (e t) := by
      simpa only [γ',e.symm_apply_apply] using flagMass_equiv e.symm γ R i (e t)
    let M := fun z:{g:G//g∈T}=>u i z * flagMass (H.regrade e.toAddMonoidHom).grade
      (traceTable (H.regrade e.toAddMonoidHom)) i (e t-z.1)
    calc
      _ = ∑z,M z := hleft.trans (hMass i (e t))
      _ = ∑s,M (k s) := (k.sum_comp M).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        change u i (k s)*flagMass (e ∘ H.grade) (traceTable H) i (e t - e s.val) =
            u i (k s)*flagMass H.grade (traceTable H) i (t-s.val)
        rw [←map_sub,flagMass_equiv]
  · intro t ht
    have hh (v:G) (hv : e.symm v=t) : classicalSector P Q (e ∘ a) (e ∘ b) γ R v := by
      apply hSec
      intro s hs
      change e.symm (v-s)∈U
      rw [map_sub,hv]
      exact ht _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
    have hcoarse := classical_forget_grade P Q (e ∘ a) (e ∘ b) γ R e.symm.toAddMonoidHom t hh
    have hx : e.symm.toAddMonoidHom ∘ (e ∘ a) = a := funext fun x=>e.symm_apply_apply _
    have hy : e.symm.toAddMonoidHom ∘ (e ∘ b) = b := funext fun x=>e.symm_apply_apply _
    simpa only [hx,hy] using hcoarse

/-- No a-priori rationality/commensurability is needed for real auxiliary
heights. Their finite *integer span* is free over Z, not discretized in ℝ. -/
theorem generated_grade_equiv {M : Type*} [AddCommGroup M] [IsTorsionFree ℤ M]
    (S : Finset M) : ∃ k,Nonempty ((Submodule.span ℤ (S:Set M)) ≃+ Lattice k) := by
  let V := Submodule.span ℤ (S:Set M)
  haveI : Module.Finite ℤ V := inferInstanceAs (Module.Finite ℤ (Submodule.span ℤ (S:Set M)))
  obtain ⟨k,B⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=V)
  exact ⟨k,⟨B.equivFun.toAddEquiv⟩⟩

theorem selected_arbitrary_grade {n m l : ℕ} [Module.Finite ℤ A] [IsTorsionFree ℤ A]
    (ih : SelectedGradeStatement n) (hm : 0<m) (hl : 0<l)
    (P : Table (Fin n) (Fin m)) (Q : Table (Fin n) (Fin l)) (a : Fin m→A) (b : Fin l→A)
    (H : Flags (Fin n) A) (U : Set A) (hp : Positive P) (hq : Positive Q)
    (hc : ∀t∈U,quantumSector P Q a b H t) :
    SelectedReplacement P Q a b H U := by
  classical
  obtain ⟨k,B⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=A)
  let e : A ≃+ Lattice k := B.equivFun.toAddEquiv
  apply selected_back_equiv e P Q a b H U
  apply ih k m l hm hl _ _ _ _ _ _ hp hq
  intro t ht
  apply quantum_forget_grade P Q a b H e.toAddMonoidHom
  intro v hv
  apply hc
  change e.symm t∈U at ht
  change e v = t at hv
  simpa only [←hv,e.symm_apply_apply] using ht

end Release007.Graded
#print axioms Release007.Graded.generated_grade_equiv
#print axioms Release007.Graded.selected_arbitrary_grade