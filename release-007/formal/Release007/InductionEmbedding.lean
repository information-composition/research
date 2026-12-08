import Release007.InductionReindex
import Release007.InductionTiltedProjection

/-! Only the finite set of grades appearing in the physical/quantum inputs
needs integer coordinates. Internal cuts, real log ratios, and exterior heights
can therefore live in an arbitrary torsion-free additive ambient group, without
a discreteness, commensurability, countability or finite-generation assumption
on that whole ambient group. The replacement still works on the specified
selection in the *original* ambient group. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
open Induction Module

variable {I X Y F A G : Type*} [Fintype X] [Fintype Y] [Fintype F]
  [AddCommGroup A] [DecidableEq A] [AddCommGroup G] [DecidableEq G]

theorem gradePoly_relabel {J : Type*} [Fintype J] (g:F→A) (v:F→ℝ) (e:J≃F) :
    gradePoly (g ∘ e) (v ∘ e) = gradePoly g v :=
  e.sum_comp (fun z=>AddMonoidAlgebra.single (g z) (v z))

theorem mass_convolution_iff (H : Flags I A) (T : Finset A) (u : Table I {a//a∈T})
    (g : F→A) (R : Table I F) (i:I) :
    (∀t,flagMass g R i t=paddedMass H T u i t) ↔
      gradePoly g (R i) = gradePoly H.grade (traceTable H i)*gradePoly Subtype.val (u i) := by
  have hh (t:A) : (gradePoly H.grade (traceTable H i)*gradePoly Subtype.val (u i)) t=paddedMass H T u i t := by
    rw [poly_shift_mix]
    exact Finset.sum_congr rfl fun z _=>congrArg (u i z*·) (gradePoly_fiberMass H.grade (traceTable H i) _)
  constructor
  · intro h
    apply Finsupp.ext
    intro t
    exact (gradePoly_fiberMass g (R i) t).trans ((h t).trans (hh t).symm)
  · intro h t
    exact (gradePoly_fiberMass g (R i) t).symm.trans ((congrArg (fun p:AddMonoidAlgebra ℝ A=>p t) h).trans (hh t))

def imageLabels (φ : A→+G) (hφ : Function.Injective φ) (T : Finset A) :
    {a:A//a∈T} ≃ {g:G//g∈T.image φ} := by
  let f := fun z:{a:A//a∈T} => (⟨φ z.1,Finset.mem_image.mpr ⟨z.1,z.2,rfl⟩⟩ : {g:G//g∈T.image φ})
  let h1 : Function.Injective f := fun _ _ hh=>Subtype.ext (hφ (congrArg Subtype.val hh))
  have h2 : Function.Surjective f := by
    intro w
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp w.2
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  exact Equiv.ofBijective f ⟨h1,h2⟩

theorem selected_push_embedding (φ : A→+G) (hφ : Function.Injective φ)
    (P : Table I X) (Q : Table I Y) (a:X→A) (b:Y→A) (H : Flags I A) (U : Set G)
    (h : SelectedReplacement P Q a b H (φ ⁻¹' U)) :
    SelectedReplacement P Q (φ ∘ a) (φ ∘ b) (H.regrade φ) U := by
  classical
  obtain ⟨T,hT,u,hu,hun,n,hn,γ,R,hR,hRn,hSup,hMass,hSec⟩ := h
  let S := T.image φ
  let e := imageLabels φ hφ T
  let u' := fun i (s:{g:G//g∈S})=>u i (e.symm s)
  refine ⟨S,hT.image _,u',fun i s=>hu i (e.symm s),fun i=>(e.symm.sum_comp (u i)).trans (hun i),
    n,hn,φ ∘ γ,R,hR,hRn,?_,?_,?_⟩
  · rw [flagSupport_comp,hSup,image_minkowski]
    change _=flagSupport (φ ∘ H.grade)+S
    rw [flagSupport_comp]
  · intro i
    apply (mass_convolution_iff (H.regrade φ) S u' (φ ∘ γ) R i).mpr
    have h := congrArg (charProj φ (0:A→+ℝ)) ((mass_convolution_iff H T u γ R i).mp (hMass i))
    simp only [map_mul,charProj_gradePoly,AddMonoidHom.zero_apply,Real.exp_zero,one_mul] at h
    have hLab : gradePoly (φ ∘ (Subtype.val:{a:A//a∈T}→A)) (u i) =
        gradePoly Subtype.val (u' i) := by
      symm
      have hh := gradePoly_relabel (φ ∘ (Subtype.val:{a:A//a∈T}→A)) (u i) e.symm
      have he' : (φ ∘ (Subtype.val:{a:A//a∈T}→A)) ∘ e.symm = Subtype.val := by
        funext s
        exact congrArg Subtype.val (e.apply_symm_apply s)
      rwa [he'] at hh
    exact h.trans (congrArg (gradePoly (φ ∘ H.grade) (traceTable H i)*·) hLab)
  · intro t ht
    apply classical_forget_grade
    intro v hv
    apply hSec
    intro z hz
    change φ (v-z)∈U
    rw [map_sub,hv]
    exact ht _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)

def liftedOcc (φ : A→+G) (hφ : Function.Injective φ) (a : X→A) (g:F→A) (t : A) :
    Occ a g t ≃ Occ (φ ∘ a) (φ ∘ g) (φ t) where
  toFun z := ⟨z.1,(map_add φ _ _).symm.trans (congrArg φ z.property)⟩
  invFun w := ⟨w.1,hφ ((map_add φ _ _).trans w.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem quantum_lift_embedding (φ : A→+G) (hφ : Function.Injective φ)
    (P : Table I X) (Q : Table I Y) (a:X→A) (b:Y→A) (H : Flags I A) (t:A)
    (h : quantumSector P Q (φ ∘ a) (φ ∘ b) (H.regrade φ) (φ t)) :
    quantumSector P Q a b H t := rawCP_reindex _ _ _ _ _ h (liftedOcc φ hφ a H.grade t) (liftedOcc φ hφ b H.grade t)

def Flags.withGrades (H : Flags I G) (g : Fin H.count→A) : Flags I A where
  count := H.count
  dim := H.dim
  dim_pos := H.dim_pos
  grade := g
  block := H.block
  faithful := H.faithful
  normalized := H.normalized

/-- Honest finite-generation reduction without requiring the input's infinitely
many possible *ambient* grades to lie in a chosen lattice. -/
theorem selected_torsionfree [Fintype I] [Nonempty X] [Nonempty Y] [IsTorsionFree ℤ G]
    (ih : SelectedGradeStatement (Fintype.card I)) (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G)
    (H : Flags I G) (U:Set G) (hp : Positive P) (hq : Positive Q)
    (hc : ∀t∈U,quantumSector P Q a b H t) : SelectedReplacement P Q a b H U := by
  classical
  let D := flagSupport a ∪ flagSupport b ∪ flagSupport H.grade
  let V := Submodule.span ℤ (D:Set G)
  let φ := V.subtype.toAddMonoidHom
  have hinj : Function.Injective φ := Subtype.val_injective
  let aa := fun x=> (⟨a x,Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)))⟩ : V)
  let bb := fun y=> (⟨b y,Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)))⟩ : V)
  let gg := fun c=> (⟨H.grade c,Submodule.subset_span (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩))⟩ : V)
  let F := H.withGrades gg
  haveI : Module.Finite ℤ V := inferInstanceAs (Module.Finite ℤ (Submodule.span ℤ (D:Set G)))
  have hu (t:V) (ht : φ t∈U) : quantumSector P Q aa bb F t :=
    quantum_lift_embedding φ hinj P Q aa bb F t (hc _ ht)
  exact selected_push_embedding φ hinj P Q aa bb F U
    (selected_any_finite ih P Q aa bb F (φ ⁻¹' U) hp hq hu)

end Release007.Graded
#print axioms Release007.Graded.selected_torsionfree
