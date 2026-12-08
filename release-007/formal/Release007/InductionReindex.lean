import Release007.InductionGradeTransport

/-! Natural alphabets and hypothesis subtypes, so the induction statement is
directly applicable to arbitrary actual retained finite row sets without silently
assuming a basis ordering, fixed labeling, or a different homogeneous map. -/
noncomputable section
namespace Release007.Graded
open scoped BigOperators Pointwise
open Module

variable {I J X Y Z W F G : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype F]
  [AddCommGroup G] [DecidableEq G]

def Flags.pullRows (H : Flags I G) (e : J→I) : Flags J G where
  count := H.count
  dim := H.dim
  dim_pos := H.dim_pos
  grade := H.grade
  block j := H.block (e j)
  faithful j := H.faithful (e j)
  normalized j := H.normalized (e j)

theorem quantum_restrict_rows (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G)
    (H : Flags I G) (t:G) (e : J→I) (h : quantumSector P Q a b H t) :
    quantumSector (P ∘ e) (Q ∘ e) a b (H.pullRows e) t := by
  obtain ⟨r,K,ht,he⟩ := h
  exact ⟨r,K,ht,fun j=>he (e j)⟩

theorem classical_restrict_rows (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G) (g:F→G)
    (R : Table I F) (t:G) (e : J→I) (h : classicalSector P Q a b g R t) :
    classicalSector (P ∘ e) (Q ∘ e) a b g (R ∘ e) t := by
  obtain ⟨K,ht,he⟩ := h
  exact ⟨K,ht,fun j=>he (e j)⟩

/-- Retaining states commutes with every part of an already-existing replacement;
the same B, finite helper labels, and sector kernels serve all retained states. -/
theorem selected_restrict_rows (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G)
    (H : Flags I G) (U : Set G) (e:J→I) (h : SelectedReplacement P Q a b H U) :
    SelectedReplacement (P ∘ e) (Q ∘ e) a b (H.pullRows e) U := by
  obtain ⟨B,hB,u,hu,hn,k,hk,g,R,hR,hRN,hg,hm,hc⟩ := h
  exact ⟨B,hB,u ∘ e,fun j=>hu (e j),fun j=>hn (e j),k,hk,g,R ∘ e,
    fun j=>hR (e j),fun j=>hRN (e j),hg,fun j=>hm (e j),
    fun t ht=>classical_restrict_rows _ _ _ _ _ _ _ e (hc t ht)⟩

def physicalOccEquiv (a:X→G) (g:F→G) (t:G) (e:Z≃X) :
    Occ (a ∘ e) g t ≃ Occ a g t where
  toFun z := ⟨(e z.val.1,z.val.2),z.property⟩
  invFun w := ⟨(e.symm w.val.1,w.val.2),by simpa only [Function.comp_apply,e.apply_symm_apply] using w.property⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv w := by apply Subtype.ext; simp

theorem quantum_reindex_letters (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G) (H : Flags I G)
    (t:G) (e:Z≃X) (f:W≃Y) (h : quantumSector P Q a b H t) :
    quantumSector (fun i=>P i ∘ e) (fun i=>Q i ∘ f) (a ∘ e) (b ∘ f) H t :=
  rawCP_reindex H _ _ _ _ h (physicalOccEquiv a H.grade t e) (physicalOccEquiv b H.grade t f)

theorem classical_reindex_letters (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G)
    (g:F→G) (R : Table I F) (t:G) (e:Z≃X) (f:W≃Y) (h : classicalSector P Q a b g R t) :
    classicalSector (fun i=>P i ∘ e) (fun i=>Q i ∘ f) (a ∘ e) (b ∘ f) g R t := by
  obtain ⟨K,hK,he⟩ := h
  let E := physicalOccEquiv a g t e
  let F := physicalOccEquiv b g t f
  refine ⟨fun z w=>K (E z) (F w),⟨fun z w=>hK.1 _ _,fun z=>(F.sum_comp (K (E z))).le.trans (hK.2 _)⟩,?_⟩
  intro i w
  let m := fun z:Occ a g t=>(P i z.val.1 * R i z.val.2)*K z (F w)
  exact (E.sum_comp m).trans (he i (F w))

theorem selected_reindex_letters (P : Table I X) (Q : Table I Y) (a:X→G) (b:Y→G) (H : Flags I G)
    (U:Set G) (e:Z≃X) (f:W≃Y) (h : SelectedReplacement P Q a b H U) :
    SelectedReplacement (fun i=>P i ∘ e) (fun i=>Q i ∘ f) (a ∘ e) (b ∘ f) H U := by
  obtain ⟨B,hB,u,hu,hn,k,hk,g,R,hR,hRN,hg,hm,hc⟩ := h
  exact ⟨B,hB,u,hu,hn,k,hk,g,R,hR,hRN,hg,hm,fun t ht=>classical_reindex_letters _ _ _ _ _ _ _ e f (hc t ht)⟩

/-- The full, native-alphabet version of the paper's IH (including all normalized
support/convolution assertions), without asserting the IH itself. -/
theorem selected_any_finite [Fintype I] [Nonempty X] [Nonempty Y]
    [Module.Finite ℤ G] [IsTorsionFree ℤ G]
    (ih : SelectedGradeStatement (Fintype.card I)) (P : Table I X) (Q : Table I Y)
    (a:X→G) (b:Y→G) (H : Flags I G) (U:Set G) (hp : Positive P) (hq : Positive Q)
    (hc : ∀t∈U,quantumSector P Q a b H t) : SelectedReplacement P Q a b H U := by
  classical
  let i := (Fintype.equivFin I).symm
  let x := (Fintype.equivFin X).symm
  let y := (Fintype.equivFin Y).symm
  have hh := selected_arbitrary_grade ih (Fintype.card_pos (α:=X)) (Fintype.card_pos (α:=Y))
    (fun j z=>P (i j) (x z)) (fun j w=>Q (i j) (y w)) (a ∘ x) (b ∘ y) (H.pullRows i) U
    (fun j z=>hp _ _) (fun j w=>hq _ _) (fun t ht=>quantum_reindex_letters _ _ _ _ _ _ x y
      (quantum_restrict_rows _ _ _ _ _ _ i (hc t ht)))
  have hA := selected_reindex_letters _ _ _ _ _ _ x.symm y.symm hh
  have hB := selected_restrict_rows _ _ _ _ _ _ i.symm hA
  have eqH : (H.pullRows i).pullRows i.symm = H := by
    cases H
    simp [Flags.pullRows,Function.comp_def]
  simp only [eqH,Function.comp_def,Equiv.apply_symm_apply] at hB
  exact hB

end Release007.Graded
#print axioms Release007.Graded.selected_any_finite
