import Release007.HarmonicLevelLabels
import Release007.HarmonicAnchorProjection
import Release007.HarmonicRealizedLevel
/-! # The true active-height occurrence type is exactly the original prefix incidences -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X:Type} [Fintype J] [DecidableEq J]
  {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

abbrev PrefixChoice.localMemory (S:PrefixChoice H row ap d u) (src:X→Fin H.count) := fun x=>S.memory (src x)
abbrev PrefixChoice.Local (S:PrefixChoice H row ap d u) (src:X→Fin H.count) :=
  (x:X) × Fin (S.tree (src x)).cells.length
abbrev PrefixChoice.localCell (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (z:S.Local src) : S.Cell := ⟨src z.1,z.2⟩
abbrev PrefixChoice.localFlag (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (z:S.Local src) :
    Fin S.prefixGraded.count := Fintype.equivFin S.Cell (S.localCell src z)
abbrev PrefixChoice.LabelledLevel (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ) :=
  {z:S.Local src//(S.cell (S.localCell src z)).height=intrinsic p row ap u z.1 v}
abbrev PrefixChoice.ActiveLevel (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ) :=
  {x:X//0<(levelCell (S.localMemory src) p x v).size}

theorem PrefixChoice.level_ident (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ)
    (z:S.LabelledLevel src p v) :
    levelCell (S.localMemory src) p z.val.1 v=S.cell (S.localCell src z.val) := by
  change (S.tree (src z.val.1)).atLevel (intrinsic p row ap u z.val.1 v)=_
  rw [←z.property]
  apply PrefixTree.atLevel_of_mem
  exact List.get_mem ..

theorem PrefixChoice.level_exists_label (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ)
    (x:S.ActiveLevel src p v) : ∃k:Fin (S.tree (src x.val)).cells.length,
      ((S.tree (src x.val)).cells.get k).height=intrinsic p row ap u x.val v := by
  let t:=S.tree (src x.val)
  let h:=intrinsic p row ap u x.val v
  rcases t.level_alternative h with hn|⟨hm,hh⟩
  · have hp:0<(t.atLevel h).size:=x.property
    rw [hn] at hp; exact (Nat.not_lt_zero _ hp).elim
  · obtain ⟨k,hk⟩:=List.get_of_mem hm
    exact ⟨k,(congrArg PrefixCell.height hk).trans hh⟩

def PrefixChoice.labelsEquiv (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ) :
    S.LabelledLevel src p v ≃ S.ActiveLevel src p v where
  toFun z:=⟨z.val.1,(S.level_ident src p v z) ▸ (S.cell_good _).1⟩
  invFun x:=⟨⟨x.val,(S.level_exists_label src p v x).choose⟩,(S.level_exists_label src p v x).choose_spec⟩
  right_inv _:=rfl
  left_inv z:=by
    rcases z with ⟨⟨x,k⟩,hz⟩
    let zz:S.LabelledLevel src p v:=⟨⟨x,k⟩,hz⟩
    let xx:S.ActiveLevel src p v:=⟨x,(S.level_ident src p v zz) ▸ (S.cell_good _).1⟩
    apply Subtype.ext
    change (⟨x,(S.level_exists_label src p v xx).choose⟩:S.Local src)=⟨x,k⟩
    have h:(S.level_exists_label src p v xx).choose=k:=
      (S.tree (src x)).unique_index _ k ((S.level_exists_label src p v xx).choose_spec.trans hz.symm)
    exact congrArg (fun l:Fin (S.tree (src x)).cells.length=>(⟨x,l⟩:S.Local src)) h

theorem cellCoordinate_of_eq {n} (z w:PrefixCell n) (hw:z=w) :
    ∃e:Fin z.size ≃ Fin w.size, ∀B:Operator (Fin n), z.frameᴴ*B*z.frame=(w.frameᴴ*B*w.frame).submatrix e e := by
  subst w;exact ⟨Equiv.refl _,fun _=>rfl⟩

theorem PrefixChoice.decodeCoord (S:PrefixChoice H row ap d u) (k:Fin S.prefixGraded.count) (z:S.Cell)
    (hz:(Fintype.equivFin S.Cell).symm k=z) :
    ∃e:Fin (S.prefixGraded.dim k) ≃ Fin (S.cell z).size, ∀i,
      S.prefixGraded.block i k=((S.cell z).frameᴴ*H.block i z.1*(S.cell z).frame).submatrix e e := by
  subst z;exact ⟨Equiv.refl _,fun _=>rfl⟩

theorem PrefixChoice.labelCoordinate (S:PrefixChoice H row ap d u) (src:X→Fin H.count) (p:Table I X) (v:ℝ)
    (z:S.LabelledLevel src p v) :
    ∃e:Fin (S.prefixGraded.dim (S.localFlag src z.val)) ≃ Fin (levelCell (S.localMemory src) p z.val.1 v).size, ∀i,
      S.prefixGraded.block i (S.localFlag src z.val)=
      (onCell (S.localMemory src) (fun x=>levelCell (S.localMemory src) p x v) i z.val.1).submatrix e e := by
  obtain ⟨e,he⟩:=S.decodeCoord (S.localFlag src z.val) (S.localCell src z.val) ((Fintype.equivFin _).symm_apply_apply _)
  obtain ⟨f,hf⟩:=cellCoordinate_of_eq _ _ (S.level_ident src p v z).symm
  refine ⟨e.trans f,fun i=>?_⟩
  rw [he i,hf (H.block i (src z.val.1))]
  rfl

end Release007.Harmonic
