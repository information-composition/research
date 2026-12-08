import Release007.HarmonicOccurrences
/-! # The canonical cell at a height is the unique original prefix label, or is empty -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J:Type} [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ}

theorem PrefixTree.atLevel_of_mem {n A H M} (t:PrefixTree d u n A H M) (z:PrefixCell n) (hz:z∈t.cells) :
    t.atLevel z.height=z := by
  induction t with
  | last =>
    simp only [PrefixTree.cells,List.mem_singleton] at hz
    subst z; simp [PrefixTree.atLevel]
  | @next n A H M top r m hr hm hn U V hu hv hp ho part N desc rest ih =>
    simp only [PrefixTree.cells,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl|⟨w,hw,rfl⟩
    · simp [PrefixTree.atLevel]
    · have hne:M≠w.height:=((rest.cells_bounds hm w hw).2.2.trans_lt desc).ne'
      simpa only [PrefixTree.atLevel,PrefixCell.into,if_neg hne] using
        congrArg (PrefixCell.into V hv) (ih w hw)

theorem PrefixTree.level_alternative {n A H M} (t:PrefixTree d u n A H M) (v:ℝ) :
    (t.atLevel v=PrefixCell.zero n v) ∨ ((t.atLevel v)∈t.cells ∧ (t.atLevel v).height=v) := by
  induction t with
  | last =>
    simp only [PrefixTree.atLevel]
    split
    · rename_i e; right;exact ⟨List.mem_cons_self,e⟩
    · exact Or.inl rfl
  | @next n A H M top r m hr hm hn U V hu hv hp ho part N desc rest ih =>
    by_cases e:M=v
    · simp only [PrefixTree.atLevel,if_pos e]
      right; exact ⟨List.mem_cons_self,e⟩
    · simp only [PrefixTree.atLevel,if_neg e]
      rcases ih with he|⟨he,hh⟩
      · exact Or.inl ((congrArg (PrefixCell.into V hv) he).trans (PrefixCell.into_zero V hv v))
      · exact Or.inr ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,he,rfl⟩),hh⟩

theorem PrefixTree.unique_index {n A H M} (t:PrefixTree d u n A H M) (k l:Fin t.cells.length)
    (he:(t.cells.get k).height=(t.cells.get l).height) : k=l := by
  have hn:(t.cells.map PrefixCell.height).Nodup:=
    t.strict_heights.imp (fun {_ _} h=>h.ne')
  let ek:Fin (t.cells.map PrefixCell.height).length:=k.cast (by simp)
  let el:Fin (t.cells.map PrefixCell.height).length:=l.cast (by simp)
  have h:(t.cells.map PrefixCell.height).get ek=(t.cells.map PrefixCell.height).get el:=by
    simpa only [List.get_eq_getElem,List.getElem_map,ek,el,Fin.val_cast] using he
  have q:ek.val=el.val:=congrArg (fun x:Fin (t.cells.map PrefixCell.height).length=>x.val) (hn.get_inj_iff.mp h)
  exact Fin.ext q

end Release007.Harmonic
