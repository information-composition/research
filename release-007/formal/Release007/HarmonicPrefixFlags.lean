import Release007.HarmonicCells
import Release007.InductionGraded
/-! # Precompute every intrinsic prefix of every actual memory flag once, independently of physical grades -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J:Type} [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ}

theorem PrefixTree.cells_bounds {n A H M} (t:PrefixTree d u n A H M) (hn:0<n) :
    ∀z∈t.cells,0<z.size ∧ 0<z.height ∧ z.height≤M := by
  induction t with
  | last hm _ =>
    intro z hz
    simp only [PrefixTree.cells,List.mem_singleton] at hz
    subst z;exact ⟨hn,hm.positive,le_rfl⟩
  | @next n A H M htop r m hr hm hlt U V hU hV hp ho hpart N hdesc rest ih =>
    intro z hz
    simp only [PrefixTree.cells,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl | ⟨w,hw,rfl⟩
    · exact ⟨hr,htop.positive,le_rfl⟩
    · obtain ⟨hp,hh,hu⟩ := ih hm w hw
      exact ⟨hp,hh,hu.trans hdesc.le⟩

theorem PrefixTree.strict_heights {n A H M} (t:PrefixTree d u n A H M) :
    (t.cells.map PrefixCell.height).Pairwise (·>·) := by
  induction t with
  | last => simp [PrefixTree.cells]
  | @next n A H M htop r m hr hm hlt U V hU hV hp ho hpart N hdesc rest ih =>
    have he:(rest.cells.map (PrefixCell.into V hV)).map PrefixCell.height=
      rest.cells.map PrefixCell.height := by rw [List.map_map];rfl
    rw [PrefixTree.cells,List.map_cons,he,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro h hh
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hh
    exact ((rest.cells_bounds hm w hw).2.2).trans_lt hdesc

lemma list_sum_get {α M:Type*} [AddCommMonoid M] (l:List α) (f:α→M) :
    ∑k:Fin l.length,f (l.get k)=(l.map f).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum=(l.map f).sum
  rw [←List.map_ofFn,List.ofFn_get]

variable {I G A : Type}
structure PrefixChoice (H:Graded.Flags I G) (row:Option J→I) (apex:I) (d:ℕ) (u:J→ℝ) where
  top : Fin H.count→ℝ
  tree : (c:Fin H.count)→PrefixTree d u (H.dim c) (fun j => H.block (row j) c) (H.block apex c) (top c)

/-- Existence does not use any physical channel or selected set. The same
choice is used for *every* physical occurrence of each original flag. -/
def choosePrefixes (H:Graded.Flags I G) (row:Option J→I) (apex:I) (d:ℕ) (u:J→ℝ)
    (hu:∀j,0<u j) (hs:∑j,u j<1) : PrefixChoice H row apex d u := by
  classical
  have ex (c:Fin H.count) : ∃m,Nonempty (PrefixTree d u (H.dim c)
      (fun j => H.block (row j) c) (H.block apex c) m) := by
    haveI : Nonempty (Fin (H.dim c)) := ⟨⟨0,H.dim_pos c⟩⟩
    exact canonical_prefix_exists d u hu hs (H.dim c) _ _ (fun j => H.faithful _ c) (H.faithful _ c)
  exact ⟨fun c => (ex c).choose,fun c => (ex c).choose_spec.some⟩

variable {H:Graded.Flags I G} {row:Option J→I} {apex:I}
abbrev PrefixChoice.Cell (S:PrefixChoice H row apex d u) :=
  (c:Fin H.count) × Fin (S.tree c).cells.length
def PrefixChoice.cell (S:PrefixChoice H row apex d u) (z:S.Cell) : PrefixCell (H.dim z.1) := (S.tree z.1).cells.get z.2

theorem PrefixChoice.cell_good (S:PrefixChoice H row apex d u) (z:S.Cell) :
    0<(S.cell z).size ∧ 0<(S.cell z).height ∧ (S.cell z).height≤ S.top z.1 :=
  (S.tree z.1).cells_bounds (H.dim_pos z.1) _ (List.get_mem ..)

/-- The whole table of complete orthogonal prefixes is itself a normalized
finite experiment, not a collection of pair-specific witnesses. -/
def PrefixChoice.asFlags (S:PrefixChoice H row apex d u) (gr:S.Cell→A) : Graded.Flags I A where
  count := Fintype.card S.Cell
  dim k := (S.cell ((Fintype.equivFin S.Cell).symm k)).size
  dim_pos k := (S.cell_good _).1
  grade k := gr ((Fintype.equivFin S.Cell).symm k)
  block i k := let z: S.Cell := (Fintype.equivFin S.Cell).symm k
               (S.cell z).frameᴴ*H.block i z.1*(S.cell z).frame
  faithful i k := (H.faithful i _).conjTranspose_mul_mul_same
    (Release007.Induction.isoFrame_injective (S.cell _).isometry)
  normalized i := by
    let e := (Fintype.equivFin S.Cell).symm
    let f := fun z:S.Cell => ((S.cell z).frameᴴ* H.block i z.1*(S.cell z).frame).trace.re
    change ∑k,f (e k)=1
    rw [e.sum_comp,←H.normalized i]
    simp only [PrefixChoice.Cell,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    let w := fun (q:PrefixCell (H.dim c)) => (q.frameᴴ*H.block i c*q.frame).trace
    have q := list_sum_get (S.tree c).cells w
    rw [(S.tree c).trace_complete] at q
    simpa only [f,w,PrefixChoice.cell,Complex.re_sum] using congrArg Complex.re q

end Release007.Harmonic
