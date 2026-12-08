import Release007.HarmonicPrefix
/-! # Flattened prefix flags and exact trace completeness on the original helper -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J : Type v} [Fintype J] [DecidableEq J] {d : ℕ} {u : J → ℝ}

/-- A concrete flag in the original coordinate space. -/
structure PrefixCell (n : ℕ) where
  size : ℕ
  height : ℝ
  frame : Matrix (Fin n) (Fin size) ℂ
  isometry : frameᴴ*frame=1

def PrefixCell.into {m n : ℕ} (V : Matrix (Fin n) (Fin m) ℂ) (hv : Vᴴ*V=1)
    (c : PrefixCell m) : PrefixCell n where
  size := c.size
  height := c.height
  frame := V*c.frame
  isometry := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,c.isometry]

def PrefixCell.projection {n} (c : PrefixCell n) : Operator (Fin n) := c.frame*c.frameᴴ

lemma PrefixCell.into_projection {m n} (V : Matrix (Fin n) (Fin m) ℂ) (hv) (c : PrefixCell m) :
    (c.into V hv).projection = V*c.projection*Vᴴ := by
  simp only [PrefixCell.into,PrefixCell.projection,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def PrefixTree.cells {n A H M} (t : PrefixTree d u n A H M) : List (PrefixCell n) :=
  match t with
  | @PrefixTree.last _ _ _ _ _ n' _ _ M' _ _ => [⟨n',M',(1:Operator (Fin n')),by simp⟩]
  | .next _ _ _ _ U V hU hV _ _ _ _ rest =>
    ⟨_,M,U,hU⟩ :: (rest.cells.map (PrefixCell.into V hV))

lemma into_projection_sum {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℂ) (hv) (l : List (PrefixCell m)) :
    ((l.map (PrefixCell.into V hv)).map PrefixCell.projection).sum = V*(l.map PrefixCell.projection).sum*Vᴴ := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,PrefixCell.into_projection,ih,Matrix.mul_add,Matrix.add_mul]

/-- The full family of prefix projections partitions the identity exactly. -/
theorem PrefixTree.complete {n A H M} (t : PrefixTree d u n A H M) :
    (t.cells.map PrefixCell.projection).sum=1 := by
  induction t with
  | last => simp [PrefixTree.cells,PrefixCell.projection]
  | next htop hr hm hlt U V hU hV hp ho hpart hdesc rest ih =>
    simpa only [PrefixTree.cells,List.map_cons,List.sum_cons,PrefixCell.projection,
      into_projection_sum V hV,ih,Matrix.mul_one] using hpart

private lemma trace_of_projections {n} (T : Operator (Fin n)) (l : List (PrefixCell n)) :
    (l.map (fun c => (c.frameᴴ*T*c.frame).trace)).sum =
      ((l.map PrefixCell.projection).sum*T).trace := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons,List.sum_cons,Matrix.add_mul,Matrix.trace_add,ih,PrefixCell.projection]
    rw [Matrix.trace_mul_cycle (c.frameᴴ) T c.frame]

/-- Summing compressed traces in each original flag gives the full original
trace, for *all* spectator matrices as well as the anchor. This is for the
orthogonal prefix splitting, not yet the nonorthogonal metric-flag splitting. -/
theorem PrefixTree.trace_complete {n A H M} (t : PrefixTree d u n A H M) (T : Operator (Fin n)) :
    (t.cells.map (fun c => (c.frameᴴ*T*c.frame).trace)).sum=T.trace := by
  rw [trace_of_projections,t.complete,Matrix.one_mul]

end Release007.Harmonic
