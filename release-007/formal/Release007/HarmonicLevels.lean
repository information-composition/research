import Release007.HarmonicForest
/-! # Fixed-height physical slices, including the exact zero-dimensional absent slice -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J:Type} [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ}

def PrefixCell.zero (n:ℕ) (θ:ℝ) : PrefixCell n where
  size:=0
  height:=θ
  frame:=0
  isometry:=Subsingleton.elim _ _

@[simp] lemma PrefixCell.into_zero {m n} (V:Matrix (Fin n) (Fin m) ℂ) (hv) (θ:ℝ) :
    (PrefixCell.zero m θ).into V hv=PrefixCell.zero n θ := by
  simp [PrefixCell.zero,PrefixCell.into]

@[simp] lemma PrefixCell.into_one {n} (h) (z:PrefixCell n) : z.into 1 h=z := by
  cases z;simp [PrefixCell.into]

def PrefixTree.atLevel {n A H M} (t:PrefixTree d u n A H M) (θ:ℝ) : PrefixCell n :=
  match t with
  | @PrefixTree.last _ _ _ _ _ n' _ _ M' _ _ =>
    if M'=θ then ⟨n',M',1,by simp⟩ else PrefixCell.zero n' θ
  | .next _ _ _ _ U V hU hV _ _ _ _ rest =>
    if M=θ then ⟨_,M,U,hU⟩ else (rest.atLevel θ).into V hV

def PrefixForest.atLevel {n A H} (f:PrefixForest d u n A H) (θ:ℝ) : PrefixCell n :=
  match f with
  | .empty => PrefixCell.zero 0 θ
  | .active _ t => t.atLevel θ

theorem PrefixTree.above_empty {n A H M} (t:PrefixTree d u n A H M) (θ:ℝ) (h:M<θ) :
    t.atLevel θ=PrefixCell.zero n θ := by
  induction t with
  | last => simp only [PrefixTree.atLevel,if_neg h.ne]
  | next top hr hm hn U V hu hv hp ho part desc rest ih =>
    simp only [PrefixTree.atLevel,if_neg h.ne,ih (desc.trans h),PrefixCell.into_zero]

def PrefixCell.amount {n} (z:PrefixCell n) (A:Operator (Fin n)) := (z.frameᴴ*A*z.frame).trace

lemma PrefixCell.amount_into {m n} (z:PrefixCell m) (V:Matrix (Fin n) (Fin m) ℂ) (hv)
    (A:Operator (Fin n)) :
    (z.into V hv).amount A=z.amount (Vᴴ*A*V) := by simp only [PrefixCell.amount,PrefixCell.into,Matrix.conjTranspose_mul,Matrix.mul_assoc]

@[simp] lemma PrefixCell.amount_zero {n} (θ:ℝ) (A:Operator (Fin n)) : (PrefixCell.zero n θ).amount A=0 := by
  simp [PrefixCell.zero,PrefixCell.amount]

/-- The height atom at exactly θ equals the trace of its one fixed helper
slice. The highest boundary included here is not an open/strict interval. -/
theorem PrefixTree.amount_atLevel {n A H M} (t:PrefixTree d u n A H M) (hn:0<n)
    (θ:ℝ) (B:Operator (Fin n)) :
    (t.atLevel θ).amount B=(t.cells.map (fun z=>if z.height=θ then z.amount B else 0)).sum := by
  induction t with
  | last =>
    simp only [PrefixTree.atLevel,PrefixTree.cells,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    split <;> simp_all [PrefixCell.amount,PrefixCell.zero]
  | @next n A H M top r m hr hm hn' U V hu hv hp ho part N desc rest ih =>
    let f:=fun z:PrefixCell m=>if z.height=θ then z.amount (Vᴴ*B*V) else 0
    have tail : ((rest.cells.map (PrefixCell.into V hv)).map (fun z=>if z.height=θ then z.amount B else 0)).sum=
      (rest.cells.map f).sum := by
      rw [List.map_map]
      congr 2
      funext z
      change (if z.height=θ then (z.into V hv).amount B else 0)=(if z.height=θ then z.amount (Vᴴ*B*V) else 0)
      rw [PrefixCell.amount_into]
    by_cases he:M=θ
    · have hz : ∀z∈rest.cells,f z=0 := by
        intro z hz
        have ht:(z.height)<θ := (rest.cells_bounds hm z hz).2.2.trans_lt (he ▸ desc)
        simp only [f,if_neg ht.ne]
      have hz' : (rest.cells.map f).sum=0 := List.sum_eq_zero fun v hv' => by
        obtain ⟨z,hmz,rfl⟩:=List.mem_map.mp hv'
        exact hz z hmz
      simp only [PrefixTree.atLevel,if_pos he,PrefixTree.cells,List.map_cons,List.sum_cons,tail,hz',add_zero]
    · simp only [PrefixTree.atLevel,if_neg he,PrefixTree.cells,List.map_cons,List.sum_cons,zero_add,
        PrefixCell.amount_into,tail]
      exact ih hm (Vᴴ*B*V)

theorem PrefixForest.amount_atLevel {n A H} (t:PrefixForest d u n A H)
    (θ:ℝ) (B:Operator (Fin n)) :
    (t.atLevel θ).amount B=(t.cells.map (fun z=>if z.height=θ then z.amount B else 0)).sum := by
  cases t with
  | empty => simp [PrefixForest.atLevel,PrefixForest.cells]
  | active hn t => exact t.amount_atLevel hn θ B

end Release007.Harmonic


