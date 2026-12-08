import Release007.HarmonicTopExtraction
/-! # Exact level comparators and residual transport at an attained joint maximum -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] [Fintype N]
variable {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

abbrev onCell {X:Type} (S:X→OccMemory row ap d u) (U:∀x,PrefixCell (S x).dim) (i:I) (x:X) :=
  (U x).frameᴴ*(S x).block i*(U x).frame

/-- An actual finite CP/TNI comparator for *all* row matrices on the
specified one-to-one level slices, with the individual relative tie needed
for the following positive metric refinement. -/
def RealizedOn (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (U:∀x,PrefixCell (S x).dim) (V:∀y,PrefixCell (T y).dim) (N:Type) [Fintype N] : Prop :=
  ∃ K:Channel (fun x=>Fin (U x).size) (fun y=>Fin (V y).size) N, Capped K ∧
  RowEvents (fun i x=>(p i x:ℂ) • onCell S U i x) (fun i y=>(q i y:ℂ) • onCell T V i y) K ∧
  ∀x y n j,(K x y n)ᴴ*((onCell T V (row (some j)) y)⁻¹*onCell T V (row none) y)=
    (physicalRatio p q (row none) (fun j=>row (some j)) x y j:ℂ) •
      (((onCell S U (row (some j)) x)⁻¹*onCell S U (row none) x)*(K x y n)ᴴ)

abbrev LevelRealized (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (t:ℝ) (N:Type) [Fintype N] := RealizedOn S T p q (fun x=>levelCell S p x t) (fun y=>levelCell T q y t) N

theorem attained_comparator (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (K:PureChannel S T N) (ht:Capped K)
    (he:RowEvents (weightedRows S p) (weightedRows T q) K) (h:ℝ) (hb:boundedJoint S p h)
    (hdi:∀x,(S x).dim≤d) (hdo:∀y,(T y).dim≤d)
    (C:PeakFrames S p h) (B:PeakFrames T q h) : LevelRealized S T p q h N := by
  have es:(fun x=>levelCell S p x h)=fun x=>(C x).head:=funext (fun x=>(C x).headEq)
  have et:(fun y=>levelCell T q y h)=fun y=>(B y).head:=funext (fun y=>(B y).headEq)
  unfold LevelRealized
  rw [es,et]
  let U:=fun x=>(C x).head.frame
  let V:=fun y=>(B y).head.frame
  have hi x:(U x)ᴴ*U x=1:=(C x).head.isometry
  have ho y:(V y)ᴴ*V y=1:=(B y).head.isometry
  have hpull:=occurrence_top_pull hd hu hs S T p q hp hq K he h hb C B
  have hr:=cut_channel_rows U V hi K hpull _ _ he
  refine ⟨frameChannel U V K,cut_channel_cap U V hi ho K ht,?_,?_⟩
  · intro i y
    simpa only [frameRows,weightedRows,onCell,U,V,Matrix.mul_smul,Matrix.smul_mul] using hr i y
  · intro x y n j
    simpa only [U,V,frameChannel,onCell,OccMemory.denom] using
      occurrence_top_ratio hd hu hs S T p q hp hq K he h hb hdi hdo C B x y n j

theorem atom_trace (S:X→OccMemory row ap d u) (p:Table I X) (h:ℝ) (C:PeakFrames S p h) :
    ∑x,(frameRows (fun x=>(C x).head.frame) (weightedRows S p) (row none) x).trace.re=anchorAtom S p h := by
  apply Finset.sum_congr rfl
  intro x _
  simp only [frameRows,weightedRows,anchorAtom,levelCell,(C x).headEq,PrefixCell.amount,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [(C x).headEq]

/-- At a height of zero signed anchor mass, the raw TNI closes on every
selected input. All rows of the **residual** remain exact under the same
original Kraus list, after actual compression. -/
theorem residue_comparator (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (K:PureChannel S T N) (ht:Capped K)
    (he:RowEvents (weightedRows S p) (weightedRows T q) K) (h:ℝ) (hb:boundedJoint S p h)
    (C:PeakFrames S p h) (B:PeakFrames T q h) (equal:anchorDelta S T p q h=0) :
    let L:=frameChannel (fun x=>(C x).tail) (fun y=>(B y).tail) K
    Capped L ∧ RowEvents (weightedRows (fun x=>(S x).residue (C x)) p)
      (weightedRows (fun y=>(T y).residue (B y)) q) L := by
  have hpull:=occurrence_top_pull hd hu hs S T p q hp hq K he h hb C B
  have mt:= (atom_trace S p h C).trans ((sub_eq_zero.mp equal).trans (atom_trace T q h B).symm)
  obtain ⟨hc,hr⟩:=matched_residual (fun x=>(C x).head.frame) (fun y=>(B y).head.frame)
    (fun x=>(C x).head.isometry) (fun y=>(B y).head.isometry)
    (fun x=>(C x).tail) (fun y=>(B y).tail) (fun x=>(C x).tailIso) (fun y=>(B y).tailIso)
    (fun x=>split_complement _ _ (C x).orth (C x).complete) (fun y=>(B y).orth) K ht hpull
    (weightedRows S p) (weightedRows T q) he (row none)
    (fun x=>((S x).pd _).smul (Complex.zero_lt_real.mpr (hp _ x))) mt
  refine ⟨hc,?_⟩
  intro i y
  simpa only [weightedRows,frameRows,OccMemory.residue,Matrix.mul_smul,Matrix.smul_mul] using hr i y

end Release007.Harmonic

