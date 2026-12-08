import Release007.HarmonicAcquireSector
/-! # A nonzero finite signed height law has a positive largest atom -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] [Fintype N]
variable {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

theorem raw_trace_loss {D:X→Type} {E:Y→Type} [∀x,Fintype (D x)] [∀x,DecidableEq (D x)]
    [∀y,Fintype (E y)] (A:I→(x:X)→Operator (D x)) (B:I→(y:Y)→Operator (E y))
    (K:Channel D E N) (hc:Capped K) (he:RowEvents A B K) (i:I) (ha:∀x,(A i x).PosSemidef) :
    (∑y,(B i y).trace.re)≤ ∑x,(A i x).trace.re := by
  have e₁ (y) : (B i y).trace.re=∑x,∑j,(K x y j*A i x*(K x y j)ᴴ).trace.re := by
    rw [←he i y];simp only [Matrix.trace_sum,Complex.re_sum]
  have e₂ (x) : (channelEffect K x*A i x).trace.re=∑y,∑j,(K x y j*A i x*(K x y j)ᴴ).trace.re := by
    simp only [channelEffect,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
    exact Finset.sum_congr rfl fun y _=>Finset.sum_congr rfl fun j _=>
      congrArg Complex.re (Matrix.trace_mul_cycle (K x y j) (A i x) (K x y j)ᴴ).symm
  have hn : 0≤∑x,((1-channelEffect K x)*A i x).trace.re :=
    Finset.sum_nonneg fun x _=>(Complex.nonneg_iff.mp (traceProduct_nonneg (ha x) (hc x))).1
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,Finset.sum_sub_distrib,e₂] at hn
  rw [Finset.sum_comm (f:=fun x y=>∑j,(K x y j*A i x*(K x y j)ᴴ).trace.re)] at hn
  simpa only [←e₁,sub_nonneg] using hn

theorem realized_nonnegative (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u)
    (p:Table I X) (q:Table I Y) (hp:Positive p) (v:ℝ) (h:LevelRealized S T p q v N) :
    0≤anchorDelta S T p q v := by
  obtain ⟨K,hc,he,_⟩:=h
  let A:=fun (i:I) (x:X)=>(p i x:ℂ) • onCell S (fun x=>levelCell S p x v) i x
  let B:=fun (i:I) (y:Y)=>(q i y:ℂ) • onCell T (fun y=>levelCell T q y v) i y
  have hpd (x) : (A (row none) x).PosSemidef := by
    apply Matrix.PosSemidef.smul
    · exact ((S x).pd _).posSemidef.conjTranspose_mul_mul_same _
    · exact_mod_cast (hp (row none) x).le
  have le:=raw_trace_loss A B K hc he (row none) hpd
  simpa only [anchorDelta,anchorAtom,A,B,onCell,PrefixCell.amount,Matrix.trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sub_nonneg] using le

def heightDomain (S:X→OccMemory row ap d u) (p:Table I X) : Finset ℝ :=
  Finset.univ.biUnion fun x=>((S x).forest.cells.map fun z=>gradeFactor p row ap u x*z.height).toFinset

theorem anchor_off (S:X→OccMemory row ap d u) (p:Table I X) (hp:Positive p) (v:ℝ)
    (hv:v∉heightDomain S p) : anchorAtom S p v=0 := by
  apply Finset.sum_eq_zero
  intro x _
  have h (z) (hz:z∈(S x).forest.cells) : z.height≠intrinsic p row ap u x v := by
    intro e
    apply hv
    apply Finset.mem_biUnion.mpr
    refine ⟨x,Finset.mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,?_⟩)⟩
    exact (mul_comm _ _).trans ((eq_div_iff (gradeFactor_pos p hp row ap u x).ne').mp e)
  change p _ x*(((S x).forest.atLevel _).amount _).re=0
  rw [PrefixForest.amount_atLevel]
  have eq : (((S x).forest.cells.map (fun z=>if z.height=intrinsic p row ap u x v then z.amount ((S x).block (row none)) else 0)).sum)=0 := by
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
    exact if_neg (h z hz)
  rw [eq];simp

theorem top_law_of_finite_support (f:ℝ→ℝ) (D:Finset ℝ) (hoff:∀v,v∉D→f v=0)
    (hn:∀v,Induction.heightBelow f v→0≤f v) : Induction.positiveTopLaw f := by
  classical
  by_cases hf:f=0
  · exact Or.inl hf
  · have hex:∃v,f v≠0:=by by_contra! h; exact hf (funext h)
    let S:=D.filter fun v=>f v≠0
    obtain ⟨x,hx⟩:=hex
    have hxD:x∈D:=by by_contra h;exact hx (hoff x h)
    have hS:S.Nonempty:=⟨x,Finset.mem_filter.mpr ⟨hxD,hx⟩⟩
    let m:=S.max' hS
    have hm:m∈S:=Finset.max'_mem S hS
    have high:Induction.heightBelow f m:=by
      intro y hy;by_contra h
      have hyD:y∈D:=by by_contra hD;exact h (hoff y hD)
      exact hy.not_ge (Finset.le_max' S y (Finset.mem_filter.mpr ⟨hyD,h⟩))
    exact Or.inr ⟨m,lt_of_le_of_ne (hn m high) (Finset.mem_filter.mp hm).2.symm,high⟩

theorem physical_positive_top (hd:0<d) (hu:∀j,0<u j) (hs:∑j,u j<1)
    (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (hdi:∀x,(S x).dim≤d) (hdo:∀y,(T y).dim≤d)
    (K:PureChannel S T N) (hc:Capped K) (he:RowEvents (weightedRows S p) (weightedRows T q) K) :
    Induction.positiveTopLaw (anchorDelta S T p q) := by
  apply top_law_of_finite_support _ (heightDomain S p ∪ heightDomain T q)
  · intro v hv
    exact sub_eq_zero.mpr ((anchor_off S p hp v (fun h=>hv (Finset.mem_union_left _ h))).trans
      (anchor_off T q hq v (fun h=>hv (Finset.mem_union_right _ h))).symm)
  · intro v hv
    exact realized_nonnegative S T p q hp v (acquire_all_heights hd hu hs S T p q hp hq hdi hdo K hc he v hv)

end Release007.Harmonic
