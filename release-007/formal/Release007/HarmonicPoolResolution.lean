import Release007.HarmonicPool
/-! # The globally selected and aligned factor labels exhaust every original prefix -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J C : Type v}

def PrefixPool.regroup (P : PrefixPool J C) (c:C) :
    (Σ t:P.LocalTag c, P.Multiplicity c t) ≃ (P.cover c).idx where
  toFun := fun x => x.2.val
  invFun := fun b => ⟨⟨P.atomTag c b,⟨b,rfl⟩⟩,⟨b,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨t,ht⟩,⟨b,hb⟩⟩
    cases hb
    rfl
  right_inv := fun _ => rfl

theorem PrefixPool.aligned_projection (P : PrefixPool J C) (c:C) (t:P.LocalTag c) (b:P.Multiplicity c t) :
    P.alignedFrame c t b*(P.alignedFrame c t b)ᴴ=(P.cover c).frame b.val*((P.cover c).frame b.val)ᴴ := by
  let e := alignTo P.family.size P.family.normed t.val.1 ⟨c,b.val⟩ (congrArg Prod.fst b.property)
  let W := (P.cover c).frame b.val
  change (W*e.map)*(W*e.map)ᴴ=W*Wᴴ
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc W e.map,e.right_inv,Matrix.mul_one]

/-- Summing the actual slice projections over *all* local raw types and
*all* factor basis vectors gives the identity, independently for every prefix. -/
theorem PrefixPool.slice_complete (P : PrefixPool J C) (c:C) :
    ∑t:P.LocalTag c,∑l:Fin (P.factorDim t.val),P.sliceFrame c t l*(P.sliceFrame c t l)ᴴ = 1 := by
  classical
  simp_rw [PrefixPool.sliceFrame,factorSlice_complete,P.aligned_projection]
  let f := fun b => (P.cover c).frame b*((P.cover c).frame b)ᴴ
  calc
    _ = ∑z:(Σt:P.LocalTag c,P.Multiplicity c t), f ((P.regroup c) z) := by
      rw [Fintype.sum_sigma]; rfl
    _ = ∑b,f b := Equiv.sum_comp (P.regroup c) f
    _ = _ := (P.cover c).resolve

/-- For an arbitrary faithful anchor, all these actual metric-correct (24)
flags are positive and their *total anchor trace* over this prefix is exact.
No original labels have been lost by grouping equal raw tuples or by selecting
a single factor basis vector on any new flag. -/
theorem PrefixPool.anchor_complete (P : PrefixPool J C) (c:C) (B : Operator (Fin (P.dim c))) (hb:B.PosDef) :
    ∑t:P.LocalTag c,∑l:Fin (P.factorDim t.val),(metricState B (P.sliceFrame c t l) B).trace=B.trace := by
  let L := Σt:P.LocalTag c,Fin (P.factorDim t.val)
  have hp : ∑z:L,P.sliceFrame c z.1 z.2*(P.sliceFrame c z.1 z.2)ᴴ=1 := by
    simpa only [L,Fintype.sum_sigma] using P.slice_complete c
  have h := metric_trace_complete B hb (fun z:L => P.sliceFrame c z.1 z.2) (fun z => P.slice_iso c z.1 z.2) hp
  simpa only [L,Fintype.sum_sigma] using h

end Release007.Harmonic
