import Release007.HarmonicCut
import Release007.Mass
/-! # Complete heterogeneous prefix cut at one scalar height, and exact residual after a matched cut -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Harmonic
variable {X Y N R : Type*} [Fintype X] [Fintype Y] [Fintype N]
variable {D : X→Type*} {E : Y→Type*} [∀x,Fintype (D x)] [∀x,DecidableEq (D x)]
  [∀y,Fintype (E y)] [∀y,DecidableEq (E y)]

abbrev Channel (D : X→Type*) (E : Y→Type*) (N : Type*) :=
  (x:X) → (y:Y) → N → Matrix (E y) (D x) ℂ
def channelEffect (K : Channel D E N) (x:X) : Operator (D x) := ∑y,∑j,(K x y j)ᴴ*K x y j
def Capped (K : Channel D E N) := ∀ x, (1-channelEffect K x).PosSemidef
def RowEvents (A : R→(x:X)→Operator (D x)) (B : R→(y:Y)→Operator (E y))
    (K : Channel D E N) := ∀r y, ∑x,∑j,K x y j*A r x*(K x y j)ᴴ = B r y

omit [∀y,DecidableEq (E y)] in
/-- Trace deficit is the weighted sum of the individual capacity defects
on a faithful row; neither trace normalization nor nonzero flag size is needed. -/
theorem raw_channel_tight (A : R→(x:X)→Operator (D x)) (B : R→(y:Y)→Operator (E y))
    (K : Channel D E N) (ht : Capped K) (he : RowEvents A B K)
    (r:R) (hr : ∀x,(A r x).PosDef) (htight : ∑x,(A r x).trace.re=∑y,(B r y).trace.re) :
    ∀x,channelEffect K x=1 := by
  classical
  have row (y) : (B r y).trace.re = ∑x, ∑j,(K x y j*A r x*(K x y j)ᴴ).trace.re := by
    rw [←he]
    simp only [Matrix.trace_sum,Complex.re_sum]
  have src (x) : ((channelEffect K x) * A r x).trace.re =
      ∑y,∑j,(K x y j*A r x*(K x y j)ᴴ).trace.re := by
    simp only [channelEffect,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
    exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun j _ =>
      congrArg Complex.re (Matrix.trace_mul_cycle (K x y j) (A r x) (K x y j)ᴴ).symm))
  have loss : ∑x,((1-channelEffect K x)*A r x).trace.re=0 := by
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,Finset.sum_sub_distrib,src,htight]
    rw [Finset.sum_comm (f:=fun x y => ∑j,(K x y j*A r x*(K x y j)ᴴ).trace.re)]
    simp_rw [←row,sub_self]
  intro x
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    (Complex.nonneg_iff.mp (traceProduct_nonneg (hr x).posSemidef (ht x))).1)).mp loss x (Finset.mem_univ x)
  exact (sub_eq_zero.mp ((re_traceProduct_zero_iff (hr x) (ht x)).mp hz)).symm

section Cut
variable {F : X→Type*} {G : Y→Type*} [∀x,Fintype (F x)] [∀x,DecidableEq (F x)]
  [∀y,Fintype (G y)] [∀y,DecidableEq (G y)]

def frameChannel (U : (x:X)→Matrix (D x) (F x) ℂ) (V : (y:Y)→Matrix (E y) (G y) ℂ)
    (K : Channel D E N) : Channel F G N := fun x y j => cutK (U x) (V y) (K x y j)
def frameRows {X R : Type*} {D F : X→Type*} [∀x,Fintype (D x)]
    (U : (x:X)→Matrix (D x) (F x) ℂ) (A : R→(x:X)→Operator (D x)) :
    R→(x:X)→Operator (F x) := fun r x => (U x)ᴴ*A r x*U x

omit [Fintype X] in
theorem cut_channel_cap (U : (x:X)→Matrix (D x) (F x) ℂ) (V : (y:Y)→Matrix (E y) (G y) ℂ)
    (hu : ∀x,(U x)ᴴ*U x=1) (hv : ∀y,(V y)ᴴ*V y=1) (K : Channel D E N) (ht : Capped K) :
    Capped (frameChannel U V K) := by
  intro x
  have hcap : (1-∑z:Y×N,(K x z.1 z.2)ᴴ*K x z.1 z.2).PosSemidef := by
    simpa only [Fintype.sum_prod_type,channelEffect] using ht x
  simpa only [frameChannel,channelEffect,Fintype.sum_prod_type] using
    cut_tni (U x) (fun z:Y×N => V z.1) (fun z:Y×N => K x z.1 z.2) (hu x) (fun z => hv z.1) hcap

omit [Fintype Y] in
theorem cut_channel_rows (U : (x:X)→Matrix (D x) (F x) ℂ) (V : (y:Y)→Matrix (E y) (G y) ℂ)
    (hu : ∀x,(U x)ᴴ*U x=1) (K : Channel D E N)
    (hp : ∀ x y j t,(K x y j)ᴴ*ᵥ (V y*ᵥt) ∈ LinearMap.range (U x).mulVecLin)
    (A : R→(x:X)→Operator (D x)) (B : R→(y:Y)→Operator (E y)) (he : RowEvents A B K) :
    RowEvents (frameRows U A) (frameRows V B) (frameChannel U V K) := by
  intro r y
  have hh : ∑z:X×N,K z.1 y z.2*A r z.1*(K z.1 y z.2)ᴴ=B r y := by
    simpa only [Fintype.sum_prod_type] using he r y
  simpa only [frameChannel,frameRows,Fintype.sum_prod_type] using
    actual_cut_equation (fun z:X×N => U z.1) (V y) (fun z:X×N => K z.1 y z.2)
      (fun z => hu z.1) (fun z => hp z.1 y z.2) (fun z:X×N => A r z.1) (B r y) hh

/-- A matched faithful top level forces forward invariance of the selected
source in each branch, recovering the other half needed to repeat on suffixes. -/
theorem matched_cut_forward (U : (x:X)→Matrix (D x) (F x) ℂ) (V : (y:Y)→Matrix (E y) (G y) ℂ)
    (hu : ∀x,(U x)ᴴ*U x=1) (hv : ∀y,(V y)ᴴ*V y=1) (K : Channel D E N) (ht : Capped K)
    (hp : ∀ x y j t,(K x y j)ᴴ*ᵥ (V y*ᵥt) ∈ LinearMap.range (U x).mulVecLin)
    (A : R→(x:X)→Operator (D x)) (B : R→(y:Y)→Operator (E y)) (he : RowEvents A B K)
    (r:R) (hA : ∀x,(A r x).PosDef)
    (htight : ∑x,(frameRows U A r x).trace.re=∑y,(frameRows V B r y).trace.re) :
    ∀ x y j,K x y j*U x=V y*frameChannel U V K x y j := by
  have ht' := cut_channel_cap U V hu hv K ht
  have he' := cut_channel_rows U V hu K hp A B he
  have htight' := raw_channel_tight _ _ _ ht' he' r
    (fun x => (hA x).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective (hu x))) htight
  intro x y j
  have hcap : (1-∑z:Y×N,(K x z.1 z.2)ᴴ*K x z.1 z.2).PosSemidef := by
    simpa only [Fintype.sum_prod_type,channelEffect] using ht x
  have htp : ∑z:Y×N,(cutK (U x) (V z.1) (K x z.1 z.2))ᴴ*cutK (U x) (V z.1) (K x z.1 z.2)=1 := by
    simpa only [Fintype.sum_prod_type,frameChannel,channelEffect] using htight' x
  exact cut_saturated (U x) (fun z:Y×N => V z.1) (fun z:Y×N => K x z.1 z.2) (hu x) (fun z => hv z.1)
    hcap htp (y,j)

/-- The untouched rows, including all spectators, give an exact TNI CP
comparison on the orthogonal residual after a matched top level. Cross terms
are eliminated by the actual adjoint and forward map equations. -/
theorem matched_residual {F' : X→Type*} {G' : Y→Type*}
    [∀x,Fintype (F' x)] [∀x,DecidableEq (F' x)] [∀y,Fintype (G' y)] [∀y,DecidableEq (G' y)]
    (U : (x:X)→Matrix (D x) (F x) ℂ) (V : (y:Y)→Matrix (E y) (G y) ℂ)
    (hu : ∀x,(U x)ᴴ*U x=1) (hv : ∀y,(V y)ᴴ*V y=1)
    (U' : (x:X)→Matrix (D x) (F' x) ℂ) (V' : (y:Y)→Matrix (E y) (G' y) ℂ)
    (hu' : ∀x,(U' x)ᴴ*U' x=1) (hv' : ∀y,(V' y)ᴴ*V' y=1)
    (hr : ∀x,LinearMap.range (U' x).mulVecLin=LinearMap.ker (U x)ᴴ.mulVecLin)
    (ho : ∀y,(V y)ᴴ*V' y=0)
    (K : Channel D E N) (ht : Capped K)
    (hp : ∀x y j t,(K x y j)ᴴ*ᵥ(V y*ᵥt)∈LinearMap.range (U x).mulVecLin)
    (A : R→(x:X)→Operator (D x)) (B : R→(y:Y)→Operator (E y)) (he : RowEvents A B K)
    (r:R) (hA : ∀x,(A r x).PosDef)
    (htight : ∑x,(frameRows U A r x).trace.re=∑y,(frameRows V B r y).trace.re) :
    Capped (frameChannel U' V' K) ∧
    RowEvents (frameRows U' A) (frameRows V' B) (frameChannel U' V' K) := by
  have hforward := matched_cut_forward U V hu hv K ht hp A B he r hA htight
  exact ⟨cut_channel_cap U' V' hu' hv' K ht,cut_channel_rows U' V' hu' K
    (fun x y j t => residual_pullback (U x) (U' x) (V y) (V' y) (K x y j) _ (hforward x y j) (hr x) (ho y) t)
    A B he⟩

end Cut
end Release007.Harmonic
