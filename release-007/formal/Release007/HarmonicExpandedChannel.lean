import Release007.HarmonicBiorthogonal
/-! # Genuine Kraus comparison on the entire Cartesian collection of positive refined blocks -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I X Y N:Type} [Fintype X] [Fintype Y] [Fintype N]
variable {D:X→Type} {E:Y→Type} [∀x,Fintype (D x)] [∀y,Fintype (E y)]
    [∀x,DecidableEq (D x)] [∀y,DecidableEq (E y)]

abbrev Expanded {X:Type} {D:X→Type} [∀x,Fintype (D x)] [∀x,DecidableEq (D x)] (U:(x:X)→SplitFrames (D x)) := (x:X) × (U x).idx

def routedChannel (U:(x:X)→SplitFrames (D x)) (V:(y:Y)→SplitFrames (E y)) (K:Channel D E N) :
    Channel (fun z:Expanded U => (U z.1).coord z.2) (fun z:Expanded V => (V z.1).coord z.2) N :=
  fun z w n => (U z.1).coef (V w.1) (K z.1 w.1 n) z.2 w.2

def observedRows {I X:Type} {D:X→Type} [∀x,Fintype (D x)] [∀x,DecidableEq (D x)]
    (U:(x:X)→SplitFrames (D x)) (A:I→(x:X)→Operator (D x)) (i:I) (z:Expanded U) :=
    (U z.1).read z.2*A i z.1*((U z.1).read z.2)ᴴ

theorem routed_cap (U:(x:X)→SplitFrames (D x)) (V:(y:Y)→SplitFrames (E y))
    (K:Channel D E N) (hr:∀x y n,Routing (U x) (V y) (K x y n)) (hc:Capped K) :
    Capped (routedChannel U V K) := by
  rintro ⟨x,a⟩
  let W := (U x).embed a
  have hcomp := (hc x).conjTranspose_mul_mul_same W
  have hW : Wᴴ*W=1 := (U x).iso a
  have hz (y n) : Wᴴ*((K x y n)ᴴ*K x y n)*W=(K x y n*W)ᴴ*(K x y n*W) := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have cap : (1-∑y,∑n,(K x y n*W)ᴴ*(K x y n*W)).PosSemidef := by
    simpa only [channelEffect,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,hW,hz] using hcomp
  have hh (y) :
      (∑b:(V y).idx,∑n,((U x).coef (V y) (K x y n) a b)ᴴ*((U x).coef (V y) (K x y n) a b))=
      ∑n,(K x y n*W)ᴴ*(K x y n*W) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun n _ => sparse_column_gram _ _ _ (hr x y n) a)
  simpa only [channelEffect,Expanded,Fintype.sum_sigma,routedChannel,hh] using cap

theorem routed_rows (U:(x:X)→SplitFrames (D x)) (V:(y:Y)→SplitFrames (E y))
    (K:Channel D E N) (hr:∀x y n,Routing (U x) (V y) (K x y n))
    (A:I→(x:X)→Operator (D x)) (B:I→(y:Y)→Operator (E y)) (he:RowEvents A B K) :
    RowEvents (observedRows U A) (observedRows V B) (routedChannel U V K) := by
  rintro i ⟨y,b⟩
  let W := (V y).read b
  have hh (x) :
      (∑a:(U x).idx,∑n,(U x).coef (V y) (K x y n) a b*((U x).read a*A i x*((U x).read a)ᴴ)*
        ((U x).coef (V y) (K x y n) a b)ᴴ)= ∑n,W*(K x y n*A i x*(K x y n)ᴴ)*Wᴴ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [sparse_row_state _ _ _ (hr x y n) b (A i x)]
    simp only [W,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have eq : ∑x,∑n,W*(K x y n*A i x*(K x y n)ᴴ)*Wᴴ=W*B i y*Wᴴ := by
    rw [←he i y, Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.sum_mul]
  simpa only [channelEffect,routedChannel,Expanded,observedRows,Fintype.sum_sigma,hh] using eq

end Release007.Harmonic

