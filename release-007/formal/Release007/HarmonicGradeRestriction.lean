import Release007.HarmonicInstrument
import Release007.InductionGraded
/-! # Restriction to a conserved grade, reindexing and common row normalization -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I X Y N G:Type} [Fintype X] [Fintype Y] [Fintype N]
variable {D:X→Type} {E:Y→Type} [∀x,Fintype (D x)] [∀y,Fintype (E y)]
    [∀x,DecidableEq (D x)] [∀y,DecidableEq (E y)]

lemma sum_supported_subtype {X M:Type*} [Fintype X] [AddCommMonoid M]
    (p:X→Prop) [DecidablePred p] (F:X→M) (hz:∀x,¬p x→F x=0) :
    ∑z:{x//p x},F z.val=∑x,F x := by
  have h := Fintype.sum_subtype_add_sum_subtype p F
  have h0 : ∑z:{x//¬p x},F z.val=0 := Finset.sum_eq_zero (fun z _ => hz z.val z.property)
  rwa [h0,add_zero] at h

abbrev GradeFiber {S G:Type} (g:S→G) (v:G) := {x//g x=v}
abbrev onGrade (K:Channel D E N) (g:X→G) (h:Y→G) (v:G) :
    Channel (fun z:GradeFiber g v=>D z.val) (fun w:GradeFiber h v=>E w.val) N :=
  fun z w n => K z.val w.val n

theorem capped_on_grade [DecidableEq G] (K:Channel D E N) (g:X→G) (h:Y→G) (v:G)
    (hcross:∀x y n,K x y n≠0→g x=h y) (hc:Capped K) : Capped (onGrade K g h v) := by
  intro z
  have hf : (∑w:GradeFiber h v,∑n,(K z.val w.val n)ᴴ*K z.val w.val n)=
      ∑y,∑n,(K z.val y n)ᴴ*K z.val y n := by
    apply sum_supported_subtype (fun y=>h y=v) (fun y=>∑n,(K z.val y n)ᴴ*K z.val y n)
    intro y hy
    apply Finset.sum_eq_zero
    intro n _
    have hz:K z.val y n=0 := not_ne_iff.mp (fun hn=>hy ((hcross _ _ _ hn).symm.trans z.property))
    rw [hz,Matrix.mul_zero]
  change (1-∑w:GradeFiber h v,∑n,(K z.val w.val n)ᴴ*K z.val w.val n).PosSemidef
  rw [hf];exact hc z.val

theorem rows_on_grade [DecidableEq G] (K:Channel D E N) (g:X→G) (h:Y→G) (v:G)
    (hcross:∀x y n,K x y n≠0→g x=h y) (A:I→(x:X)→Operator (D x)) (B:I→(y:Y)→Operator (E y))
    (he:RowEvents A B K) :
    RowEvents (fun i (z:GradeFiber g v)=>A i z.val) (fun i (w:GradeFiber h v)=>B i w.val) (onGrade K g h v) := by
  intro i w
  change (∑z:GradeFiber g v,∑n,K z.val w.val n*A i z.val*(K z.val w.val n)ᴴ)=B i w.val
  rw [←he i w.val]
  apply sum_supported_subtype (fun x=>g x=v) (fun x=>∑n,K x w.val n*A i x*(K x w.val n)ᴴ)
  intro x hx
  apply Finset.sum_eq_zero
  intro n _
  have hz:K x w.val n=0 := not_ne_iff.mp (fun hn=>hx ((hcross _ _ _ hn).trans w.property))
  rw [hz,Matrix.zero_mul,Matrix.zero_mul]

lemma submatrix_finSum {I U V F H:Type*} [Fintype I] (M:I→Matrix U V ℂ) (e:F→U) (f:H→V) :
    (∑i,M i).submatrix e f = ∑i,(M i).submatrix e f := by
  ext i j;simp only [Matrix.submatrix_apply,Matrix.sum_apply]

theorem change_channel_coords {A:X→Type} {B:Y→Type} [∀x,Fintype (A x)] [∀y,Fintype (B y)]
    [∀x,DecidableEq (A x)] [∀y,DecidableEq (B y)]
    (e:(x:X)→A x ≃ D x) (f:(y:Y)→B y ≃ E y) (K:Channel D E N) (hc:Capped K)
    (M:I→(x:X)→Operator (D x)) (Q:I→(y:Y)→Operator (E y)) (he:RowEvents M Q K) :
    let L:Channel A B N := fun x y n=>(K x y n).submatrix (f y) (e x)
    Capped L ∧ RowEvents (fun i x=>(M i x).submatrix (e x) (e x))
      (fun i y=>(Q i y).submatrix (f y) (f y)) L := by
  constructor
  · intro x
    have h:=(hc x).submatrix (e x)
    simpa only [channelEffect,Matrix.submatrix_sub,Pi.sub_apply,Matrix.submatrix_one_equiv,submatrix_finSum,
      Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv] using h
  · intro i y
    have h:=congrArg (fun W:Operator (E y)=>W.submatrix (f y) (f y)) (he i y)
    simpa only [submatrix_finSum,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv] using h

theorem rows_rescale (K:Channel D E N) (M:I→(x:X)→Operator (D x)) (Q:I→(y:Y)→Operator (E y))
    (c:I→ℂ) (he:RowEvents M Q K) :
    RowEvents (fun i x=>c i • M i x) (fun i y=>c i • Q i y) K := by
  intro i y
  simp only [Matrix.mul_smul,Matrix.smul_mul,←Finset.smul_sum,he i y]

end Release007.Harmonic
