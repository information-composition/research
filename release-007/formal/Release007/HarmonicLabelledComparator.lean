import Release007.HarmonicLevelIncidence
import Release007.HarmonicNormalizedSector
/-! # The exact comparison on the actual full precomputed, positively sized prefix labels -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G X Y N:Type} [Fintype J] [DecidableEq J] [Fintype X] [Fintype Y] [Fintype N]
  {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

theorem PrefixChoice.sum_labels {M:Type*} [AddCommMonoid M] (S:PrefixChoice H row ap d u)
    (src:X→Fin H.count) (p:Table I X) (v:ℝ) (F:X→M) (hz:∀x,¬0<(levelCell (S.localMemory src) p x v).size→F x=0) :
    (∑z:S.LabelledLevel src p v,F z.val.1)=∑x,F x := by
  have h:=(S.labelsEquiv src p v).sum_comp (fun z:S.ActiveLevel src p v=>F z.val)
  exact h.trans (sum_supported_subtype _ F hz)

lemma matrix_zero_empty_rng {D:Type} {n:ℕ} (K:Matrix (Fin n) D ℂ) (hn:¬0<n) : K=0 := by
  haveI : IsEmpty (Fin n):=⟨fun z=>by have:=z.isLt;omega⟩
  exact Subsingleton.elim _ _

def TiedRaw (H:Graded.Flags I G) (b:I) (den:J→I) (src:X→Fin H.count) (dst:Y→Fin H.count)
    (p:Table I X) (q:Table I Y) (N:Type) [Fintype N] : Prop :=
  ∃K:Channel (fun x=>Fin (H.dim (src x))) (fun y=>Fin (H.dim (dst y))) N, Capped K ∧
  RowEvents (fun i x=>(p i x:ℂ) • H.block i (src x)) (fun i y=>(q i y:ℂ) • H.block i (dst y)) K ∧
  ∀x y n j,(K x y n)ᴴ*((H.block (den j) (dst y))⁻¹*H.block b (dst y))=
    (physicalRatio p q b den x y j:ℂ) • (((H.block (den j) (src x))⁻¹*H.block b (src x))*(K x y n)ᴴ)

set_option maxHeartbeats 900000 in
theorem PrefixChoice.labelled_comparator (S:PrefixChoice H row ap d u) (s:X→Fin H.count) (t:Y→Fin H.count)
    (p:Table I X) (q:Table I Y) (v:ℝ)
    (h:LevelRealized (S.localMemory s) (S.localMemory t) p q v N) :
    TiedRaw S.prefixGraded (row none) (fun j=>row (some j))
      (fun z:S.LabelledLevel s p v=>S.localFlag s z.val) (fun w:S.LabelledLevel t q v=>S.localFlag t w.val)
      (fun i z=>p i z.val.1) (fun i w=>q i w.val.1) N := by
  obtain ⟨K,hc,he,hr⟩:=h
  let D:=fun x=>levelCell (S.localMemory s) p x v
  let E:=fun y=>levelCell (S.localMemory t) q y v
  let R:=fun i x=>onCell (S.localMemory s) D i x
  let T:=fun i y=>onCell (S.localMemory t) E i y
  let A:=fun (i:I) (z:S.LabelledLevel s p v)=>(p i z.val.1:ℂ) • R i z.val.1
  let B:=fun (i:I) (w:S.LabelledLevel t q v)=>(q i w.val.1:ℂ) • T i w.val.1
  let K₀ : Channel (fun z:S.LabelledLevel s p v=>Fin (D z.val.1).size)
      (fun w:S.LabelledLevel t q v=>Fin (E w.val.1).size) N:=fun z w n=>K z.val.1 w.val.1 n
  have ht₀:Capped K₀:=by
    intro z
    have sum:=S.sum_labels t q v (fun y=>∑n,(K z.val.1 y n)ᴴ*K z.val.1 y n) (by
      intro y hy;apply Finset.sum_eq_zero;intro n _;rw [matrix_zero_empty_rng (K z.val.1 y n) hy,Matrix.conjTranspose_zero,Matrix.zero_mul])
    change (1-∑w:S.LabelledLevel t q v,∑n,(K z.val.1 w.val.1 n)ᴴ*K z.val.1 w.val.1 n).PosSemidef
    rw [sum];exact hc z.val.1
  have he₀:RowEvents A B K₀:=by
    intro i w
    have sum:=S.sum_labels s p v (fun x=>∑n,K x w.val.1 n*((p i x:ℂ) • R i x)*(K x w.val.1 n)ᴴ) (by
      intro x hx;apply Finset.sum_eq_zero;intro n _;rw [matrix_zero_empty_dom (K x w.val.1 n) hx,Matrix.zero_mul,Matrix.zero_mul])
    exact sum.trans (he i w.val.1)
  let e:=fun z:S.LabelledLevel s p v=>(S.labelCoordinate s p v z).choose
  let f:=fun w:S.LabelledLevel t q v=>(S.labelCoordinate t q v w).choose
  have er (z:S.LabelledLevel s p v) (i) : S.prefixGraded.block i (S.localFlag s z.val)=(R i z.val.1).submatrix (e z) (e z):=
    (S.labelCoordinate s p v z).choose_spec i
  have fr (w:S.LabelledLevel t q v) (i) : S.prefixGraded.block i (S.localFlag t w.val)=(T i w.val.1).submatrix (f w) (f w):=
    (S.labelCoordinate t q v w).choose_spec i
  let L:=fun z w n=>(K₀ z w n).submatrix (f w) (e z)
  obtain ⟨hl,hl'⟩:=change_channel_coords e f K₀ ht₀ A B he₀
  refine ⟨L,hl,?_,?_⟩
  · intro i w
    have h:=hl' i w
    simp only [A,B,Matrix.submatrix_smul,Pi.smul_apply,←er,←fr] at h
    exact h
  · intro z w n j
    have h:=congrArg (fun Z:Matrix (Fin (D z.val.1).size) (Fin (E w.val.1).size) ℂ=>Z.submatrix (e z) (f w))
      (hr z.val.1 w.val.1 n j)
    simp only [er,fr,L,K₀,Matrix.conjTranspose_submatrix]
    rw [Matrix.inv_submatrix_equiv (T (row (some j)) w.val.1) (f w) (f w),
      Matrix.inv_submatrix_equiv (R (row (some j)) z.val.1) (e z) (e z)]
    rw [Matrix.submatrix_mul_equiv ((T (row (some j)) w.val.1)⁻¹) (T (row none) w.val.1) (f w) (f w) (f w),
      Matrix.submatrix_mul_equiv ((R (row (some j)) z.val.1)⁻¹) (R (row none) z.val.1) (e z) (e z) (e z),
      Matrix.submatrix_mul_equiv (K z.val.1 w.val.1 n)ᴴ _ (e z) (f w) (f w),
      Matrix.submatrix_mul_equiv _ (K z.val.1 w.val.1 n)ᴴ (e z) (e z) (f w)]
    simpa only [Matrix.submatrix_smul,Pi.smul_apply] using h

end Release007.Harmonic
