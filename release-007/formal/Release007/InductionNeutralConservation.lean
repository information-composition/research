import Release007.InductionFiberEffects

/-! Local, not pooled, conservation. The same Hermitian Gram effect on a helper
flag is conserved across every branch in every factorwise-neutral sector. Thus
any simultaneous irreducible summand has orthogonal log-ratio projectors without
proving or importing Petz recovery or a stationary Wedderburn theorem. -/
noncomputable section
namespace Release007.Induction.Oblique
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
variable {D:Type*} [Fintype D] [DecidableEq D] {A:Operator D}

theorem effect_on_grade (S:Resolution D A) (x:ℝ) :
    (S.proj x)ᴴ*effect S*S.proj x=(S.proj x)ᴴ*S.proj x := by
  classical
  calc _=∑y∈S.supp,(S.proj y*S.proj x)ᴴ*(S.proj y*S.proj x) := by
          simp only [effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
       _=_ := by
          rw [Finset.sum_eq_single x]
          · simp [S.mul]
          · intro y _ hy; simp [S.mul,hy]
          · intro hx; simp [S.off _ hx]

theorem scalar_effect_is_one (S:Resolution D A) {c:ℂ} (h:effect S=c • (1:Operator D)) :
    effect S=1 := by
  by_cases he:c=1
  · simpa [he] using h
  have hzero (x:ℝ) : S.proj x=0 := by
    have hh := effect_on_grade S x
    rw [h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at hh
    have hz : (c-1) • ((S.proj x)ᴴ*S.proj x)=0 := by rw [sub_smul,one_smul,hh,sub_self]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he))
  calc effect S=0 := by simp [effect,hzero]
       _=1 := by simpa [hzero] using S.total
end Release007.Induction.Oblique

namespace Release007.Graded
open Matrix Induction Induction.Quadratic Induction.Oblique
open scoped BigOperators MatrixOrder ComplexOrder
variable {I G Z W:Type*} [Fintype Z] [Fintype W]

def ratioResolution (H:Flags I G) (i j:I) (c:Fin H.count) :
    Resolution (Fin (H.dim c)) (blockRatio H i j c) :=
  faithfulResolution _ _ (H.faithful i c) (H.faithful j c)

theorem neutral_gram_conserved (H:Flags I G) (s:Z→Fin H.count) (t:W→Fin H.count) (p:Table I Z) (q:Table I W)
    (hp:Positive p) (hq:Positive q) (i j:I) {r:ℕ} (K:HKraus H s t r) (hc:HTNI H s t K)
    (he:HReturn H s t p q K) (hn:NeutralTests H s t p q i j)
    (S:(c:Fin H.count)→Resolution (Fin (H.dim c)) (blockRatio H i j c)) :
    ∀ z w k,Oblique.effect (S (t w))*K z w k=K z w k*Oblique.effect (S (s z)) := by
  let T:=fun c=>Oblique.effect (S c)
  have mass := hn (fun c _=>traceTable H i c)
  have ht := tp_of_heterogeneous_row_tight H s t p q K hc he i (hp i) (by simpa only [mul_comm] using mass)
  have hshift := neutral_ratio_shift H s t p q hp hq i j K hc he hn
  have hf := harmonic_effect K ht (fun z=>blockRatio H i j (s z)) (fun w=>blockRatio H i j (t w))
    (fun z=>S (s z)) (fun w=>S (t w)) (fun z w _=>logRatio (p i) (p j) z-logRatio (q i) (q j) w)
    (fun z w k=>hshift z w k)
  have hm (w:W) : mapped K (scaleState H s p i) w=scaleState H t q i w := by
    simpa only [mapped,scaleState,Matrix.mul_smul,Matrix.smul_mul] using he i w
  have test := hn (fun c _=>(T c*T c*H.block i c).trace.re)
  apply local_harmonic_conserved K ht (fun z=>T (s z)) (scaleState H s p i) (fun w=>T (t w)) (scaleState H t q i)
    (fun z=>effect_hermitian (S (s z))) (fun w=>effect_hermitian (S (t w)))
    (fun z=>(H.faithful i (s z)).smul (Complex.zero_lt_real.mpr (hp i z))) hf hm
  simpa only [scaleState,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_comm] using test
end Release007.Graded
#print axioms Release007.Graded.neutral_gram_conserved
#print axioms Release007.Induction.Oblique.scalar_effect_is_one