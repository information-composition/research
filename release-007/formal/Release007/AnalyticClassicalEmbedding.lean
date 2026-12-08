import Release007.Diagonal
import Mathlib.Data.Matrix.Basis

/-! The reverse, constructive half of the operational interpretation:
embed any exact finite classical converter as a diagonal density family and
an explicit quantum instrument. This is useful as an opposite-direction
regression on the exact product-return and trace-budget definitions. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace Release007.Operational
variable {I X Y A:Type*} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]

def encode (C:(X×A)→(Y×A)→ℝ): Kraus X Y (A×A) A :=
  fun x y ab=>Matrix.single ab.2 ab.1 ((Real.sqrt (C (x,ab.1) (y,ab.2)):ℝ):ℂ)

private theorem root_square (r:ℝ) (hr:0≤r):
    (Real.sqrt r:ℂ)*(Real.sqrt r:ℂ)=(r:ℂ):=by
  exact_mod_cast Real.mul_self_sqrt hr

theorem encoded_gram (C:(X×A)→(Y×A)→ℝ) (h:∀x y,0≤C x y)
    (x:X) (y:Y) (ab:A×A):
    (encode C x y ab).conjTranspose * encode C x y ab =
      Matrix.single ab.1 ab.1 (C (x,ab.1) (y,ab.2):ℂ):=by
  simp only [encode,Matrix.conjTranspose_single,Complex.star_def,Complex.conj_ofReal,
    Matrix.single_mul_single_same,root_square _ (h _ _)]

theorem encoded_output (C:(X×A)→(Y×A)→ℝ) (h:∀x y,0≤C x y) (r:A→ℝ)
    (x:X) (y:Y) (ab:A×A):
    encode C x y ab * diagState r * (encode C x y ab).conjTranspose =
      Matrix.single ab.2 ab.2 ((r ab.1 * C (x,ab.1) (y,ab.2):ℝ):ℂ):=by
  simp only [encode,Matrix.conjTranspose_single,Complex.star_def,Complex.conj_ofReal,
    Matrix.single_mul_mul_single,diagState,Matrix.diagonal_apply_eq,Complex.ofReal_mul]
  congr 1
  rw [←root_square _ (h _ _)];ring

private theorem diag_atom (a b c:A) (z:ℂ):
    Matrix.single c c z a b=if a=b then if c=a then z else 0 else 0:=by
  by_cases e:a=b
  · subst b;simp [Matrix.single_apply]
  · have H:¬(c=a ∧c=b):=fun ⟨h₁,h₂⟩=>e (h₁.symm.trans h₂)
    simp [Matrix.single_apply,e,H]

theorem encoded_effect (C:(X×A)→(Y×A)→ℝ) (h:∀x y,0≤C x y) (x:X):
    effect (encode C) x=diagState (fun a=>∑yb,C (x,a) yb):=by
  ext a b
  simp only [effect,Matrix.sum_apply,encoded_gram C h,Matrix.single_apply,
    Fintype.sum_prod_type,diagState,Matrix.diagonal_apply,Complex.ofReal_sum]
  by_cases e:a=b
  · subst b;simp [Finset.sum_ite_irrel,←Finset.sum_ite, apply_ite]
  · have H:(∀c:A,¬(c=a ∧c=b)):=fun c ⟨h₁,h₂⟩=>e (h₁.symm.trans h₂)
    simp [H,e]

theorem encoded_tp (C:(X×A)→(Y×A)→ℝ) (h:Stochastic C):TP (encode C):=by
  intro x;rw [encoded_effect C h.1];simp [diagState,h.2,Matrix.diagonal_one]

theorem encoded_tni (C:(X×A)→(Y×A)→ℝ) (h:Substochastic C):TNI (encode C):=by
  intro x;rw [encoded_effect C h.1]
  have eq: (1:Operator A)-diagState (fun a=>∑yb,C (x,a) yb) =
      diagState (fun a=>1-∑yb,C (x,a) yb):=by
    ext a b;by_cases e:a=b <;> simp [e,Matrix.sub_apply,Matrix.one_apply,diagState,Matrix.diagonal_apply]
  rw [eq]
  apply Matrix.PosSemidef.diagonal
  intro a;change (0:ℂ)≤((1-∑yb,C (x,a) yb:ℝ):ℂ)
  exact_mod_cast sub_nonneg.mpr (h.2 (x,a))

theorem encoded_return (P:Table I X) (Q:Table I Y) (R:Table I A) (C:(X×A)→(Y×A)→ℝ)
    (nn:∀x y,0≤C x y) (h:Converts (product P R) (product Q R) C):
    ProductReturn P Q (fun i=>diagState (R i)) (encode C):=by
  intro i y
  simp_rw [encoded_output C nn]
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,diag_atom,
    Fintype.sum_prod_type,diagState,Matrix.diagonal_apply]
  by_cases e:a=b
  · subst b
    simp only [if_true,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,mul_ite,mul_zero]
    have E:=h i (y,a)
    simp only [product,Fintype.sum_prod_type] at E
    push_cast
    exact_mod_cast (by simpa only [mul_assoc] using E)
  · simp [e]

theorem encoded_density (R:Table I A) (nn:Nonnegative R) (row:Normalized R) (i:I):
    Density (diagState (R i)):=by
  refine ⟨Matrix.PosSemidef.diagonal (fun a=>by change (0:ℂ)≤(R i a:ℂ);exact_mod_cast nn i a),?_⟩
  simpa [diagState,Matrix.trace,←Complex.ofReal_sum] using row i

#print axioms encoded_return
#print axioms encoded_tp
#print axioms encoded_tni
end Release007.Operational