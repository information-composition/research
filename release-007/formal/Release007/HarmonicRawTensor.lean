import Release007.HarmonicRawTests
/-! # Actual finite tensor helper, with its exact moments, entropy and repeated-letter height -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.StrictRaw
variable {I X F:Type} [Fintype I] [DecidableEq I] [Fintype F]

def Copies (F:Type):ℕ→Type
  | 0=>Unit
  | n+1=>Copies F n×F
instance copiesFinite (n:ℕ):Fintype (Copies F n):=by
  induction n with
  | zero=>exact inferInstanceAs (Fintype Unit)
  | succ n ih=>exact inferInstanceAs (Fintype (Copies F n×F))
instance copiesNonempty [Nonempty F] (n:ℕ):Nonempty (Copies F n):=by
  induction n with
  | zero=>exact ⟨()⟩
  | succ n ih=>exact inferInstanceAs (Nonempty (Copies F n×F))
def repeatLetter (f:F):(n:ℕ)→Copies F n
  | 0=>()
  | n+1=>(repeatLetter f n,f)
def tensor (D:Table I F):(n:ℕ)→Table I (Copies F n)
  | 0=>fun _ _=>1
  | n+1=>product (tensor D n) D

theorem tensor_pos (D:Table I F) (hd:Positive D) (n:ℕ):Positive (tensor D n):=by
  induction n with
  | zero=>intro i x;exact zero_lt_one
  | succ n ih=>intro i x;exact mul_pos (ih i x.1) (hd i x.2)
theorem tensor_mass (D:Table I F) (hn:Normalized D) (n:ℕ) (i:I):mass (tensor D n) i=1:=by
  induction n with
  | zero=>change (∑_:Unit,(1:ℝ))=1;simp
  | succ n ih=>change mass (product (tensor D n) D) i=1;rw [mass_product,ih,show mass D i=1 from hn i,mul_one]
theorem tensor_moment (D:Table I F) (hd:Positive D) (n:ℕ) (α:I→ℝ):
    Analytic.moment (tensor D n) α=(Analytic.moment D α)^n:=by
  induction n with
  | zero=>change (∑_:Unit,Real.exp (∑i,α i*Real.log 1))=_;simp
  | succ n ih=>change Analytic.moment (product (tensor D n) D) α=_
               rw [moment_product _ _ (tensor_pos _ hd n) hd,ih,pow_succ]
theorem tensor_kl (D:Table I F) (hd:Positive D) (hn:Normalized D) (n:ℕ) (i j:I):
    kl (tensor D n) i j=n*kl D i j:=by
  induction n with
  | zero=>change (∑_:Unit,1*(Real.log 1-Real.log 1))=(_ :ℝ);simp
  | succ n ih=>
    change kl (product (tensor D n) D) i j=_
    rw [kl_product _ _ (tensor_pos _ hd n) hd,tensor_mass _ hn,show mass D i=1 from hn i,ih]
    push_cast;ring
theorem tensor_score_repeat (D:Table I F) (hd:Positive D) (n:ℕ) (β:I→ℝ) (f:F):
    Graded.score β (tensor D n) (repeatLetter f n)=n*Graded.score β D f:=by
  induction n with
  | zero=>change (∑i,β i*Real.log 1)=(_ :ℝ);simp
  | succ n ih=>
    change Graded.score β (product (tensor D n) D) (repeatLetter f n,f)=_
    rw [Harmonic.ExteriorLayout.product_score β _ _ (tensor_pos _ hd n) hd,ih]
    push_cast;ring

end Release007.StrictRaw
