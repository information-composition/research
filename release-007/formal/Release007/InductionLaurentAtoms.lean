import Release007.InductionNewtonPadding
import Release007.InductionAtoms
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! §6.2 equation (32) as an identity in the *nested* group ring of external
grades with signed atomic measures as coefficients, not a scalar-polynomial
model. The log-likelihood atoms lie in a real vector space, of arbitrary finite
or even infinite coordinate index: its additive group ring has no zero divisors. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators Pointwise

variable {I X Y F G L R : Type*} [Fintype X] [Fintype Y] [Fintype F]
  [AddCommGroup G] [AddCommGroup L]

/-- Collect finitely many (not necessarily distinct) grades into coefficients. -/
def gradePoly [Semiring R] (g : X → G) (w : X → R) : AddMonoidAlgebra R G :=
  ∑ x,AddMonoidAlgebra.single (g x) (w x)

theorem gradePoly_coeff [Semiring R] [DecidableEq G] (g : X → G) (w : X → R) (t : G) :
    gradePoly g w t = ∑ x,if g x=t then w x else 0 := by
  classical
  change (∑ x,Finsupp.single (g x) (w x) : G →₀ R) t = _
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  exact Finsupp.single_apply

theorem gradePoly_mul [Semiring R] (g : X → G) (d : F → G) (v : X → R) (w : F → R) :
    gradePoly (fun z:X×F=>g z.1+d z.2) (fun z=>v z.1*w z.2) =
      gradePoly g v * gradePoly d w := by
  classical
  simp only [gradePoly,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single]
  exact Finset.sum_comm

def gradeAtoms (g : X → G) (l : X → L) (v : X → ℝ) :
    AddMonoidAlgebra (AddMonoidAlgebra ℝ L) G :=
  gradePoly g (fun x => AddMonoidAlgebra.single (l x) (v x))

/-- Simultaneous *grade* and *log-likelihood* collisions concatenate genuinely
as convolution, with anchor weights multiplying. -/
theorem gradeAtoms_mul (g : X → G) (d : F → G) (l : X → L) (k : F → L)
    (v : X → ℝ) (w : F → ℝ) :
    gradeAtoms (fun z:X×F=>g z.1+d z.2) (fun z=>l z.1+k z.2) (fun z=>v z.1*w z.2) =
      gradeAtoms g l v * gradeAtoms d k w := by
  simpa only [gradeAtoms,AddMonoidAlgebra.single_mul_single] using
    (gradePoly_mul g d (fun x=>AddMonoidAlgebra.single (l x) (v x))
      (fun z=>AddMonoidAlgebra.single (k z) (w z)))

theorem gradeAtoms_coeff [DecidableEq G] [DecidableEq L]
    (g : X → G) (l : X → L) (w : X → ℝ) (t : G) (a : L) :
    (gradeAtoms g l w t) a = ∑ x,if g x=t ∧ l x=a then w x else 0 := by
  classical
  rw [gradeAtoms,gradePoly_coeff,Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : g x=t <;> simp [h,AddMonoidAlgebra.single,Finsupp.single_apply]

theorem gradeAtoms_helper_support [DecidableEq G] (d : F → G) (l : F → L) (v : F → ℝ)
    (hv : ∀z,0<v z) : (gradeAtoms d l v).support = Finset.univ.image d := by
  classical
  ext t
  constructor
  · intro h
    by_contra hn
    have hn' (z : F) : d z ≠ t := fun hh => hn (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,hh⟩)
    exact Finsupp.mem_support_iff.mp h (by ext a; simp [gradeAtoms_coeff,hn'])
  · intro h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    apply Finsupp.mem_support_iff.mpr
    intro hzero
    have hz := congrArg (fun m : AddMonoidAlgebra ℝ L => m (l z)) hzero
    have hp : 0 < (gradeAtoms d l v (d z)) (l z) := by
      rw [gradeAtoms_coeff]
      calc
        0 < v z := hv z
        _ = (if d z=d z ∧ l z=l z then v z else 0) := by simp
        _ ≤ _ := Finset.single_le_sum (f:=fun x=>if d x=d z ∧ l x=l z then v x else 0)
          (fun x _ => by dsimp only; split_ifs <;> first | exact (hv x).le | exact le_rfl) (Finset.mem_univ z)
    exact hp.ne' hz

def logLik (P : Table I X) (b : I) (x : X) : I → ℝ := fun i => Real.log (P i x / P b x)

theorem logLik_tensor (P : Table I X) (W : Table I F) (hp : Positive P) (hw : Positive W)
    (b : I) (x : X) (f : F) :
    logLik (product P W) b (x,f) = logLik P b x + logLik W b f := by
  funext i
  change Real.log (P i x*W i f/(P b x*W b f)) = Real.log (P i x/P b x)+Real.log (W i f/W b f)
  rw [mul_div_mul_comm,Real.log_mul (div_pos (hp i x) (hp b x)).ne' (div_pos (hw i f) (hw b f)).ne']

def likelihoodPoly (P : Table I X) (g : X → G) (b : I) :=
  gradeAtoms g (logLik P b) (P b)

theorem likelihoodPoly_tensor (P : Table I X) (g : X → G) (W : Table I F) (d : F → G) (b : I)
    (hp : Positive P) (hw : Positive W) :
    likelihoodPoly (product P W) (fun z:X×F=>g z.1+d z.2) b =
      likelihoodPoly P g b * likelihoodPoly W d b := by
  have hh : logLik (product P W) b = fun z:X×F => logLik P b z.1 + logLik W b z.2 :=
    funext (fun z => logLik_tensor P W hp hw b z.1 z.2)
  simp only [likelihoodPoly,hh]
  exact gradeAtoms_mul .. 

/-- Equation (32) on the physical Cartesian inputs, including the minus sign
before collecting collisions and including arbitrary state-dependent helper weights. -/
theorem signed_likelihood_tensor (P : Table I X) (Q : Table I Y) (g : X → G) (e : Y → G)
    (W : Table I F) (d : F → G) (b : I) (hp : Positive P) (hq : Positive Q) (hw : Positive W) :
    likelihoodPoly (product P W) (fun z:X×F=>g z.1+d z.2) b -
        likelihoodPoly (product Q W) (fun z:Y×F=>e z.1+d z.2) b =
      (likelihoodPoly P g b - likelihoodPoly Q e b)*likelihoodPoly W d b := by
  rw [likelihoodPoly_tensor _ _ _ _ _ hp hw,likelihoodPoly_tensor _ _ _ _ _ hq hw,sub_mul]

/-- Incl. multi-coordinate likelihood vectors: every geometric external vertex is a
genuinely nonzero signed *diagnostic measure* in the full Cartesian comparison,
not merely a nonzero test after substituting a numerical character. -/
theorem vertex_likelihood_measure {r : Type*} [DecidableEq (r → ℤ)]
    (P : Table I X) (Q : Table I Y) (g : X → r → ℤ) (e : Y → r → ℤ)
    (W : Table I F) (d : F → r → ℤ) (b : I) (hp : Positive P) (hq : Positive Q) (hw : Positive W)
    {t : r → ℤ} (ht : t∈latticeVertices ((likelihoodPoly P g b-likelihoodPoly Q e b).support+
        Finset.univ.image d)) :
    (likelihoodPoly (product P W) (fun z:X×F=>g z.1+d z.2) b -
        likelihoodPoly (product Q W) (fun z:Y×F=>e z.1+d z.2) b) t≠0 := by
  rw [signed_likelihood_tensor _ _ _ _ _ _ _ hp hq hw]
  apply every_lattice_vertex_detects
  rw [show (likelihoodPoly W d b).support = Finset.univ.image d from gradeAtoms_helper_support _ _ _ (hw b)]
  exact ht

end Release007.Induction
#print axioms Release007.Induction.signed_likelihood_tensor
#print axioms Release007.Induction.vertex_likelihood_measure