import Release007.InductionFixedDual
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Finite log-spectral resolutions need not be orthogonal. Full transport of the
nonnormal ratio, obtained from quadratic neutrality, yields individual grade
transport. Pinching by the oblique projectors is CP and idempotent, but we
do *not* assume it is trace preserving or unital.
-/
noncomputable section
namespace Release007.Induction.Oblique
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 600000
variable {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
structure Resolution (D : Type*) [Fintype D] [DecidableEq D] (A : Operator D) where
  supp : Finset ℝ
  proj : ℝ → Operator D
  off : ∀ x ∉ supp, proj x = 0
  total : (∑ x ∈ supp,proj x) = 1
  mul : ∀ x y,proj x * proj y = if x=y then proj x else 0
  leftEig : ∀ x,A * proj x = (Real.exp x:ℂ) • proj x
  rightEig : ∀ x,proj x * A = (Real.exp x:ℂ) • proj x

variable {A : Operator D} {B : Operator F}

theorem unmatched (S : Resolution D A) (T : Resolution F B) (K : Matrix F D ℂ) (c : ℝ)
    (hk : B*K=(Real.exp c:ℂ) • (K*A)) {x y : ℝ} (hne : y≠x+c) :
    T.proj y * K * S.proj x = 0 := by
  have eq := congrArg (fun M : Matrix F D ℂ => T.proj y * M * S.proj x) hk
  dsimp only at eq
  have hl : T.proj y*(B*K)*S.proj x=(Real.exp y:ℂ) • (T.proj y*K*S.proj x) := by
    rw [←Matrix.mul_assoc,T.rightEig,Matrix.smul_mul,Matrix.smul_mul]
  have hr : T.proj y*((Real.exp c:ℂ) • (K*A))*S.proj x =
      ((Real.exp (x+c)):ℂ) • (T.proj y*K*S.proj x) := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,S.leftEig,smul_smul,Real.exp_add,Complex.ofReal_mul]
    rw [mul_comm (Real.exp x:ℂ)]
  rw [hl,hr] at eq
  have hz : ((Real.exp y:ℂ)-(Real.exp (x+c):ℂ)) • (T.proj y*K*S.proj x)=0 := by
    rw [sub_smul,eq,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun h=>hne (Real.exp_injective (Complex.ofReal_inj.mp h)))

theorem transports (S : Resolution D A) (T : Resolution F B) (K : Matrix F D ℂ) (c : ℝ)
    (hk : B*K=(Real.exp c:ℂ) • (K*A)) (x : ℝ) : T.proj (x+c)*K=K*S.proj x := by
  classical
  have left : T.proj (x+c)*K=T.proj (x+c)*K*S.proj x := by
    calc _ = T.proj (x+c)*K*(∑ y∈S.supp,S.proj y) := by rw [S.total,Matrix.mul_one]
         _ = ∑ y∈S.supp,T.proj (x+c)*K*S.proj y := Matrix.mul_sum ..
         _ = _ := by
            apply Finset.sum_eq_single x
            · intro y _ hy
              exact unmatched S T K c hk (fun hh=> hy (add_right_cancel hh).symm)
            · intro hx
              simp [S.off x hx]
  have right : K*S.proj x=T.proj (x+c)*K*S.proj x := by
    calc _ = (∑ y∈T.supp,T.proj y)*(K*S.proj x) := by rw [T.total,Matrix.one_mul]
         _ = ∑ y∈T.supp,T.proj y*K*S.proj x := by simp only [Matrix.sum_mul,Matrix.mul_assoc]
         _ = _ := by
            apply Finset.sum_eq_single (x+c)
            · intro y _ hy
              exact unmatched S T K c hk hy
            · intro hy
              simp [T.off _ hy]
  exact left.trans right.symm

def pinch (S : Resolution D A) (W : Operator D) : Operator D :=
  ∑ x∈S.supp,S.proj x*W*(S.proj x)ᴴ

theorem pinch_smul (S : Resolution D A) (c : ℂ) (W : Operator D) :
    pinch S (c • W)=c • pinch S W := by
  simp only [pinch,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem pinch_sum {N:Type*} [Fintype N] (S : Resolution D A) (W : N→Operator D) :
    pinch S (∑n,W n)=∑n,pinch S (W n) := by
  simp only [pinch,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem part_part (S : Resolution D A) (x y:ℝ) (W:Operator D) :
    S.proj x*(S.proj y*W*(S.proj y)ᴴ)*(S.proj x)ᴴ =
      if x=y then S.proj x*W*(S.proj x)ᴴ else 0 := by
  have he : S.proj x*(S.proj y*W*(S.proj y)ᴴ)*(S.proj x)ᴴ =
    (S.proj x*S.proj y)*W*(S.proj x*S.proj y)ᴴ := by simp only [Matrix.mul_assoc,Matrix.conjTranspose_mul]
  rw [he,S.mul]
  by_cases h:x=y <;> simp [h]

theorem pinch_idempotent (S : Resolution D A) (W : Operator D) : pinch S (pinch S W)=pinch S W := by
  classical
  simp only [pinch,Matrix.mul_sum,Matrix.sum_mul,part_part]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hx]

/-- A branch moves the full CP summand including adjoints. Distinct log grades
are never identified, even when the two finite spectral supports differ. -/
theorem pinch_rect (S : Resolution D A) (T : Resolution F B) (K : Matrix F D ℂ) (c:ℝ)
    (hk : B*K=(Real.exp c:ℂ) • (K*A)) (W : Operator D) :
    pinch T (K*W*Kᴴ)=K*pinch S W*Kᴴ := by
  classical
  let L := fun x => K*S.proj x*W*(K*S.proj x)ᴴ
  let R := fun y => T.proj y*K*W*(T.proj y*K)ᴴ
  have he (x:ℝ) : L x=R (x+c) := by unfold L R; rw [transports S T K c hk]
  change (∑ y∈T.supp,T.proj y*(K*W*Kᴴ)*(T.proj y)ᴴ)=_
  calc
    _ = ∑ y∈T.supp,R y := by simp only [R,Matrix.mul_assoc,Matrix.conjTranspose_mul]
    _ = ∑ x∈S.supp,L x := by
      symm
      apply Finset.sum_bij_ne_zero (fun x _ _=>x+c)
      · intro x _ h
        by_contra hy
        exact h (by rw [he]; simp [R,T.off _ hy])
      · intro x _ _ y _ _ hh
        exact add_right_cancel hh
      · intro y _ hy
        have h0 : L (y-c)≠0 := by simpa [he] using hy
        have hx : y-c∈S.supp := by by_contra hn; exact h0 (by simp [L,S.off _ hn])
        exact ⟨y-c,hx,h0,sub_add_cancel ..⟩
      · intro x _ _
        exact he x
    _ = _ := by simp only [pinch,Matrix.mul_sum,Matrix.sum_mul,L,Matrix.conjTranspose_mul,Matrix.mul_assoc]
end Release007.Induction.Oblique
#print axioms Release007.Induction.Oblique.transports
#print axioms Release007.Induction.Oblique.pinch_rect