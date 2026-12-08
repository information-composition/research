import Release007.Foundations
import Mathlib.Data.Fintype.Vector

/-! # §5.2: the finite truncated free-word auxiliary

The explicit matrix acts on the product of the physical index and all words
of length at most the dimension cutoff. The top reachable shell records each
ordered matrix product separately, even for noncommuting generators.
-/
open scoped Matrix BigOperators
noncomputable section
namespace Release007.Harmonic

def Word (J : Type*) (d : ℕ) := {w : List J // w.length ≤ d}

instance {J : Type*} [Fintype J] {d : ℕ} : Fintype (Word J d) := by
  let f : Word J d → Σ n : Fin (d+1), List.Vector J n.val :=
    fun w => ⟨⟨w.val.length,Nat.lt_succ_of_le w.property⟩,⟨w.val,rfl⟩⟩
  letI : Finite (Word J d) := Finite.of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun p : Σ n : Fin (d+1), List.Vector J n.val => p.2.val) h))
  exact Fintype.ofFinite _

variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {d : ℕ}

instance : DecidableEq (Word J d) := inferInstanceAs (DecidableEq {w : List J // w.length ≤ d})

def vacuum (v : D → ℂ) : Word J d × D → ℂ := fun z => if z.1.val = [] then v z.2 else 0

def wordsMul (T : J → Operator D) : List J → Operator D
  | [] => 1
  | j :: s => T j * wordsMul T s

/-- Each term is an identity step, a creation/prepend, or its adjoint.
All indices belong to the finite truncation, so no longer word is introduced. -/
def freeMatrix (ε : ℂ) (T : J → Operator D) : Operator (Word J d × D) := fun o i =>
  (if o.1.val = i.1.val then ∑ j, T j o.2 i.2 else 0) +
  ε * (match o.1.val with
       | [] => 0
       | j :: s => if i.1.val = s then T j o.2 i.2 else 0) +
  ε * (match i.1.val with
       | [] => 0
       | j :: s => if o.1.val = s then T j o.2 i.2 else 0)

omit [Fintype D] [DecidableEq D] in
lemma freeMatrix_parent (ε : ℂ) (T : J → Operator D) (j : J) (s : List J)
    (hw : (j::s).length ≤ d) (u : Word J d) (hle : u.val.length < (j::s).length) (a b : D) :
    freeMatrix ε T ((⟨j::s,hw⟩ : Word J d),a) (u,b) =
      ε * (if u.val = s then T j a b else 0) := by
  rcases u with ⟨u,hu⟩
  cases u with
  | nil => simp [freeMatrix]
  | cons k t =>
    have hdiff : j::s ≠ k::t := fun h => by simp [h] at hle
    have hnot : j::s ≠ t := fun h => by simp [h] at hle
    simp [freeMatrix,hdiff,hnot]

/-- On or above layer n after exactly n steps, all higher coordinates vanish;
at length exactly n, the coordinate is the *unsymmetrized* physical word. -/
theorem freeMatrix_top (ε : ℂ) (T : J → Operator D) (v : D → ℂ) (n : ℕ)
    (w : Word J d) (hn : n ≤ w.val.length) (a : D) :
    ((freeMatrix ε T ^ n) *ᵥ vacuum v) (w,a) =
      if w.val.length = n then ε ^ n * ((wordsMul T w.val) *ᵥ v) a else 0 := by
  induction n generalizing w a with
  | zero =>
    rcases w with ⟨w,hw⟩
    cases w <;> simp [vacuum,wordsMul]
  | succ n ih =>
    rcases w with ⟨l,hw⟩
    cases l with
    | nil => simp at hn
    | cons j s =>
      simp only [List.length_cons] at hn hw
      let tail : Word J d := ⟨s,by omega⟩
      let w : Word J d := ⟨j::s,hw⟩
      have hs : n ≤ s.length := by omega
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change (∑ z : Word J d × D, freeMatrix ε T (w,a) z *
        ((freeMatrix ε T ^ n) *ᵥ vacuum v) z) = _
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single tail]
      · have hmat (b : D) : freeMatrix ε T (w,a) (tail,b) = ε * T j a b := by
          simpa only [tail,if_true] using
            freeMatrix_parent ε T j s hw tail (by simp [tail]) a b
        simp_rw [hmat, ih tail hs]
        change (∑ b, (ε * T j a b) * (if s.length = n then
          ε^n * ((wordsMul T s) *ᵥ v) b else 0)) = _
        by_cases he : s.length = n
        · simp only [he,List.length_cons,if_true,wordsMul, ← Matrix.mulVec_mulVec]
          change (∑ b, ε * T j a b * (ε ^ n * ((wordsMul T s) *ᵥ v) b)) =
            ε ^ (n + 1) * ∑ b, T j a b * ((wordsMul T s) *ᵥ v) b
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
        · simp [he,List.length_cons]
      · intro u _ hne
        apply Finset.sum_eq_zero
        intro b _
        by_cases hlen : n < u.val.length
        · rw [ih u hlen.le b, if_neg (ne_of_gt hlen), mul_zero]
        · have ht : u.val.length < (j::s).length := by simp; omega
          have hu : u.val ≠ s := fun h => hne (Subtype.ext h)
          rw [freeMatrix_parent ε T j s hw u ht a b, if_neg hu, mul_zero, zero_mul]
      · simp

def liftMatrix (L : Matrix E D ℂ) : Matrix (Word J d × E) (Word J d × D) ℂ :=
  fun z u => if z.1 = u.1 then L z.2 u.2 else 0

omit [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma liftMatrix_apply (L : Matrix E D ℂ) (F : Word J d × D → ℂ) (w : Word J d) (a : E) :
    (liftMatrix L *ᵥ F) (w,a) = (L *ᵥ (fun b => F (w,b))) a := by
  classical
  change (∑ p : Word J d × D, (if w = p.1 then L a p.2 else 0) * F p) = _
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_eq_single w]
  · simp [Matrix.mulVec, dotProduct]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- On each auxiliary letter the hopping matrix is precisely
'I + ε (left-creation + its adjoint)' when ε is real. -/
def hopping (ε : ℂ) (j : J) (w u : Word J d) : ℂ :=
  (if w = u then 1 else 0) + ε * (if w.val = j::u.val then 1 else 0)
    + ε * (if u.val = j::w.val then 1 else 0)

omit [Fintype D] [DecidableEq D] in
theorem freeMatrix_tensor_sum (ε : ℂ) (T : J → Operator D) (w u : Word J d) (a b : D) :
    freeMatrix ε T (w,a) (u,b) = ∑ j, hopping ε j w u * T j a b := by
  classical
  unfold hopping
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have h (z t : Word J d) :
      (∑ j, (if z.val = j :: t.val then (1 : ℂ) else 0) * T j a b) =
      (match z.val with | [] => 0 | k :: s => if t.val = s then T k a b else 0) := by
    rcases z with ⟨z,hz⟩
    cases z with
    | nil => simp
    | cons k s =>
      by_cases ht : t.val = s
      · simp [ht,ite_mul]
      · simp [ht, Ne.symm ht]
  rw [h,h]
  by_cases hw : w = u
  · subst u
    simp [freeMatrix]
  · have hv : w.val ≠ u.val := fun h => hw (Subtype.ext h)
    simp [hw,hv,freeMatrix]

omit [Fintype J] [DecidableEq J] in
lemma wordsMul_scale (γ : J → ℂ) (T : J → Operator D) (w : List J) :
    wordsMul (fun j => γ j • T j) w = (w.map γ).prod • wordsMul T w := by
  induction w with
  | nil => simp [wordsMul]
  | cons j w ih => simp only [wordsMul, List.map_cons, List.prod_cons, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (γ j)]

end Release007.Harmonic

