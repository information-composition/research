import Release007.HarmonicRawTensor
import Release007.FFHTEntropy
import Mathlib.Data.Fintype.BigOperators

/-! The actual realized empirical type classes of the recursive word
alphabet used by StrictRaw.tensor. No rounding or multinomial coefficient
formula is needed. A type is represented by a bounded count vector and
its existence is witnessed by a word. -/
noncomputable section
open Finset Set
open scoped BigOperators

namespace Release007.StrictRaw.FFHT

variable {I X : Type} [Fintype X] [DecidableEq X]

def letterCount : (n : ℕ) → Copies X n → X → ℕ
  | 0, _ => fun _=>0
  | n+1, w => fun x=>letterCount n w.1 x + if x=w.2 then 1 else 0

theorem letterCount_sum (n : ℕ) (w : Copies X n) :
    ∑ x, letterCount n w x = n := by
  induction n with
  | zero => simp [letterCount]
  | succ n ih =>
    change (∑ x : X, (letterCount n w.1 x + (if x=w.2 then 1 else 0)))=n+1
    rw [Finset.sum_add_distrib,ih]
    simp

theorem letterCount_le (n : ℕ) (w : Copies X n) (x : X) :
    letterCount n w x ≤ n := by
  calc
    letterCount n w x ≤ ∑ y, letterCount n w y :=
      Finset.single_le_sum (fun y _=>Nat.zero_le (letterCount n w y)) (Finset.mem_univ x)
    _ = n := letterCount_sum n w

def countVector (n : ℕ) (w : Copies X n) : X → Fin (n+1) :=
  fun x=>⟨letterCount n w x,Nat.lt_succ_of_le (letterCount_le n w x)⟩

def TypeClass (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) :=
  {c : X → Fin (n+1) // ∃ w : Copies X n, countVector n w = c}

instance (n : ℕ) : Fintype (TypeClass X n) := by
  unfold TypeClass
  exact Fintype.ofFinite _

instance (n : ℕ) : DecidableEq (TypeClass X n) :=
  Classical.decEq _

def realizedType (n : ℕ) (w : Copies X n) : TypeClass X n :=
  ⟨countVector n w,⟨w,rfl⟩⟩

theorem realizedType_surjective (n : ℕ) :
    Function.Surjective (realizedType (X:=X) n) := by
  intro t
  obtain ⟨w,hw⟩ := t.property
  exact ⟨w,Subtype.ext hw⟩

instance [Nonempty X] (n : ℕ) : Nonempty (TypeClass X n) :=
  ⟨realizedType n (Classical.choice (inferInstance : Nonempty (Copies X n)))⟩

def typeCount {n : ℕ} (t : TypeClass X n) (x : X) : ℕ :=
  (t.val x).val

theorem typeCount_realized (n : ℕ) (w : Copies X n) (x : X) :
    typeCount (realizedType n w) x = letterCount n w x := rfl

theorem typeCount_sum {n : ℕ} (t : TypeClass X n) :
    ∑ x, typeCount t x = n := by
  obtain ⟨w,rfl⟩ := realizedType_surjective n t
  exact letterCount_sum n w

theorem typeClass_card_le (n : ℕ) :
    Fintype.card (TypeClass X n) ≤ (n+1)^Fintype.card X := by
  have h := Fintype.card_le_of_injective
    (fun t : TypeClass X n=>t.val) Subtype.val_injective
  simpa using h

def empirical {n : ℕ} (t : TypeClass X n) (x : X) : ℝ :=
  (typeCount t x : ℝ) / n

theorem empirical_simplex {n : ℕ} (hn : 0<n) (t : TypeClass X n) :
    empirical t ∈ stdSimplex ℝ X := by
  constructor
  · intro x
    unfold empirical
    positivity
  · have h : (∑ x, (typeCount t x : ℝ)) = n := by
      exact_mod_cast typeCount_sum t
    change (∑ x, (typeCount t x : ℝ)/(n:ℝ))=1
    have he : (∑ x, (typeCount t x : ℝ)/(n:ℝ)) = (n:ℝ)/(n:ℝ) := by
      simp only [div_eq_mul_inv,←Finset.sum_mul,h]
    rw [he]
    exact div_self (by exact_mod_cast hn.ne')

theorem empirical_support {n : ℕ} (hn : 0<n) (t : TypeClass X n) (x : X)
    (hx : 0 < typeCount t x) : 0<empirical t x := by
  unfold empirical
  exact div_pos (by exact_mod_cast hx) (by exact_mod_cast hn)

/-- Exact constancy of iid word probability on a realized count vector. -/
theorem tensor_count_prod (p : Table I X) (n : ℕ) (w : Copies X n) (i : I) :
    tensor p n i w = ∏ x, (p i x)^letterCount n w x := by
  induction n with
  | zero => simp [tensor,letterCount]
  | succ n ih =>
    change tensor p n i w.1 * p i w.2 =
      ∏ x, (p i x)^(letterCount n w.1 x + if x=w.2 then 1 else 0)
    rw [ih]
    simp only [pow_add,Finset.prod_mul_distrib]
    have he : (∏ x, (p i x)^(if x=w.2 then (1:ℕ) else 0))=p i w.2 := by
      rw [Finset.prod_eq_single w.2]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [he]

theorem tensor_eq_of_same_type (p : Table I X) (n : ℕ) (i : I)
    {u v : Copies X n} (h : realizedType n u = realizedType n v) :
    tensor p n i u = tensor p n i v := by
  rw [tensor_count_prod,tensor_count_prod]
  apply Finset.prod_congr rfl
  intro x _
  congr 1
  exact congrArg (fun t : TypeClass X n => typeCount t x) h

def typeFiber {n : ℕ} (t : TypeClass X n) : Finset (Copies X n) :=
  univ.filter (fun w=>realizedType n w=t)

theorem typeFiber_nonempty {n : ℕ} (t : TypeClass X n) :
    (typeFiber t).Nonempty := by
  obtain ⟨w,hw⟩:=realizedType_surjective n t
  exact ⟨w,by simp [typeFiber,hw]⟩

def classLaw (p : Table I X) (n : ℕ) : Table I (TypeClass X n) :=
  fun i t=>∑ w : Copies X n, if realizedType n w=t then tensor p n i w else 0

theorem classLaw_eq_count_prod (p : Table I X) (n : ℕ) (i : I) (t : TypeClass X n) :
    classLaw p n i t = ((typeFiber t).card:ℝ) * ∏ x,(p i x)^typeCount t x := by
  calc
    _ = ∑ w ∈ typeFiber t, tensor p n i w := by
      simp [classLaw,typeFiber,Finset.sum_filter]
    _ = ∑ _w ∈ typeFiber t, ∏ x,(p i x)^typeCount t x := by
      apply Finset.sum_congr rfl
      intro w hw
      have h : realizedType n w=t := by simpa [typeFiber] using hw
      rw [tensor_count_prod]
      apply Finset.prod_congr rfl
      intro x _
      congr 1
      exact congrArg (fun z : TypeClass X n => typeCount z x) h
    _ = _ := by simp [nsmul_eq_mul]

theorem classLaw_pos (p : Table I X) (hp : Positive p) (n : ℕ) :
    Positive (classLaw p n) := by
  intro i t
  rw [classLaw_eq_count_prod]
  exact mul_pos (by exact_mod_cast (Finset.card_pos.mpr (typeFiber_nonempty t)))
    (Finset.prod_pos fun x _=>pow_pos (hp i x) _)

theorem classLaw_nonneg (p : Table I X) (hp : ∀ i x, 0≤p i x) (n : ℕ) :
    ∀ i t,0≤classLaw p n i t := by
  intro i t
  rw [classLaw_eq_count_prod]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun x _=>pow_nonneg (hp i x) _)

theorem classLaw_normalized [Fintype I] [DecidableEq I] (p : Table I X)
    (hp : Normalized p) (n : ℕ) : Normalized (classLaw p n) := by
  intro i
  change (∑ t : TypeClass X n, ∑ w : Copies X n,
    if realizedType n w=t then tensor p n i w else 0)=1
  rw [Finset.sum_comm]
  have h (w : Copies X n) : (∑ t : TypeClass X n,
      if realizedType n w=t then tensor p n i w else 0) = tensor p n i w := by
    rw [Finset.sum_eq_single (realizedType n w)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [h]
  exact tensor_mass p hp n i

def rowClassMass (r : X → ℝ) {n : ℕ} (t : TypeClass X n) : ℝ :=
  classLaw (fun (_ : Unit)=>r) n () t

theorem rowClassMass_eq (r : X → ℝ) {n : ℕ} (t : TypeClass X n) :
    rowClassMass r t = ((typeFiber t).card:ℝ)*∏ x,r x^typeCount t x :=
  classLaw_eq_count_prod _ _ _ _

theorem classLaw_row (p : Table I X) (n : ℕ) (i : I) (t : TypeClass X n) :
    classLaw p n i t = rowClassMass (p i) t := by
  rw [classLaw_eq_count_prod,rowClassMass_eq]

theorem rowClassMass_normalized {r : X → ℝ} (hr : r ∈ stdSimplex ℝ X) (n : ℕ) :
    ∑ t : TypeClass X n,rowClassMass r t=1 :=
  classLaw_normalized (fun (_ : Unit)=>r) (fun _=>hr.2) n ()

theorem rowClassMass_nonneg {r : X → ℝ} (hr : ∀ x,0≤r x) {n : ℕ} (t : TypeClass X n) :
    0≤rowClassMass r t :=
  classLaw_nonneg (fun (_ : Unit)=>r) (fun _=>hr) n () t

theorem rowClassMass_le_one {r : X → ℝ} (hr : r ∈ stdSimplex ℝ X)
    {n : ℕ} (t : TypeClass X n) : rowClassMass r t≤1 := by
  rw [←rowClassMass_normalized hr n]
  exact Finset.single_le_sum (fun y _=>rowClassMass_nonneg hr.1 y) (Finset.mem_univ t)

theorem rowClassMass_support_pos (r : X → ℝ) {n : ℕ} (t : TypeClass X n)
    (h : ∀ x,0<typeCount t x → 0<r x) : 0<rowClassMass r t := by
  rw [rowClassMass_eq]
  apply mul_pos (by exact_mod_cast Finset.card_pos.mpr (typeFiber_nonempty t))
  apply Finset.prod_pos
  intro x _
  by_cases h0 : typeCount t x=0
  · simp [h0]
  · exact pow_pos (h x (Nat.pos_of_ne_zero h0)) _

theorem rowClassMass_log (r : X → ℝ) {n : ℕ} (t : TypeClass X n)
    (h : ∀ x,0<typeCount t x → 0<r x) :
    Real.log (rowClassMass r t) =
      Real.log ((typeFiber t).card:ℝ) + ∑ x,(typeCount t x:ℝ)*Real.log (r x) := by
  have hf (x : X) : 0 < r x ^ typeCount t x := by
    by_cases h0 : typeCount t x=0
    · simp [h0]
    · exact pow_pos (h x (Nat.pos_of_ne_zero h0)) _
  have C : 0 < ((typeFiber t).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (typeFiber_nonempty t)
  rw [rowClassMass_eq,Real.log_mul C.ne' (Finset.prod_pos fun x _=>hf x).ne',
      Real.log_prod (fun x _=>(hf x).ne')]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact Real.log_pow (r x) (typeCount t x)

theorem rowClassMass_log_expected (r : X → ℝ) {n : ℕ} (hn : 0<n) (t : TypeClass X n)
    (h : ∀ x,0<typeCount t x → 0<r x) :
    Real.log (rowClassMass r t) =
      Real.log ((typeFiber t).card:ℝ)+(n:ℝ)*expected (empirical t) (fun x=>Real.log (r x)) := by
  rw [rowClassMass_log r t h,expected,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  unfold empirical
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hn']

/-- Exact log ratio of two type probabilities. Positivity is required only
on the type's support, allowing comparison to its own empirical law. -/
theorem type_log_ratio (r s : X → ℝ) {n : ℕ} (hn : 0<n) (t : TypeClass X n)
    (hr : ∀ x,0<typeCount t x → 0<r x) (hs : ∀ x,0<typeCount t x → 0<s x) :
    Real.log (rowClassMass r t)-Real.log (rowClassMass s t)=
      (n:ℝ)*(relEntropy (empirical t) s-relEntropy (empirical t) r) := by
  rw [rowClassMass_log_expected r hn t hr,rowClassMass_log_expected s hn t hs,
      relEntropy_diff,expected_sub]
  ring

theorem type_log_ratio_linear (r s : X → ℝ) {n : ℕ} (hn : 0<n) (t : TypeClass X n)
    (hr : ∀ x,0<typeCount t x → 0<r x) (hs : ∀ x,0<typeCount t x → 0<s x) :
    Real.log (rowClassMass r t)-Real.log (rowClassMass s t)=
      (n:ℝ)*expected (empirical t) (fun x=>Real.log (r x)-Real.log (s x)) := by
  rw [type_log_ratio r s hn t hr hs,relEntropy_diff]

/-- The upper type bound needs no multinomial estimate: divide by the
probability of this same type under its own empirical distribution. -/
theorem type_upper (r : X → ℝ) (hr : ∀ x,0<r x) {n : ℕ} (hn : 0<n) (t : TypeClass X n) :
    rowClassMass r t ≤ Real.exp (-(n:ℝ)*relEntropy (empirical t) r) := by
  have h := type_log_ratio r (empirical t) hn t (fun x _=>hr x)
    (fun x hx=>empirical_support hn t x hx)
  rw [relEntropy_self,zero_sub] at h
  have hp := rowClassMass_support_pos (empirical t) t (fun x hx=>empirical_support hn t x hx)
  have hu := rowClassMass_le_one (empirical_simplex hn t) t
  have hl : Real.log (rowClassMass (empirical t) t)≤0 :=
    Real.log_nonpos hp.le hu
  have hle : Real.log (rowClassMass r t)≤-(n:ℝ)*relEntropy (empirical t) r := by linarith
  have he := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (rowClassMass_support_pos r t (fun x _=>hr x))] at he
  exact he

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.typeClass_card_le
#print axioms Release007.StrictRaw.FFHT.classLaw_normalized
#print axioms Release007.StrictRaw.FFHT.type_upper
