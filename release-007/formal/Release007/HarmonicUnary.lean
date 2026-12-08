import Release007.HarmonicNormalize
/-! # Single-denominator specialization and unified mean API -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] {d:ℕ}

lemma unary_aux [IsEmpty J] (d : ℕ) (z : J → ℝ) : auxiliaryScalar d z=1 := by
  rw [auxiliaryScalar,parallelSum,Fintype.sum_option]
  simp [wordFactor]

lemma unary_normalizer [IsEmpty J] (d : ℕ) (u : J → ℝ) : normalizer d u=1 := by
  rw [normalizer,Measure.volume_pi_eq_dirac (fun _ : J => (0:ℝ))]
  simp [logWeight,unary_aux]

theorem unary_mean [IsEmpty J] (d : ℕ) (u : J → ℝ) (A : Option J → Operator D) (ha : (A none).PosDef) :
    normalizedMean d u A=A none := by
  have he : A=fun _ => A none := by
    funext k
    cases k with
    | none => rfl
    | some j => exact isEmptyElim j
  calc
    _ = normalizedMean d u (fun _ : Option J => A none) := congrArg (normalizedMean d u) he
    _ = _ := by rw [normalizedMean,integrated_constant d u (A none) ha,unary_normalizer,inv_one,one_smul,one_smul]

theorem mean_pd_all (d : ℕ) (u : J → ℝ) (hu : ∀j,0<u j) (hs : ∑j,u j<1)
    (A : Option J → Operator D) (ha : ∀j,(A j).PosDef) : (normalizedMean d u A).PosDef := by
  cases isEmpty_or_nonempty J with
  | inl h => rw [unary_mean d u A (ha none)];exact ha none
  | inr h => exact normalizedMean_pd d u hu hs A ha

theorem mean_homogeneous_all (d : ℕ) (u : J → ℝ) (hu : ∀j,0<u j) (hs : ∑j,u j<1)
    (p : Option J → ℝ) (hp : ∀j,0<p j) (A : Option J → Operator D) (ha : ∀j,(A j).PosDef) :
    normalizedMean d u (scaleFamily p A) = (scaleWeight u p:ℂ) • normalizedMean d u A := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    rw [unary_mean d u _ ((ha none).smul (Complex.zero_lt_real.mpr (hp none))),unary_mean d u _ (ha none)]
    simp [scaleWeight,scaleFamily]
  | inr h => exact normalized_homogeneous d u hu hs p hp A ha

variable {I : Type*} [Fintype I] {F : I → Type*} [∀i,Fintype (F i)] [∀i,DecidableEq (F i)]

theorem transformer_all (u : J → ℝ) (hu : ∀j,0<u j) (hs : ∑j,u j<1)
    (A : (i:I)→Option J→Operator (F i)) (K : (i:I)→Matrix E (F i) ℂ) (B : Option J→Operator E)
    (ha : ∀i j,(A i j).PosDef) (hB : ∀j,∑i,K i*A i j*(K i)ᴴ=B j) (hb : ∀j,(B j).PosDef) :
    (normalizedMean d u B - ∑i,K i*normalizedMean d u (A i)*(K i)ᴴ).PosSemidef := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    simp_rw [unary_mean d u B (hb none),unary_mean d u _ (ha _ none),hB,sub_self]
    exact Matrix.PosSemidef.zero
  | inr h => exact normalized_transformer u hu hs A K B ha hB hb

theorem equality_words_all (u : J → ℝ) (hu : ∀j,0<u j) (hs : ∑j,u j<1)
    (A : (i:I)→Option J→Operator (F i)) (K : (i:I)→Matrix E (F i) ℂ) (B : Option J→Operator E)
    (ha : ∀i j,(A i j).PosDef) (hB : ∀j,∑i,K i*A i j*(K i)ᴴ=B j) (hb : ∀j,(B j).PosDef)
    (v : E→ℂ) (he : quadratic (normalizedMean d u B - ∑i,K i*normalizedMean d u (A i)*(K i)ᴴ) v=0)
    (i:I) (w:List J) (hlen:w.length≤d) :
    (K i)ᴴ*ᵥ(wordsMul (relative B) w*ᵥv)=wordsMul (relative (A i)) w *ᵥ ((K i)ᴴ*ᵥv) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    cases w with
    | nil => simp [wordsMul]
    | cons j => exact isEmptyElim j
  | inr h => exact normalized_equality_words u hu hs A K B ha hB hb v he i w hlen

end Release007.Harmonic
