import Release007.HarmonicWords
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # §5.2: dimension cutoff and the full invariant generated space

A word span from a nonzero seed stabilizes by dimension minus one, even for an
arbitrary family of noncommuting generators. The identities through cutoff d
then intertwine every generator on the *whole* generated subspace.
-/
open scoped Matrix
noncomputable section
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def wordStage (T : J → Operator D) (V : Submodule ℂ (D → ℂ)) (n : ℕ) : Submodule ℂ (D → ℂ) :=
  Submodule.span ℂ {z | ∃ (s : List J) (u : D → ℂ), s.length ≤ n ∧ u ∈ V ∧ z = wordsMul T s *ᵥ u}

lemma mem_wordStage_of_word (T : J → Operator D) (V : Submodule ℂ (D → ℂ)) {n : ℕ}
    (s : List J) (hs : s.length ≤ n) {u : D → ℂ} (hu : u ∈ V) :
    wordsMul T s *ᵥ u ∈ wordStage T V n := Submodule.subset_span ⟨s,u,hs,hu,rfl⟩

lemma wordStage_seed (T : J → Operator D) (V : Submodule ℂ (D → ℂ)) (n : ℕ) :
    V ≤ wordStage T V n := fun u hu => by
  simpa [wordsMul] using mem_wordStage_of_word T V ([] : List J) (Nat.zero_le n) hu

lemma wordStage_mono (T : J → Operator D) (V : Submodule ℂ (D → ℂ)) :
    Monotone (wordStage T V) := by
  intro n m h
  apply Submodule.span_mono
  rintro z ⟨s,u,hs,hu,rfl⟩
  exact ⟨s,u,hs.trans h,hu,rfl⟩

lemma wordStage_step (T : J → Operator D) (V : Submodule ℂ (D → ℂ)) (n : ℕ) (j : J)
    {v : D → ℂ} (hv : v ∈ wordStage T V n) : T j *ᵥ v ∈ wordStage T V (n+1) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s,u,hs,hu,rfl⟩ := hy
    simpa only [wordsMul, ← Matrix.mulVec_mulVec] using
      mem_wordStage_of_word T V (j::s) (by simpa using Nat.succ_le_succ hs) hu
  | zero => simpa only [Matrix.mulVec_zero] using (wordStage T V (n+1)).zero_mem
  | add x y _ _ hx hy => simpa only [Matrix.mulVec_add] using (wordStage T V (n+1)).add_mem hx hy
  | smul c x _ hx => simpa only [Matrix.mulVec_smul] using (wordStage T V (n+1)).smul_mem c hx

lemma wordStage_le_invariant (T : J → Operator D) {V W : Submodule ℂ (D → ℂ)} (hV : V ≤ W)
    (hS : ∀ j v, v ∈ W → T j *ᵥ v ∈ W) (n : ℕ) : wordStage T V n ≤ W := by
  apply Submodule.span_le.mpr
  rintro z ⟨s,u,hlen,hu,rfl⟩
  clear hlen
  induction s with
  | nil => simpa [wordsMul] using hV hu
  | cons j s ih => simpa only [wordsMul, ← Matrix.mulVec_mulVec] using hS j _ ih

omit [DecidableEq D] in
/-- Some plateau occurs *strictly before* the ambient dimension if the first
stage is nonzero. No assumption on growth once it plateaus is needed here. -/
lemma finite_chain_plateau (S : ℕ → Submodule ℂ (D → ℂ)) (hmono : Monotone S) (h0 : S 0 ≠ ⊥)
    {d : ℕ} (hd : Module.finrank ℂ (D → ℂ) ≤ d) : ∃ n < d, S n = S (n+1) := by
  by_contra! h
  have lower : ∀ k ≤ d, k+1 ≤ Module.finrank ℂ (S k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.one_le_iff_ne_zero.mpr (fun hz => h0 (Submodule.finrank_eq_zero.mp hz))
    | succ k ih =>
      intro hk
      have hlt : S k < S (k+1) := lt_of_le_of_ne (hmono (Nat.le_succ _)) (h k (by omega))
      have hi := ih (by omega)
      have hr := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have htop := (S d).finrank_le
  have hbot := lower d le_rfl
  omega

/-- All generators preserve the span of just the first d−1 levels, where
d is any upper bound for dimension and the seed subspace is nonzero. -/
theorem wordStage_invariant (T : J → Operator D) (V : Submodule ℂ (D → ℂ))
    (hv : V ≠ ⊥) {d : ℕ} (hd : Module.finrank ℂ (D → ℂ) ≤ d)
    (j : J) {z : D → ℂ} (hz : z ∈ wordStage T V (d-1)) :
    T j *ᵥ z ∈ wordStage T V (d-1) := by
  have hn : wordStage T V 0 ≠ ⊥ := fun h => hv (eq_bot_iff.mpr (h ▸ wordStage_seed T V 0))
  obtain ⟨n,hnd,heq⟩ := finite_chain_plateau (wordStage T V) (wordStage_mono T V) hn hd
  have hclose : ∀ k u, u ∈ wordStage T V n → T k *ᵥ u ∈ wordStage T V n := by
    intro k u hu
    exact heq ▸ wordStage_step T V n k hu
  have htop := wordStage_le_invariant T (wordStage_seed T V n) hclose (d-1)
  exact (wordStage_mono T V (show n ≤ d-1 by omega)) (hclose j z (htop hz))

/-- The intertwiner sends the full target level into the matching source level.
Zero image on the seed is the special case W=⊥. -/
theorem wordStage_map (T : J → Operator D) (S : J → Operator E) (γ : J → ℂ)
    (L : Matrix E D ℂ) (V : Submodule ℂ (D → ℂ)) (W : Submodule ℂ (E → ℂ)) (n : ℕ)
    (hseed : ∀ v ∈ V, L *ᵥ v ∈ W)
    (he : ∀ v ∈ V, ∀ s : List J, s.length ≤ n →
      L *ᵥ (wordsMul T s *ᵥ v) = (s.map γ).prod • (wordsMul S s *ᵥ (L *ᵥ v)))
    {z : D → ℂ} (hz : z ∈ wordStage T V n) : L *ᵥ z ∈ wordStage S W n := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s,v,hs,hv,rfl⟩ := hz
    rw [he v hv s hs]
    exact (wordStage S W n).smul_mem _ (mem_wordStage_of_word S W s hs (hseed v hv))
  | zero => simp only [Matrix.mulVec_zero, Submodule.zero_mem]
  | add x y _ _ hx hy => simpa only [Matrix.mulVec_add] using (wordStage S W n).add_mem hx hy
  | smul c x _ hx => simpa only [Matrix.mulVec_smul] using (wordStage S W n).smul_mem c hx

/-- Having exact word identities up to n+1 (not merely n) suffices for
scaled generator intertwining on the *entire* length-n span. -/
theorem generator_intertwines_on_wordStage (T : J → Operator D) (S : J → Operator E)
    (γ : J → ℂ) (L : Matrix E D ℂ) (V : Submodule ℂ (D → ℂ)) (n : ℕ)
    (he : ∀ v ∈ V, ∀ s : List J, s.length ≤ n+1 →
      L *ᵥ (wordsMul T s *ᵥ v) = (s.map γ).prod • (wordsMul S s *ᵥ (L *ᵥ v)))
    (j : J) {z : D → ℂ} (hz : z ∈ wordStage T V n) :
    L *ᵥ (T j *ᵥ z) = γ j • (S j *ᵥ (L *ᵥ z)) := by
  induction hz using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨s,v,hs,hv,rfl⟩ := hz
    rw [he v hv s (by omega)]
    simpa only [wordsMul,List.map_cons,List.prod_cons, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul,smul_smul] using he v hv (j::s) (by simpa using Nat.succ_le_succ hs)
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.mulVec_add,smul_add,hx,hy]
  | smul c x _ hx => simp only [Matrix.mulVec_smul,hx,smul_comm (γ j) c]

end Release007.Harmonic

