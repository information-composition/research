import Release007.HarmonicPrefix
/-! # Propagation at an actual coupled height, including exclusion of target-only maxima -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J E D : Type*} [Fintype J] [DecidableEq J]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] {d : ℕ}

omit [Fintype D] [DecidableEq D] in
lemma top_bound_mono {G H : Operator D} (hg : G.PosDef) {M N : ℝ} (hle : N≤M)
    (h : ((N:ℂ) • G-H).PosSemidef) : ((M:ℂ) • G-H).PosSemidef := by
  have eq : (M:ℂ) • G - H = (((M-N:ℝ):ℂ) • G) + ((N:ℂ) • G-H) := by
    rw [Complex.ofReal_sub,sub_smul];abel
  rw [eq]
  exact (hg.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hle))).add h

section Branch
variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]

/-- Nonzero output denominator on a contact vector rules out a target
strictly above every source height. This uses the true aggregate CP equations,
not existence of an already matching source or a prepared coupling. -/
theorem no_target_above_sources (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (A : (i:I)→ Option J → Operator (F i)) (B : Option J → Operator E)
    (K : (i:I)→Matrix E (F i) ℂ) (ha : ∀ i j,(A i j).PosDef) (hb : ∀ j,(B j).PosDef)
    (hB : ∀ j,∑ i,K i*A i j*(K i)ᴴ=B j)
    (h : (i:I)→Operator (F i)) (H : Operator E) (hH : ∑ i,K i*h i*(K i)ᴴ=H)
    (m : I → ℝ) (M : ℝ) (hi : ∀ i,TopHeight (normalizedMean d u (A i)) (h i) (m i))
    (ht : TopHeight (normalizedMean d u B) H M) : ∃ i, M ≤ m i := by
  classical
  by_contra! hlt
  obtain ⟨v,hv,hv0⟩ := ht.attained
  have hG (i) := mean_pd_all d u hu hs (A i) (ha i)
  obtain ⟨_,htop⟩ := apex_saturation M ht.positive _ H _ h K (transformer_all u hu hs A K B ha hB hb)
    (fun i => top_bound_mono (hG i) (hlt i).le (hi i).upper) hH v hv0
  have hzero (i) : (K i)ᴴ*ᵥv=0 := strict_height_zero (hlt i) _ _ (hG i) (hi i).upper (htop i)
  have hn := quadratic_pos (hb none) hv
  rw [←hB none,quadratic_sum] at hn
  simp_rw [quadratic_mul_push,hzero,quadratic,Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re] at hn
  simpa using hn

omit [Fintype J] [DecidableEq J] in
/-- Eq. (22) and adjoint contact transport give all generator identities
on the whole selected prefix, and move it inside its matching source prefix. -/
theorem full_prefix_from_contact (T : J → Operator E) (S : J → Operator D) (γ : J → ℂ)
    (L : Matrix D E ℂ) (V : Submodule ℂ (E→ℂ)) (W : Submodule ℂ (D→ℂ)) (hd : 0<d)
    (hseed : ∀v∈V,L*ᵥv∈W)
    (he : ∀v∈V,∀ s : List J,s.length≤d →
      L*ᵥ(wordsMul T s*ᵥ v)=(s.map γ).prod • (wordsMul S s *ᵥ (L*ᵥv))) :
    (∀ x∈wordStage T V (d-1), L *ᵥ x ∈ wordStage S W (d-1)) ∧
      ∀ j x, x∈wordStage T V (d-1) → L*ᵥ(T j*ᵥx)=γ j • (S j*ᵥ(L*ᵥx)) := by
  refine ⟨fun _ hx => wordStage_map T S γ L V W _ hseed (fun v hv s hs => he v hv s (by omega)) hx,?_⟩
  intro j x hx
  exact generator_intertwines_on_wordStage T S γ L V _ (fun v hv s hs => he v hv s (by omega)) j hx

omit [Fintype J] [DecidableEq J] in
/-- A lower source kills the entire cyclic target prefix, not just its
seed space, whenever the true ordered-word identities hold. -/
theorem lower_source_kills_prefix (T : J → Operator E) (S : J → Operator D) (γ : J → ℂ)
    (L : Matrix D E ℂ) (V : Submodule ℂ (E→ℂ)) (hseed : ∀v∈V,L*ᵥv=0)
    (he : ∀v∈V,∀ s : List J,s.length≤d →
      L*ᵥ(wordsMul T s*ᵥ v)=(s.map γ).prod • (wordsMul S s *ᵥ (L*ᵥv))) :
    ∀ x ∈ wordStage T V (d-1), L *ᵥ x=0 := by
  have hz : wordStage S ⊥ (d-1) ≤ ⊥ := wordStage_le_invariant S (le_refl _)
    (fun j x hx => by simp only [Submodule.mem_bot] at hx ⊢; rw [hx,Matrix.mulVec_zero]) _
  intro x hx
  exact hz (wordStage_map T S γ L V ⊥ _ hseed (fun v hv s hs => he v hv s (by omega)) hx)

end Branch
end Release007.Harmonic
