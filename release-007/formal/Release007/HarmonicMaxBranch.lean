import Release007.HarmonicJointScores
/-! # Genuine maximal-branch extraction from raw physical rows and abstract flags -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J E I : Type*} [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E] [Fintype I]
variable {F : I→Type*} [∀i,Fintype (F i)] [∀i,DecidableEq (F i)] {d:ℕ}

/-- On a maximizing target the *fixed abstract prefix* computed on its
unscaled tuple pulls back to the precomputed source prefix on each tied
branch, vanishes on every lower source, and intertwines every generator on the
whole target prefix. No commutation of states, no equality hypothesis for
the harmonic integral, and no presupposed physical grade matching. -/
theorem maximal_physical_branch (hd : 0<d) (u : J→ℝ) (hu : ∀j,0<u j) (hs : ∑j,u j<1)
    (A : (i:I)→ Option J→Operator (F i)) (H : (i:I)→Operator (F i))
    (B : Option J→Operator E) (T : Operator E)
    (ha : ∀i j,(A i j).PosDef) (hb : ∀j,(B j).PosDef)
    (p : I→Option J→ℝ) (q : Option J→ℝ) (hp : ∀i j,0<p i j) (hq : ∀j,0<q j)
    (a : I→ℝ) (b : ℝ) (hap : ∀i,0<a i) (hbp : 0<b)
    (K : (i:I)→Matrix E (F i) ℂ)
    (he : ∀j,∑i,K i*scaleFamily (p i) (A i) j*(K i)ᴴ=scaleFamily q B j)
    (haex : ∑i,K i*((a i:ℂ) • H i)*(K i)ᴴ=(b:ℂ) • T)
    (m : I→ℝ) (M : ℝ)
    (hm : ∀i,TopHeight (normalizedMean d u (A i)) (H i) (m i)) (hM : TopHeight (normalizedMean d u B) T M)
    (hbound : ∀i,physicalHeight u (p i) (a i) (m i) ≤ physicalHeight u q b M)
    (i : I) :
    (physicalHeight u (p i) (a i) (m i) = physicalHeight u q b M →
      ∀x∈prefixSpace d u B T M,(K i)ᴴ*ᵥx ∈ prefixSpace d u (A i) (H i) (m i)) ∧
    (physicalHeight u (p i) (a i) (m i) < physicalHeight u q b M →
      ∀x∈prefixSpace d u B T M,(K i)ᴴ*ᵥx=0) ∧
    (∀ j x,x∈prefixSpace d u B T M → (K i)ᴴ*ᵥ(relative B j*ᵥx)=
      (anchorRatio (p i) j / anchorRatio q j) • (relative (A i) j *ᵥ ((K i)ᴴ*ᵥx))) := by
  let top := physicalHeight u q b M
  let hsrc := fun i => physicalHeight u (p i) (a i) (m i)
  let G := fun i => normalizedMean d u (scaleFamily (p i) (A i))
  let h := fun i => (a i:ℂ) • H i
  let V := contact M (normalizedMean d u B) T
  let Wi := contact (m i) (normalizedMean d u (A i)) (H i)
  let γ := fun j => anchorRatio (p i) j / anchorRatio q j
  have hpTop := physical_attained_height u hu hs B T hb q hq b M hbp hM
  have hpSrc (k:I) : TopHeight (G k) (h k) (hsrc k) :=
    physical_attained_height u hu hs (A k) (H k) (ha k) (p k) (hp k) (a k) (m k) (hap k) (hm k)
  have hG (k:I) : (G k).PosDef := mean_pd_all d u hu hs _
    (fun j => (ha k j).smul (Complex.zero_lt_real.mpr (hp k j)))
  have hl (k:I) := top_bound_mono (hG k) (hbound k) (hpSrc k).upper
  have pull (v : E→ℂ) (hv : v∈V) := physical_contact_words u hu hs p q hp hq A B K ha hb he top hpTop.positive h
    ((b:ℂ) • T) hl haex v (by rwa [physical_contact_eq u hu hs B T hb q hq b M hbp])
  have hw (v : E→ℂ) (hv : v∈V) (s:List J) (hs':s.length≤d) :
      (K i)ᴴ*ᵥ(wordsMul (relative B) s*ᵥv)=(s.map γ).prod • (wordsMul (relative (A i)) s*ᵥ((K i)ᴴ*ᵥv)) :=
    (pull v hv).2 i s hs'
  refine ⟨fun eq => ?_,fun lt => ?_,?_⟩
  · have hmseed (v : E→ℂ) (hv : v∈V) : (K i)ᴴ*ᵥv ∈ Wi := by
      have h' : (K i)ᴴ*ᵥv ∈ contact top (G i) (h i) := (pull v hv).1 i
      change (K i)ᴴ*ᵥv ∈ contact (m i) (normalizedMean d u (A i)) (H i)
      rw [← physical_contact_eq u hu hs (A i) (H i) (ha i) (p i) (hp i) (a i) (m i) (hap i),eq]
      exact h'
    exact (full_prefix_from_contact (relative B) (relative (A i)) γ (K i)ᴴ V Wi hd hmseed hw).1
  · have hz (v : E→ℂ) (hv : v∈V) : (K i)ᴴ*ᵥv=0 :=
      strict_height_zero lt (G i) (h i) (hG i) (hpSrc i).upper ((pull v hv).1 i)
    exact lower_source_kills_prefix (relative B) (relative (A i)) γ (K i)ᴴ V hz hw
  · intro j x hx
    exact generator_intertwines_on_wordStage (relative B) (relative (A i)) γ (K i)ᴴ V _
      (fun v hv s hn => hw v hv s (by omega)) j hx

end Release007.Harmonic
