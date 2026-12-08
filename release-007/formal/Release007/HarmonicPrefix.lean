import Release007.HarmonicFrames
/-! # Existence of complete, finite, strictly descending canonical prefix decompositions -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J : Type v} [Fintype J] [DecidableEq J]

structure TopHeight {D : Type*} [Fintype D] (G H : Operator D) (M : ℝ) : Prop where
  positive : 0<M
  upper : ((M:ℂ) • G-H).PosSemidef
  attained : ∃ v : D → ℂ, v ≠ 0 ∧ ((M:ℂ) • G-H) *ᵥ v=0

theorem topHeight_unique {D : Type*} [Fintype D] {G H : Operator D} (hg : G.PosDef)
    {M N : ℝ} (hm : TopHeight G H M) (hn : TopHeight G H N) : M = N := by
  have lower {a b : ℝ} (hc : TopHeight G H a) (hb : TopHeight G H b) : a ≤ b := by
    obtain ⟨v,hv,he⟩ := hc.attained
    have hq := quadratic_nonneg hb.upper v
    have eq : quadratic ((a:ℂ) • G-H) v = 0 := by simp only [quadratic,he,dotProduct_zero,Complex.zero_re]
    rw [quadratic_sub,quadratic_real_smul] at eq hq
    exact (mul_le_mul_iff_left₀ (quadratic_pos hg hv)).mp (by linarith)
  exact le_antisymm (lower hm hn) (lower hn hm)

abbrev prefixSpace {D : Type*} [Fintype D] [DecidableEq D] (d : ℕ) (u : J → ℝ)
    (A : Option J → Operator D) (H : Operator D) (M : ℝ) : Submodule ℂ (D → ℂ) :=
  wordStage (relative A) (contact M (normalizedMean d u A) H) (d-1)

/-- A finite, proof-relevant sequence of concrete isometric prefix/suffix
splits. The new mean is recomputed from compressed states at *every step*.
Ambient dimensions and top heights strictly decrease. -/
inductive PrefixTree (d : ℕ) (u : J → ℝ) : (n:ℕ) → (Option J → Operator (Fin n)) →
    Operator (Fin n) → ℝ → Type v
  | last {n A H M} (hTop : TopHeight (normalizedMean d u A) H M)
      (hfull : prefixSpace d u A H M = ⊤) : PrefixTree d u n A H M
  | next {n A H M} (hTop : TopHeight (normalizedMean d u A) H M)
      {r m : ℕ} (hr : 0<r) (hm : 0<m) (hlt : m < n)
      (U : Matrix (Fin n) (Fin r) ℂ) (V : Matrix (Fin n) (Fin m) ℂ)
      (hU : Uᴴ*U=1) (hV : Vᴴ*V=1)
      (hprefix : LinearMap.range U.mulVecLin = prefixSpace d u A H M)
      (horth : Uᴴ*V=0) (hcomplete : U*Uᴴ + V*Vᴴ=1)
      {N : ℝ} (hdesc : N<M) (rest : PrefixTree d u m (fun j => Vᴴ*A j*V) (Vᴴ*H*V) N) :
      PrefixTree d u n A H M

theorem prefix_at_height (d : ℕ) (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1) (n : ℕ) :
    ∀ (A : Option J → Operator (Fin n)) (H : Operator (Fin n)), (∀ j, (A j).PosDef) → H.PosDef →
      ∀ M : ℝ, TopHeight (normalizedMean d u A) H M → Nonempty (PrefixTree d u n A H M) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A H ha hh M htop
    obtain ⟨v,hv,hker⟩ := htop.attained
    let W := prefixSpace d u A H M
    have hW : W ≠ ⊥ := by
      intro he
      have h : v ∈ W := wordStage_seed _ _ _ (show v ∈ contact M (normalizedMean d u A) H from hker)
      exact hv (by simpa only [he,Submodule.mem_bot] using h)
    obtain ⟨r,hr,U,hU,hR,hcases⟩ := orthogonal_suffix W hW
    rcases hcases with hl | ⟨m,hm,hlt,V,hV,_hVran,ho,hpart⟩
    · exact ⟨.last htop hl⟩
    · have hltn : m < n := by simpa using hlt
      haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      have hinj := Release007.Induction.isoFrame_injective hV
      have hk : LinearMap.ker (((M:ℂ) • normalizedMean d u A - H).mulVecLin) ≤
          LinearMap.range U.mulVecLin := hR ▸ wordStage_seed _ _ _
      have hd := frame_removes_kernel _ U V hU hV ho hk
      obtain ⟨N,hN,hNM,hupper,x,hx,hxker⟩ := suffix_attained_descent u hu hs A ha H hh M htop.positive htop.upper V hinj hd
      obtain ⟨tail⟩ := ih m hltn (fun j => Vᴴ*A j*V) (Vᴴ*H*V)
        (fun j => (ha j).conjTranspose_mul_mul_same hinj) (hh.conjTranspose_mul_mul_same hinj) N
        ⟨hN,hupper,x,hx,hxker⟩
      exact ⟨.next htop hr hm hltn U V hU hV hR ho hpart hNM tail⟩

/-- The (untruncated in stages) orthogonal canonical prefix decomposition
exists for every faithful tuple of arbitrary positive size. -/
theorem canonical_prefix_exists (d : ℕ) (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (n:ℕ) [Nonempty (Fin n)] (A : Option J → Operator (Fin n)) (H : Operator (Fin n))
    (ha : ∀ j,(A j).PosDef) (hh : H.PosDef) :
    ∃ M : ℝ, Nonempty (PrefixTree d u n A H M) := by
  obtain ⟨M,hM,hg,v,hv,he⟩ := generalized_apex (mean_pd_all d u hu hs A ha) hh
  exact ⟨M,prefix_at_height d u hu hs n A H ha hh M ⟨hM,hg,v,hv,he⟩⟩

end Release007.Harmonic
