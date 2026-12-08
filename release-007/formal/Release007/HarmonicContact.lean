import Release007.HarmonicApex

/-! # From a maximizing physical target to each individual branch on its cyclic span -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {d : ℕ}

/-- The anchor-to-letter ratio multiplying the relative operator when a
physical column scales the abstract flag matrices. -/
def anchorRatio (p : Option J → ℝ) (j : J) : ℂ := (p none / p (some j) : ℝ)

omit [Fintype J] [DecidableEq J] in
lemma relative_scaleFamily (p : Option J → ℝ) (hp : ∀ j,0 < p j)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) :
    relative (scaleFamily p A) = fun j => anchorRatio p j • relative A j := by
  funext j
  simp only [relative,scaleFamily,inv_pos_scale _ (ha _) (hp _),Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    anchorRatio,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_inv_mul,mul_comm]

omit [Fintype J] [DecidableEq J] in
lemma anchor_product_ne_zero (p : Option J → ℝ) (hp : ∀ j,0 < p j) (s : List J) :
    (s.map (anchorRatio p)).prod ≠ 0 := by
  induction s with
  | nil => simp
  | cons j s hi =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (hp none) (hp (some j))).ne') hi

omit [Fintype J] [DecidableEq J] in
lemma anchor_product_scale (p q : Option J → ℝ) (hq : ∀ j,0 < q j) (s : List J) :
    (s.map (anchorRatio q)).prod * (s.map (fun j => anchorRatio p j / anchorRatio q j)).prod =
      (s.map (anchorRatio p)).prod := by
  induction s with
  | nil => simp
  | cons j s ih =>
    simp only [List.map_cons,List.prod_cons]
    have ne : anchorRatio q j ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos (hq _) (hq _)).ne'
    calc
      _ = (anchorRatio q j * (anchorRatio p j / anchorRatio q j)) *
        ((s.map (anchorRatio q)).prod * (s.map (fun k => anchorRatio p k / anchorRatio q k)).prod) := by ring
      _ = _ := by rw [ih]; field_simp [ne]

omit [Fintype J] [DecidableEq J] in
/-- Reinterpret the identities for the raw, physically scaled matrices as
the precise ratio-scaled Eq. (22) on the unweighted helper flags. -/
theorem unscale_words (p q : Option J → ℝ) (hp : ∀ j,0 < p j) (hq : ∀ j,0 < q j)
    (A : Option J → Operator D) (B : Option J → Operator E) (ha : ∀ j,(A j).PosDef) (hb : ∀ j,(B j).PosDef)
    (K : Matrix E D ℂ) (s : List J) (v : E → ℂ)
    (he : Kᴴ *ᵥ (wordsMul (relative (scaleFamily q B)) s *ᵥ v) =
      wordsMul (relative (scaleFamily p A)) s *ᵥ (Kᴴ *ᵥ v)) :
    Kᴴ *ᵥ (wordsMul (relative B) s *ᵥ v) =
      (s.map (fun j => anchorRatio p j / anchorRatio q j)).prod • (wordsMul (relative A) s *ᵥ (Kᴴ *ᵥ v)) := by
  rw [relative_scaleFamily q hq B hb,relative_scaleFamily p hp A ha] at he
  simp only [wordsMul_scale,Matrix.smul_mulVec,Matrix.mulVec_smul] at he
  apply smul_right_injective _ (anchor_product_ne_zero q hq s)
  simp only [smul_smul,anchor_product_scale p q hq]
  exact he

abbrev contact (M : ℝ) (G H : Operator E) : Submodule ℂ (E → ℂ) :=
  LinearMap.ker (((M:ℂ) • G - H).mulVecLin)

section Comparison
variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i,Fintype (F i)] [∀ i,DecidableEq (F i)]

/-- A true contact vector for the coupled comparison forces the entire ordered
Eq. (22), not merely a consequence assuming equality in the harmonic mean.
Here p and q are physical denominator columns and h,H are the raw apex
operators (including the physical scalar). No branchwise equality is assumed. -/
theorem physical_contact_words (u : J → ℝ) (hu : ∀ j,0<u j) (hs : ∑ j,u j<1)
    (p : I → Option J → ℝ) (q : Option J → ℝ) (hp : ∀ i j,0 < p i j) (hq : ∀ j,0 < q j)
    (A : (i : I) → Option J → Operator (F i)) (B : Option J → Operator E)
    (K : (i : I) → Matrix E (F i) ℂ) (ha : ∀ i j,(A i j).PosDef) (hb : ∀ j,(B j).PosDef)
    (hB : ∀ j, ∑ i,K i*scaleFamily (p i) (A i) j*(K i)ᴴ = scaleFamily q B j)
    (M : ℝ) (hM : 0 < M) (h : (i : I) → Operator (F i)) (H : Operator E)
    (hbound : ∀ i, ((M:ℂ) • normalizedMean d u (scaleFamily (p i) (A i)) - h i).PosSemidef)
    (hex : ∑ i,K i*h i*(K i)ᴴ = H)
    (v : E → ℂ) (hv : v ∈ contact M (normalizedMean d u (scaleFamily q B)) H) :
    (∀ i,(K i)ᴴ *ᵥ v ∈ contact M (normalizedMean d u (scaleFamily (p i) (A i))) (h i)) ∧
    ∀ (i:I) (s : List J), s.length ≤ d →
    (K i)ᴴ *ᵥ (wordsMul (relative B) s *ᵥ v) =
      (s.map (fun j => anchorRatio (p i) j / anchorRatio q j)).prod • (wordsMul (relative (A i)) s *ᵥ ((K i)ᴴ *ᵥ v)) := by
  let A' := fun (i:I) => scaleFamily (p i) (A i)
  let B' := scaleFamily q B
  have ha' (i j) : (A' i j).PosDef := (ha i j).smul (Complex.zero_lt_real.mpr (hp i j))
  have hb' (j) : (B' j).PosDef := (hb j).smul (Complex.zero_lt_real.mpr (hq j))
  have hT := transformer_all (d:=d) u hu hs A' K B' ha' hB hb'
  have sat := apex_saturation M hM _ H _ h K hT hbound hex v hv
  refine ⟨sat.2,?_⟩
  intro i s hlen
  apply unscale_words (p i) q (hp i) hq (A i) B (ha i) hb (K i) s v
  exact equality_words_all u hu hs A' K B' ha' hB hb' v ((quadratic_zero_iff hT v).mpr sat.1) i s hlen

end Comparison
end Release007.Harmonic
