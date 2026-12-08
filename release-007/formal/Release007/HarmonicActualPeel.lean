import Release007.HarmonicStrictPeel
import Release007.HarmonicShiftSpectrum
import Release007.HarmonicDirectionScore
/-! # Exact mass surplus and all high-grade converters yield the full/strict dichotomy locally -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I G E X Y F:Type} [Fintype I] [AddCommGroup G] [DecidableEq G] [AddCommGroup E] [DecidableEq E]
  [Fintype X] [Fintype Y] [Fintype F]

abbrev heightLaw (a:X→Aug G E) (b:Y→Aug G E) (p:Table I X) (q:Table I Y) (g:F→Aug G E)
    (D:Table I F) (i:I) (T:G) :=fun h=>heightPoly a b (p i) (q i) g (D i) (T,h)

theorem actual_height_peel (p:Table I X) (q:Table I Y) (a:X→Aug G E) (b:Y→Aug G E) (g:F→Aug G E)
    (D:Table I F) (i:I) (T:G) (β:I→ℝ) (c:ℝ)
    (hp:∀z:ExternalOcc a g T,Graded.score β (Graded.sectorTable p (extGrade ∘ a) (extGrade ∘ g) D T) z=(hcTotal a g T z).1+c)
    (hq:∀w:ExternalOcc b g T,Graded.score β (Graded.sectorTable q (extGrade ∘ b) (extGrade ∘ g) D T) w=(hcTotal b g T w).1+c)
    (top:Induction.positiveTopLaw (heightLaw a b p q g D i T))
    (maps:∀h,Induction.heightBelow (heightLaw a b p q g D i T) h→∀η,
      Graded.classicalSector p q a b g D ((T,h),η)) :
    ∃P:Graded.SectorPeel p q (extGrade ∘ a) (extGrade ∘ b) (extGrade ∘ g) D T,
      (heightLaw a b p q g D i T=0→P.Full) ∧ (heightLaw a b p q g D i T≠0→P.Strict β) := by
  let P:=Graded.sectorTable p (extGrade ∘ a) (extGrade ∘ g) D T
  let Q:=Graded.sectorTable q (extGrade ∘ b) (extGrade ∘ g) D T
  let s:=hcTotal a g T
  let t:=hcTotal b g T
  let δ:=heightLaw a b p q g D i T
  rcases top with zero|⟨h,lead⟩
  · have hhigh (v):Induction.heightBelow δ v:=by change Induction.heightBelow (heightLaw a b p q g D i T) v;rw [zero];intro _ _;rfl
    have maps' (v:ℝ×E):∃K,Substochastic K ∧ Converts (baseAt P s v) (baseAt Q t v) K:=
      local_fiber_kernel p q a b g D T v (maps v.1 (hhigh _) v.2)
    obtain ⟨L,good⟩:=all_heights_full P Q s t maps'
    exact ⟨L,fun _=>good,fun hn=>(hn zero).elim⟩
  · have maps' (v:ℝ×E) (hv:h≤v.1):∃K,Substochastic K ∧ Converts (baseAt P s v) (baseAt Q t v) K:=
      local_fiber_kernel p q a b g D T v (maps v.1 ((Induction.positiveLead_below_iff lead).mpr hv) v.2)
    have gap:=lead.1
    change 0<heightPoly a b (p i) (q i) g (D i) (T,h) at gap
    rw [heightPoly_sector_gap a b p q g D i T h,sub_pos] at gap
    obtain ⟨L,strict⟩:=threshold_peel P Q s t Prod.fst h maps' β c hp hq i gap
    have hn:δ≠0:=fun eq=>(lead.1.ne' (congrFun eq h)).elim
    exact ⟨L,fun zero=>(hn zero).elim,fun _=>strict⟩

theorem heightMix_zero_iff {S:Type} [Fintype S] (μ:S→ℝ→ℝ) (h w:S→ℝ) (hw:∀s,0<w s) (hl:∀s,Induction.positiveTopLaw (μ s)) :
    Induction.heightMix μ h w=0 ↔ ∀s,μ s=0 := by
  constructor
  · intro e s
    by_contra hn
    obtain ⟨j,z,_,hm,_⟩:=Induction.top_of_heightMix μ h w hw hl ⟨s,hn⟩
    exact hm.1.ne' (congrFun e _)
  · intro e;funext z
    simp only [Induction.heightMix,e,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

theorem heightMix_top_law {S:Type} [Fintype S] (μ:S→ℝ→ℝ) (h w:S→ℝ) (hw:∀s,0<w s) (hl:∀s,Induction.positiveTopLaw (μ s)) :
    Induction.positiveTopLaw (Induction.heightMix μ h w) := by
  classical
  by_cases e:∀s,μ s=0
  · exact Or.inl ((heightMix_zero_iff μ h w hw hl).mpr e)
  · push_neg at e
    obtain ⟨s,z,_,hy,_⟩:=Induction.top_of_heightMix μ h w hw hl e
    exact Or.inr ⟨_,hy⟩

end Release007.Harmonic
