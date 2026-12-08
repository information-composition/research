import Release007.HarmonicGluingSignal
/-! # Reading tropical comparisons off the actual mixed converter
A rare input can be deposited at any spectator label. For a bulk target one
must bound its actual score by a suitable spectator score; for a rare target
the SAME spectator suffices. No control on the finite spectator dimension. -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C M F X Y G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype M] [DecidableEq M]
    [Fintype F] [DecidableEq F] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable (B:RawFlagTable I C) (R:M→RawFlagTable I C) (v:Table I M) (F₀:Table I F) (hv:Positive v) (hf:Positive F₀)
variable (d:C→G) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (t:G)
variable (D:(m:M)→Peel ((R m).sector p a d t) ((R m).sector q b d t))

def rareInput (m:M) (u:(D m).Unused) (f:F):(bulkRarePeel B R v F₀ hv hf d p q a b t D).Unused:=
  (unusedEquiv _ _ _ _ _ _ _ _ _ (rareParts B R d p q a b t D)).symm ⟨some (m,f),u⟩
def rareOutput (m:M) (u:(D m).Unfilled) (f:F):(bulkRarePeel B R v F₀ hv hf d p q a b t D).Unfilled:=
  (unfilledEquiv _ _ _ _ _ _ _ _ _ (rareParts B R d p q a b t D)).symm ⟨some (m,f),u⟩
def bulkOutput (u:Occ b (flagGrades d B.label) t):(bulkRarePeel B R v F₀ hv hf d p q a b t D).Unfilled:=
  (unfilledEquiv _ _ _ _ _ _ _ _ _ (rareParts B R d p q a b t D)).symm ⟨none,⟨u,rfl⟩⟩

theorem output_cases (y:(bulkRarePeel B R v F₀ hv hf d p q a b t D).Unfilled):
    (∃u,y=bulkOutput B R v F₀ hv hf d p q a b t D u) ∨
     (∃m u f,y=rareOutput B R v F₀ hv hf d p q a b t D m u f):=by
  let e:=unfilledEquiv (rareComponent B R) (rareWeight v F₀) (rareWeight_pos hv hf) d p q a b t (rareParts B R d p q a b t D)
  obtain ⟨s,u,h⟩:=(show ∃s u,e y=⟨s,u⟩ from ⟨(e y).1,(e y).2,rfl⟩)
  cases s with
  | none=>exact Or.inl ⟨u.val,e.injective (by simpa only [bulkOutput,Equiv.apply_symm_apply] using h)⟩
  | some s=>exact Or.inr ⟨s.1,u,s.2,e.injective (by simpa only [rareOutput,Equiv.apply_symm_apply] using h)⟩

theorem input_score_at (hp:Positive p) (β:I→ℝ) (m:M) (u:(D m).Unused) (f:F):
    score β (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverSource
      (rareInput B R v F₀ hv hf d p q a b t D m u f)=
    score β F₀ f+(score β v m+score β (D m).leftoverSource u):=by
  have h:=input_score _ _ _ _ _ _ _ _ _ (rareParts B R d p q a b t D) hp β (rareInput B R v F₀ hv hf d p q a b t D m u f)
  rw [show unusedEquiv _ _ _ _ _ _ _ _ _ _ (rareInput B R v F₀ hv hf d p q a b t D m u f)=⟨some (m,f),u⟩ from Equiv.apply_symm_apply ..] at h
  have he:=Real.exp_injective (rare_coeff_some v F₀ hv hf β m f |>.trans (Real.exp_add ..).symm)
  change _=score β (rareWeight v F₀) (some (m,f))+score β (D m).leftoverSource u at h
  refine h.trans ?_;rw [he];ring

theorem output_score_at (hq:Positive q) (β:I→ℝ) (m:M) (u:(D m).Unfilled) (f:F):
    score β (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverTarget
      (rareOutput B R v F₀ hv hf d p q a b t D m u f)=
    score β F₀ f+(score β v m+score β (D m).leftoverTarget u):=by
  have h:=output_score _ _ _ _ _ _ _ _ _ (rareParts B R d p q a b t D) hq β (rareOutput B R v F₀ hv hf d p q a b t D m u f)
  rw [show unfilledEquiv _ _ _ _ _ _ _ _ _ _ (rareOutput B R v F₀ hv hf d p q a b t D m u f)=⟨some (m,f),u⟩ from Equiv.apply_symm_apply ..] at h
  have he:=Real.exp_injective (rare_coeff_some v F₀ hv hf β m f |>.trans (Real.exp_add ..).symm)
  change _=score β (rareWeight v F₀) (some (m,f))+score β (D m).leftoverTarget u at h
  refine h.trans ?_;rw [he];ring

theorem bulk_output_score (hq:Positive q) (β:I→ℝ) (u:Occ b (flagGrades d B.label) t):
    score β (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverTarget
      (bulkOutput B R v F₀ hv hf d p q a b t D u)=score β (B.sector q b d t) u:=by
  have h:=output_score _ _ _ _ _ _ _ _ _ (rareParts B R d p q a b t D) hq β (bulkOutput B R v F₀ hv hf d p q a b t D u)
  rw [show unfilledEquiv _ _ _ _ _ _ _ _ _ _ (bulkOutput B R v F₀ hv hf d p q a b t D u)=⟨none,⟨u,rfl⟩⟩ from Equiv.apply_symm_apply ..] at h
  change _=score β (rareWeight v F₀) none+score β (B.sector q b d t) u at h
  have he:score β (rareWeight v F₀) none=0:=Real.exp_injective ((rare_coeff_none v F₀ β).trans Real.exp_zero.symm)
  simpa only [he,zero_add] using h

theorem real_tropical (hp:Positive p) (hq:Positive q) (β:I→ℝ) (M₀:ℝ)
    (bulk:∀u:Occ b (flagGrades d B.label) t,∃f:F,score β (B.sector q b d t) u≤score β F₀ f+M₀)
    (witness:∃(m:M) (u:(D m).Unused),M₀<score β v m+score β (D m).leftoverSource u ∧
      ∀(j:M) (y:(D j).Unfilled),score β v j+score β (D j).leftoverTarget y<score β v m+score β (D m).leftoverSource u):
    ∀y,∃x,score β (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverTarget y<
      score β (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverSource x:=by
  intro y
  obtain ⟨m,u,hb,hr⟩:=witness
  rcases output_cases B R v F₀ hv hf d p q a b t D y with ⟨w,rfl⟩|⟨j,w,f,rfl⟩
  · obtain ⟨f,hf₀⟩:=bulk w
    refine ⟨rareInput B R v F₀ hv hf d p q a b t D m u f,?_⟩
    rw [input_score_at B R v F₀ hv hf d p q a b t D hp,bulk_output_score B R v F₀ hv hf d p q a b t D hq]
    linarith
  · refine ⟨rareInput B R v F₀ hv hf d p q a b t D m u f,?_⟩
    rw [input_score_at B R v F₀ hv hf d p q a b t D hp,output_score_at B R v F₀ hv hf d p q a b t D hq]
    exact add_lt_add_right (hr j w) _

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.real_tropical

