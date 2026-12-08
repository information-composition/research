import Release007.HarmonicPrimaryInput
import Release007.InductionPadFlags
/-! # Reuse the canonical exterior data under dummy padding: actual channels and exact height change, including all ties -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I J G X Y F:Type} [Fintype J] [DecidableEq J] [DecidableEq (J→ℝ)]
  [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y] [Fintype F] [DecidableEq F]
  {p:Table I X} {q:Table I Y} {a:X→Aug G (J→ℝ)} {b:Y→Aug G (J→ℝ)}
  {i:I} {U:Set G} {H:Graded.Flags I (Aug G (J→ℝ))}

def dummyUp (s:G) : Aug G (J→ℝ) := ((s,0),0)

theorem padded_law (H:Graded.Flags I (Aug G (J→ℝ))) (i:I) (s:F→Aug G (J→ℝ)) (V:Table I F) (hV:Positive V)
    (hN:Normalized V) (p:Table I X) (q:Table I Y) (a:X→Aug G (J→ℝ)) (b:Y→Aug G (J→ℝ)) (t:G) :
    rawLaw (Graded.padFlags H s V hV hN) a b p q i t=
    Induction.heightMix (fun f=>rawLaw H a b p q i (t-(s f).1.1)) (fun f=>(s f).1.2) (V i) :=
  height_shift_spectrum a b (p i) (q i) H.grade (Graded.traceTable H i) _ _ s (V i)
    (Graded.padFlags_trace_poly H s V hV hN i) t

theorem PrimarySeed.pad (C:PrimarySeed p q a b i U H) (s:F→Aug G (J→ℝ)) (V:Table I F) (hV:Positive V)
    (hN:Normalized V) :
    PrimarySeed p q a b i (Induction.erosion U (Graded.flagSupport (extGrade ∘ s))) (Graded.padFlags H s V hV hN) := by
  classical
  let U':=exteriorSelection (J:=J) U (rawLaw H a b p q i)
  have orig (z:Aug G (J→ℝ)) (hz:z∈U'):Graded.quantumSector p q a b H z:=C.maps _ hz.1 _ hz.2 _
  have padded:=Graded.padFlags_channel p q a b H s V hV hN U' orig
  have old (t:G) (ht:t∈Induction.erosion U (Graded.flagSupport (extGrade ∘ s))) (f):
      t-(s f).1.1∈U:=ht _ (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩)
  constructor
  · intro t ht
    rw [padded_law H i s V hV hN p q a b t]
    exact heightMix_top_law _ _ _ (hV i) (fun f=>C.positive _ (old t ht f))
  · intro t ht h hh η
    rw [padded_law H i s V hV hN p q a b t] at hh
    have high:=(Induction.heightMix_erosion_iff _ _ _ (hV i) (fun f=>C.positive _ (old t ht f)) h).mp hh
    apply padded
    intro sh hs
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hs
    exact ⟨old t ht f,high f⟩

theorem PrimarySeed.padded_nonzero (C:PrimarySeed p q a b i U H) (s:F→Aug G (J→ℝ)) (V:Table I F) (hV:Positive V)
    (hN:Normalized V) (t:G) (hU:∀f,t-(s f).1.1∈U) (hne:∃f,rawLaw H a b p q i (t-(s f).1.1)≠0) :
    rawLaw (Graded.padFlags H s V hV hN) a b p q i t≠0 := by
  rw [padded_law H i s V hV hN p q a b t]
  obtain ⟨f,hf⟩:=hne
  exact fun he=>hf ((heightMix_zero_iff _ _ _ (hV i) (fun f=>C.positive _ (hU f))).mp he f)

end Release007.Harmonic
