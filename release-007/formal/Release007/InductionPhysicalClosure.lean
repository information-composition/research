import Release007.InductionRareScalarWindow
import Release007.HarmonicGluingChooseWindow
import Release007.HarmonicGluingWindowReplay
import Release007.AnalyticSignalSampler

/-! Closure of the compact physical interpolation. No interpolation witness, consistency,
  scalar sign test, classical replacement or large-order limit is assumed here. -/
noncomputable section
namespace Release007.Graded

theorem physical_bounded_window (n:ℕ):BoundedWindow n:=by
  intro X Y G _ _ _ _ p q a b H V hp hq _ s R co
  let e:=Equiv.refl (Fin (n+1))
  obtain ⟨δ,wd⟩:=R.good_width hp hq (fun z=>(s z.1 z.2).2)
  obtain ⟨J,jp,sampler⟩:=R.weighted_sampler e
  refine ⟨J,jp.le,?_⟩
  intro L _ T t1 budget bp htail
  have tail:=R.tail_from_hockey wd L T budget t1 htail
  obtain ⟨ε,ep,es,rem,window⟩:=R.true_window e wd L T budget bp hp hq (fun z=>s z.1 z.2) tail
  refine ⟨ε,ep,es,?_⟩
  intro B tb
  have b1:1≤B:=t1.trans tb
  have d1:δ≤1:=by linarith [wd.small]
  obtain ⟨ρ,κ,η,W⟩:=window B tb
  obtain ⟨Z,sm,cap,val,grad⟩:=sampler L ε δ B (min κ η) wd.pos d1 (zero_le_one.trans b1)
    (lt_min W.jet_pos W.away_pos)
  refine ⟨Z,sm,cap,R.transfer_window e wd.pos d1 b1 ep rem Z co hp hq (fun z=>(s z.1 z.2).2.imp id And.left) W val ?_⟩
  intro z D t ht
  exact grad z D t (RareAtlas.ray_safe D wd.pos d1 W.protected_radius b1 ht)

/-- The two unrestricted Release 007 statements from the prior, strictly classical FFHT large-sample theorem only. -/
theorem both_of_ffht (ffht:∀n,1<n→StrictRaw.LargeSampleComparison (Fin n)):
    Theorem1Statement ∧ Theorem2Statement:=
  both_of_bounded_window ffht (fun n _=>physical_bounded_window n)

end Release007.Graded
#print axioms Release007.Graded.physical_bounded_window
#print axioms Release007.Graded.both_of_ffht