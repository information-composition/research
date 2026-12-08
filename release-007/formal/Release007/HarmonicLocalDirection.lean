import Release007.HarmonicPrimaryInput
/-! # Complete conditional fixed-direction helper: exact support, positive rows, and strict residual where detected -/
noncomputable section
open scoped BigOperators Pointwise
namespace Release007.Harmonic
variable {I R J G X Y F:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq (J→ℝ)]
  [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y] [Fintype F]

def LocalDirection (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (C:Finset G) (U:Set G) (A:Finset G) (β:I→ℝ) : Prop :=
  ∃B:Finset G,B.Nonempty ∧ ∃n:ℕ,0<n ∧ ∃(g:Fin n→G) (D:Table I (Fin n)),Positive D ∧ Normalized D ∧
  Graded.flagSupport g=C+B ∧ ∀T∈Induction.erosion U B,∃k:Graded.SectorPeel p q a b g D T,
    (k.Full ∨ k.Strict β) ∧ (T∈A+(C+B)→k.Strict β)

theorem participating_shift {K:Type} [DecidableEq K] (A C:Finset G) (B:Finset K) (ext:K→G) (T:G)
    (h:T∈A+(C+B.image ext)) : ∃s∈B,T-ext s∈A+C := by
  obtain ⟨a,ha,z,hz,e⟩:=Finset.mem_add.mp h
  obtain ⟨c,hc,d,hd,e'⟩:=Finset.mem_add.mp hz
  obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hd
  refine ⟨s,hs,Finset.mem_add.mpr ⟨a,ha,c,hc,?_⟩⟩
  rw [←e,←e'];abel

namespace ExteriorLayout
theorem sector_score [Nonempty F] (L:ExteriorLayout I R J) (u:J→ℝ) (p:Table I X) (hp:Positive p)
    (a:X→G) (g:F→Aug G (J→ℝ)) (D:Table R F) (hD:Positive D) (hN:Normalized D) (t:G)
    (z:ExternalOcc (augmentedPhysical a p L.denom L.apex u) g t) :
    Graded.score (L.beta u) (Graded.sectorTable p a (extGrade ∘ g) (L.restored u g D) t) z=
    (hcTotal (augmentedPhysical a p L.denom L.apex u) g t z).1+L.shift u g D := by
  have hr:=(L.restored_prob u g D hD hN).1
  change Graded.score (L.beta u) (product p (L.restored u g D)) (z.val.1,z.val.2)=_
  rw [product_score (L.beta u) p (L.restored u g D) hp hr, L.score_physical u p hp a,L.score_restored u g D hD]
  change _=_+_+_
  ring

set_option maxHeartbeats 1200000 in
theorem local_after_induction (L:ExteriorLayout I R J) (u:J→ℝ) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (a:X→G) (b:Y→G) (U:Set G) (A:Finset G)
    (H:Graded.Flags I (Aug G (J→ℝ))) (C:Finset G) (hC:Graded.flagSupport (extGrade ∘ H.grade)=C)
    (seed:PrimarySeed p q (augmentedPhysical a p L.denom L.apex u) (augmentedPhysical b q L.denom L.apex u) (L.keep L.anchor) U H)
    (detect:∀T∈U,T∈A+C → rawLaw H (augmentedPhysical a p L.denom L.apex u) (augmentedPhysical b q L.denom L.apex u)
      p q (L.keep L.anchor) T≠0)
    (ihout:Graded.SelectedReplacement (p ∘ L.keep) (q ∘ L.keep) (augmentedPhysical a p L.denom L.apex u)
      (augmentedPhysical b q L.denom L.apex u) (H.pullRows L.keep) (exteriorSelection U
        (rawLaw H (augmentedPhysical a p L.denom L.apex u) (augmentedPhysical b q L.denom L.apex u) p q (L.keep L.anchor)))) :
    LocalDirection p q a b C U A (L.beta u) := by
  classical
  let aa:=augmentedPhysical a p L.denom L.apex u
  let bb:=augmentedPhysical b q L.denom L.apex u
  let i:=L.keep L.anchor
  let μ:=rawLaw H aa bb p q i
  obtain ⟨B,hB,w,hw,hwN,n,hn,g,D,hD,hN,hsupp,hconv,hc⟩:=ihout
  haveI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let E:=B.image extGrade
  let R':=L.restored u g D
  have hr:=L.restored_prob u g D hD hN
  have support:Graded.flagSupport (extGrade ∘ g)=C+E:=(external_support_sum H.grade g B hsupp).trans (congrArg (·+E) hC)
  have conv:= (Graded.mass_convolution_iff (H.pullRows L.keep) B w g D L.anchor).mp (hconv L.anchor)
  refine ⟨E,hB.image _,n,hn,extGrade ∘ g,R',hr.1,hr.2,support,?_⟩
  intro T hT
  have tGood (s) (hs:s∈B):T-s.1.1∈U:=hT _ (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
  let ν:=heightLaw aa bb p q g R' i T
  let family:=fun s:{s//s∈B}=>μ (T-s.val.1.1)
  let height:=fun s:{s//s∈B}=>s.val.1.2
  have es:R' i=D L.anchor:=L.restored_keep u g D L.anchor
  have mix:ν=Induction.heightMix family height (w L.anchor):=by
    change (fun h=>heightPoly aa bb (p i) (q i) g (R' i) (T,h))=_
    rw [es]
    exact height_shift_spectrum aa bb (p i) (q i) H.grade (Graded.traceTable H i) g (D L.anchor)
      Subtype.val (w L.anchor) conv T
  have htop (s:{s//s∈B}):Induction.positiveTopLaw (family s):=seed.positive _ (tGood s.val s.property)
  have top:Induction.positiveTopLaw ν:=mix ▸ heightMix_top_law family height (w L.anchor) (hw L.anchor) htop
  have maps (h) (hh:Induction.heightBelow ν h) (η:J→ℝ) : Graded.classicalSector p q aa bb g R' ((T,h),η):=by
    have inside:((T,h),η)∈Induction.erosion (exteriorSelection U μ) B:=
      (exterior_erosion_iff U μ B (w L.anchor) (hw L.anchor) T h η tGood seed.positive).mpr (mix ▸ hh)
    exact L.restored_compares u p q hp hq a b g D _ (hc _ inside)
  obtain ⟨K,hk,sk⟩:=actual_height_peel p q aa bb g R' i T (L.beta u) (L.shift u g D)
    (L.sector_score u p hp a g D hD hN T) (L.sector_score u q hq b g D hD hN T) top maps
  refine ⟨K,?_,?_⟩
  · by_cases e:ν=0
    · exact Or.inl (hk e)
    · exact Or.inr (sk e)
  · intro participates
    obtain ⟨s,hs,hactive⟩:=participating_shift A C B extGrade T participates
    have hn0:family ⟨s,hs⟩≠0:=detect _ (tGood s hs) hactive
    apply sk
    intro hz
    exact hn0 ((heightMix_zero_iff family height (w L.anchor) (hw L.anchor) htop).mp (mix.symm.trans hz) ⟨s,hs⟩)

end ExteriorLayout
end Release007.Harmonic
