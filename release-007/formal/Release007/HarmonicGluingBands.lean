import Release007.HarmonicGluingTrueSigns
/-! # Compact order bands with uniform margins, before and after ε is chosen -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability Analytic.Chart
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
def centralBand (ρ:ℝ):Set (I→ℝ):=stdSimplex ℝ I ∩ {α|∀i,α i≤1-ρ}
def exteriorBand (ρ B:ℝ):Set (I→ℝ):={α|∃D:ExteriorData I,∃t∈Icc ρ B,out D t=α}

theorem compact_centralBand (ρ:ℝ):IsCompact (centralBand (I:=I) ρ):=by
  apply (isCompact_stdSimplex I).inter_right
  have e:({α:I→ℝ|∀i,α i≤1-ρ}:Set (I→ℝ))=⋂i:I,{α:I→ℝ|α i≤1-ρ}:=by ext α;simp
  rw [e];exact isClosed_iInter (fun i=>isClosed_le (continuous_apply i) continuous_const)
theorem compact_exteriorBand (ρ B:ℝ):IsCompact (exteriorBand (I:=I) ρ B):=by
  have h (i:I):IsCompact (Xmap i '' (Icc ρ B ×ˢ (stdSimplex ℝ I ∩ {w|w i=0}))):=by
    apply IsCompact.image
    · exact isCompact_Icc.prod ((isCompact_stdSimplex I).inter_right (isClosed_eq (continuous_apply i) continuous_const))
    · unfold Xmap;fun_prop
  have eq:exteriorBand (I:=I) ρ B=⋃i:I,Xmap i '' (Icc ρ B ×ˢ (stdSimplex ℝ I ∩ {w|w i=0})):=by
    ext α;constructor
    · rintro ⟨D,t,ht,rfl⟩
      exact mem_iUnion.2 ⟨D.apex,⟨(t,D.w),⟨ht,⟨D.nonneg,D.sum_one⟩,D.zero_apex⟩,rfl⟩⟩
    · intro hh;obtain ⟨i,x,hx,rfl⟩:=mem_iUnion.1 hh
      exact ⟨⟨i,x.2,hx.2.1.1,hx.2.1.2,hx.2.2⟩,x.1,hx.1,rfl⟩
  rw [eq];exact isCompact_iUnion h
theorem centralBand_central {ρ:ℝ} (h:0<ρ) {α:I→ℝ} (ha:α∈centralBand ρ):Central α:=by
  refine ⟨ha.1,?_⟩
  intro i eq;have b:=ha.2 i;rw [eq] at b;simp [Analytic.vertex] at b;linarith
theorem plane_exterior {ρ B:ℝ} {α:I→ℝ} (ha:α∈exteriorBand ρ B):∑i,α i=1:=by
  rcases ha with ⟨D,t,_,rfl⟩;exact out_sum D t

theorem compact_margin {E:Type*} [TopologicalSpace E] (K:Set E) (hK:IsCompact K) (f:E→ℝ)
    (hc:ContinuousOn f K) (h:∀x∈K,0<f x):∃η:ℝ,0<η ∧ ∀x∈K,η<f x:=by
  rcases K.eq_empty_or_nonempty with rfl|kx
  · exact ⟨1,zero_lt_one,fun x hx=>False.elim hx⟩
  obtain ⟨x,hx,hm⟩:=hK.exists_isMinOn kx hc
  exact ⟨f x/2,half_pos (h x hx),fun y hy=>(half_lt_self (h x hx)).trans_le (hm hy)⟩

theorem formal_on (L ε:ℝ) (M:Fin H.count→(I→ℝ)→ℝ) (z:RareAtlas.Z (V:=V)) (K:Set (I→ℝ))
    (hM:∀c,ContinuousOn (M c) K):ContinuousOn (R.formal L ε M z) K:=by
  have sc(m:Table I (Fin H.count))(c:Fin H.count):Continuous (fun α=>Real.exp (score α m c)):=by unfold score;fun_prop
  unfold formal
  apply ContinuousOn.add
  · apply continuousOn_finset_sum;intro c _
    exact ((gradeMoment_smooth p a _).continuous.continuousOn.sub (gradeMoment_smooth q b _).continuous.continuousOn).mul
      ((sc _ c).continuousOn.mul ((hM c).div (sc _ c).continuousOn (fun _ _=>Real.exp_ne_zero _)))
  · exact continuousOn_const.mul (R.gap_smooth L z).continuous.continuousOn

theorem band_stability {n:ℕ} (e:Fin (n+1)≃I) {δ:ℝ} (wd:GoodWidth p q a b H V δ)
    (L ρ T:ℝ) (rh:0<ρ) (hp:Positive p) (hq:Positive q)
    (s:∀z:RareAtlas.Z (V:=V),quantumSector p q a b H z.1 ∧ (AllDeficit p q a b H z.1 ∨
      (TightSector p q a b H z.1 ∧ ∀i j:I,i≠j→StrictPair p q a b H i j z.1))):
    ∀ᶠ ε:ℝ in 𝓝 0,∀z:RareAtlas.Z (V:=V),
      (TightSector p q a b H z.1→∀α∈centralBand ρ,R.formal L ε (mixedProfile e H δ) z α<0) ∧
      ∀α∈exteriorBand ρ T,0<R.formal L ε (mixedProfile e H δ) z α:=by
  apply Filter.eventually_all.mpr
  intro z
  let M:=mixedProfile e H δ
  have hc:∀ᶠ ε:ℝ in 𝓝 0,TightSector p q a b H z.1→∀α∈centralBand ρ,R.formal L ε M z α<0:=by
    rcases (s z).2 with hd|⟨hm,pairs⟩
    · exact Eventually.of_forall (fun _ ht=>False.elim ((ne_of_lt (hd (Classical.arbitrary I))) (ht _).symm))
    · obtain ⟨η,ep,es⟩:=R.compact_formal_set (centralBand ρ) (compact_centralBand _) L M z
        (fun c=>mixed_cont_on_plane e wd.pos c _ (fun _ hx=>hx.1.2)) (-1) (fun α hx=>by
          simpa only [neg_one_mul,neg_pos] using (R.mixed_center_sign e wd.pos L hp hq z (s z).1 hm pairs α (centralBand_central rh hx)))
      exact es.mono (fun ε h _ α hx=>by have hh:=ep.trans (h α hx);simpa using hh)
  obtain ⟨η,ep,es⟩:=R.compact_formal_set (exteriorBand ρ T) (compact_exteriorBand _ _) L M z
    (fun c=>mixed_cont_on_plane e wd.pos c _ (fun _ hx=>plane_exterior hx)) 1 (by
      intro α hx;rcases hx with ⟨D,t,ht,rfl⟩
      simpa only [one_mul,ray_eq_out] using (R.mixed_pos e wd L hp hq z (s z).1 ((s z).2.imp_right And.right) D t (rh.trans_le ht.1)))
  exact hc.and (es.mono (fun ε h α hx=>by simpa only [one_mul] using ep.trans (h α hx)))

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.band_stability
