import Release007.AnalyticWeakMix
/-! # Weak convergence of honest finite Dirichlet laws on all zero-weight faces
A continuous convex-mixture operation on a compact metric space is enough: no
smoothness, commutation of matrices, or selected last positive weight needed.
Deleting a zero weight gives the face law; if the tail mass tends to zero
there is no assumption whatsoever on the normalized tail parameters. -/
noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology unitInterval
namespace Release007.Analytic

theorem probBeta_tendsto {J : Type*} {l : Filter J} (a b : J→ℝ) {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q) (hs : 0<p+q) (ha : ∀j,0≤a j) (hb : ∀j,0≤b j)
    (Pa : Tendsto a l (𝓝 p)) (Pb : Tendsto b l (𝓝 q)) :
    Tendsto (fun j=>probBeta (a j) (b j)) l (𝓝 (probBeta p q)) := by
  let z : Shape2 := ⟨(p,q),hp,hq,hs⟩
  have he : ∀ᶠ j in l,0<a j+b j := (Pa.add Pb).eventually_const_lt hs
  let f (j : J) : Shape2 := if h : 0<a j+b j then ⟨(a j,b j),ha j,hb j,h⟩ else z
  have hz : Tendsto f l (𝓝 z) := by
    apply tendsto_subtype_rng.2
    apply (Pa.prodMk_nhds Pb).congr'
    filter_upwards [he] with j hj
    simp [f,hj]
  apply (probBeta_continuous.continuousAt.tendsto.comp hz).congr'
  filter_upwards [he] with j hj
  simp [f,hj]

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Put the head stick-law and the independent remaining average through a
continuous blend. On positive shapes this is the ordinary stick-breaking law;
zero weights use true endpoint point masses. -/
def dirLaw (mix : X→C(unitInterval×X,X)) :
    (n : ℕ) → (Fin (n+1)→ℝ) → (Fin (n+1)→X) → ProbabilityMeasure X
  | 0,_,v => pointLaw (v 0)
  | n+1,p,v => mixLaw (mix (v 0)) (probBeta (p 0) (∑i : Fin (n+1),p i.succ))
      (dirLaw mix n (fun i=>p i.succ) (fun i=>v i.succ))

theorem dirLaw_omit_head (mix : X→C(unitInterval×X,X)) (h₀ : ∀a y,mix a (0,y)=y)
    (n : ℕ) (p : Fin (n+2)→ℝ) (hp : p 0=0) (v : Fin (n+2)→X) :
    dirLaw mix (n+1) p v=dirLaw mix n (fun i=>p i.succ) (fun i=>v i.succ) := by
  have hh (b : ℝ) : probBeta 0 b=pointLaw 0 := by simp [probBeta,closedBeta,pointLaw]
  rw [dirLaw,hp,hh]
  apply mixLaw_point_left _ (h₀ _)

theorem dirLaw_omit_tail (mix : X→C(unitInterval×X,X)) (h₁ : ∀a y,mix a (1,y)=a)
    (n : ℕ) (p : Fin (n+2)→ℝ) (hp : 0<p 0) (hSum : (∑i : Fin (n+1),p i.succ)=0)
    (v : Fin (n+2)→X) : dirLaw mix (n+1) p v=pointLaw (v 0) := by
  rw [dirLaw,hSum]
  have hh : probBeta (p 0) 0=pointLaw 1 := by simp [probBeta,pointLaw,closedBeta,hp.not_ge]
  rw [hh];apply mixLaw_point_right _ _ (h₁ _)

theorem dirLaw_tendsto (mix : X→C(unitInterval×X,X)) (h₁ : ∀a y,mix a (1,y)=a)
    (n : ℕ) {J : Type*} {l : Filter J} (P : J→Fin (n+1)→ℝ) (p : Fin (n+1)→ℝ)
    (hP : ∀j i,0≤P j i) (hp : ∀i,0≤p i) (hs : 0<∑i,p i)
    (ht : ∀i,Tendsto (fun j=>P j i) l (𝓝 (p i))) (v : Fin (n+1)→X) :
    Tendsto (fun j=>dirLaw mix n (P j) v) l (𝓝 (dirLaw mix n p v)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    let q : ℝ := ∑i : Fin (n+1),p i.succ
    let Q (j : J) := ∑i : Fin (n+1),P j i.succ
    have q₀ : 0≤q := Finset.sum_nonneg (fun i _ => hp _)
    have Q₀ (j : J) : 0≤Q j := Finset.sum_nonneg (fun i _ => hP _ _)
    have hQ : Tendsto Q l (𝓝 q) := tendsto_finset_sum _ (fun i _ => ht i.succ)
    have hS : 0<p 0+q := by rw [Fin.sum_univ_succ] at hs;exact hs
    have hb := probBeta_tendsto (fun j=>P j 0) Q (hp 0) q₀ hS (fun j=>hP j 0) Q₀ (ht 0) hQ
    rcases q₀.eq_or_lt with hq|hq
    · have hh : 0<p 0 := by linarith
      have hpb : probBeta (p 0) q=pointLaw 1 := by rw [←hq];simp [probBeta,closedBeta,pointLaw,hh.not_ge]
      rw [hpb] at hb
      rw [dirLaw_omit_tail mix h₁ n p hh hq.symm v]
      apply mixLaw_collapse (mix (v 0)) (v 0) (h₁ _) _ _ hb
    · have Htail := ih (fun j i=>P j i.succ) (fun i=>p i.succ) (fun j i=>hP j i.succ) (fun i=>hp i.succ)
        hq (fun i=>ht i.succ) (fun i=>v i.succ)
      exact (mixLaw_cont (mix (v 0))).continuousAt.tendsto.comp (hb.prodMk_nhds Htail)

#print axioms dirLaw_tendsto
end Release007.Analytic