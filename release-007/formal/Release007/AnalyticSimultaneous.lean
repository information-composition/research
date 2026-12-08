import Release007.AnalyticCenterGrid
import Release007.AnalyticTestBands

/-! # Simultaneous protected interpolation, §3.2–3.3
One finite convex piecewise-linear interpolant per underlying function, reused
at every occurrence in an arbitrary finite family of shifted comparisons.
The inputs are the scalar conclusions of the preceding matrix decomposition:
each band has only finitely many zeros, or its exact equalities split by
effective scale. No quantitative order-of-zero bound and no lattice of shifts. -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Analytic.Binary
variable {F T M : Type*} [Fintype F] [Fintype T] [Fintype M]

omit [Fintype F] in
/-- One common margin and corresponding error budget for all nonidentity
bands after fixing the guard width. -/
private theorem tolerance_for (P : T→TestBand F M) (f : F→ℝ→ℝ)
    (hc : ∀i,Continuous (f i)) (Z : Finset ℝ) (hp : ∀z∈Z,0<z)
    (hpos : ∀k,¬(P k).fibers f→∀x∈(P k).band,x∉Z→0<(P k).eval f x)
    {d : ℝ} (hd : 0<d) :
    ∃η>0,∀k,¬(P k).fibers f→∀x∈(P k).band,x∈avoid Z d →
       (∑i,|(P k).coeff i|)*η≤(P k).eval f x := by
  classical
  let K := {k : T // ¬(P k).fibers f}
  obtain ⟨m,hm,hmin⟩ := guarded_strict_min (T:=K) (fun k => (P k.val).eval f)
    (fun k => (P k.val).band) (fun _ => isCompact_Icc)
    (fun k => ((P k.val).continuous_eval f hc).continuousOn) Z hp
    (fun k => hpos k k.2) hd
  let coeff (k : T) := ∑i,|(P k).coeff i|
  have non (k : T) : 0≤coeff k := Finset.sum_nonneg fun i _ => abs_nonneg _
  let B := 1+∑k,coeff k
  have hB : 0<B := by dsimp [B];linarith [Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => non i)]
  let η := m/B
  have hη : 0<η := div_pos hm hB
  refine ⟨η,hη,?_⟩
  intro k hk x hx hg
  have h₁ : coeff k≤∑j,coeff j := Finset.single_le_sum (fun j _ => non j) (Finset.mem_univ k)
  have h₂ : coeff k≤B := by dsimp [B];linarith
  have e : B*η=m := by dsimp [η];field_simp
  exact (mul_le_mul_of_nonneg_right h₂ hη.le).trans (e.le.trans (hmin ⟨k,hk⟩ x hx hg))

theorem simultaneous_interpolation (P : T→TestBand F M) (f : F→ℝ→ℝ)
    (hf : ∀i,ConvexOn ℝ univ (f i)) (hc : ∀i,Continuous (f i))
    (hnon : ∀k x,x∈(P k).band→0≤(P k).eval f x)
    (hpieces : ∀k,(P k).fibers f ∨ {x | x∈(P k).band ∧ (P k).eval f x=0}.Finite) :
    ∃(S : Finset ℝ)(g : F→ℝ→ℝ), (∀i,GeneratedOn (S:Set ℝ) (g i)) ∧
      (∀i x,x∈S→g i x=f i x) ∧ (∀k i,(P k).left/(P k).scale i∈S ∧ (P k).right/(P k).scale i∈S) ∧
      (∀k x,x∈(P k).band→0≤(P k).eval g x) ∧
      (∀k,(P k).fibers f→∀x∈(P k).band,(P k).eval g x=(P k).eval f x) := by
  classical
  obtain ⟨Z,hZ,heZ,hpos⟩ := test_centers P f hnon hpieces
  obtain ⟨W,U,δ,hU,hd,hW,hSW,hSZ,hocc,harg,hbox⟩ := common_center_geometry P Z hZ heZ
  obtain ⟨C,hC,hfar⟩ := tolerance_for P f hc Z hZ hpos hd
  obtain ⟨e,he,hpick⟩ := center_approximants f hf 0 U C hU hC (fun i => (hc i).continuousOn)
    W hW hd hSW hbox
  obtain ⟨D,hD,hnear⟩ := tolerance_for P f hc Z hZ hpos he.1
  obtain ⟨S,g,hWS,hG,hfit,hex,hcoarse,hfine⟩ := hpick D hD
  have hends (k i) : (P k).left/(P k).scale i∈S ∧ (P k).right/(P k).scale i∈S :=
    ⟨hWS (hocc k i _ (heZ k).1),hWS (hocc k i _ (heZ k).2)⟩
  have hbalance (k) (h : (P k).fibers f) (x : ℝ) (hx : x∈(P k).band) :
       (P k).eval g x=(P k).eval f x :=
    scale_fibers_preserved S (P k).coeff (P k).scale (P k).scale_pos _ _
      (fun i => hG ((P k).flag i)) (fun i => hfit ((P k).flag i)) _ _ (hends k) h _ _ x hx
  refine ⟨S,g,hG,hfit,hends,?_,hbalance⟩
  intro k x hx
  by_cases hbal : (P k).fibers f
  · rw [hbalance k hbal x hx];exact hnon k x hx
  have err (η : ℝ)
      (h : ∀i,|g ((P k).flag i) (x/(P k).scale i) - f ((P k).flag i) (x/(P k).scale i)|≤η)
      (hm : (∑i,|(P k).coeff i|)*η≤(P k).eval f x) : 0≤(P k).eval g x := by
    have hb := signed_error (P k).coeff (P k).scale (fun i => f ((P k).flag i))
      (fun i => g ((P k).flag i)) (P k).offset (P k).slope x η h
    change |(P k).eval g x-(P k).eval f x|≤_ at hb
    linarith [(abs_le.1 hb).1]
  by_cases far : x∈avoid Z δ
  · exact err C (fun i => hcoarse _ _ (harg k i x hx)) (hfar k hbal x hx far)
  have inside {d : ℝ} (h : x∉avoid Z d) : ∃z∈Z,x∈Ioo (lower z d) (upper z d) := by
    simp only [avoid,mem_compl_iff,mem_iUnion,not_not] at h
    obtain ⟨z,hz,hx'⟩ := h
    exact ⟨z,hz,hx'⟩
  obtain ⟨z,hz,hwide⟩ := inside far
  by_cases outside : x∈avoid Z e
  · have hxo : x∉Ioo (lower z e) (upper z e) := fun hh => outside (mem_iUnion.2 ⟨z,mem_iUnion.2 ⟨hz,hh⟩⟩)
    apply err D _ (hnear k hbal x hx outside)
    intro i
    apply hfine _ _ (harg k i x hx)
    exact near_avoids_all ((P k).scale_pos i) hSW hW he.2.le (hocc k i z hz)
        ⟨hwide.1.le,hwide.2.le⟩ hxo
  obtain ⟨v,hv,hshort⟩ := inside outside
  by_cases hcenter : x=v
  · subst x
    have heq : (P k).eval g v=(P k).eval f v := by
      unfold TestBand.eval signedTest
      simp_rw [fun i => hfit ((P k).flag i) _ (hWS (hocc k i v hv))]
    rw [heq];exact hnon k v hx
  obtain ⟨q,hxhalf,hleft,hright⟩ := half_in_band hZ hSZ he.1 he.2.le hv (heZ k).1 (heZ k).2 hx hshort hcenter
  let l := halfLo v e q
  let u := halfHi v e q
  have heq (i : M) : g ((P k).flag i) (x/(P k).scale i) =
      secant (f ((P k).flag i)) (l/(P k).scale i) (u/(P k).scale i) (x/(P k).scale i) := by
    have hh := hex ((P k).flag i) _ (hocc k i v hv) q _ (shifted_half ((P k).scale_pos i) q hxhalf)
    simpa only [l,u,shifted_halfLo,shifted_halfHi] using hh
  change 0≤signedTest (P k).coeff (P k).scale (fun i => g ((P k).flag i)) (P k).offset (P k).slope x
  have ht := signed_guard_nonnegative (P k).coeff (P k).scale (fun i => f ((P k).flag i))
       (fun i => ((P k).scale_pos i).ne') ((half_width (hZ v hv) he.1 q).1) hxhalf
       (P k).offset (P k).slope (hnon k l hleft) (hnon k u hright)
  simpa only [signedTest,heq,l,u] using ht

#print axioms simultaneous_interpolation
end Release007.Analytic.Binary
