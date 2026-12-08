import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Bounded smooth positive profile extension, Release 007, §4.3.
The log profile is continuous on a closed cutoff set and smooth on a
neighborhood of the original vertices. The extension is globally bounded,
smooth, uniformly close on the cutoff, and *exact on an open neighborhood*
of every vertex, so their derivatives are preserved. The fixed additive
slack 1 is independent of the cutoff or desired precision.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Release007.Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed cutoff set can be highly nonconvex. Only the protected vertex
set V needs to be compact. The formula f need only be continuous on K and
smooth on U; no assumptions are imposed outside their union. -/
theorem smooth_log_extension {K V U : Set E} (hK : IsClosed K) (hV : IsCompact V)
    (hVK : V ⊆ K) (hU : IsOpen U) (hVU : V ⊆ U)
    (f : E → ℝ) (hcont : ContinuousOn f K) (hd : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x ∈ K, |f x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
      (∀ x, |q x| ≤ B+1+ε) ∧ (∀ x ∈ K, |q x-f x| < ε) ∧
      ∃ N, IsOpen N ∧ V ⊆ N ∧ EqOn q f N := by
  classical
  let G := U ∩ f ⁻¹' Ioo (-(B+1)) (B+1)
  have hG : IsOpen G := hd.continuousOn.isOpen_inter_preimage hU isOpen_Ioo
  have hVG : V ⊆ G := by
    intro x hx
    obtain ⟨h1,h2⟩ := abs_le.mp (hbound x (hVK hx))
    exact ⟨hVU hx, by linarith, by linarith⟩
  obtain ⟨W,hWo,hVW,hWG⟩ := hV.exists_isOpen_closure_subset (hG.mem_nhdsSet.2 hVG)
  obtain ⟨N,hNo,hVN,hNW⟩ := hV.exists_isOpen_closure_subset (hWo.mem_nhdsSet.2 hVW)
  let L := K ∪ closure W
  have hL : IsClosed L := hK.union isClosed_closure
  have hWU : closure W ⊆ U := fun x hx => (hWG hx).1
  have hfl : ContinuousOn f L :=
    hcont.union_of_isClosed (hd.continuousOn.mono hWU) hK isClosed_closure
  let p : C(L,ℝ) := ⟨L.restrict f, continuousOn_iff_continuous_restrict.mp hfl⟩
  obtain ⟨F,hF⟩ := p.exists_restrict_eq hL
  have he : EqOn (F : E → ℝ) f L := by
    intro x hx
    exact congrArg (fun g : C(L,ℝ) => g ⟨x,hx⟩) hF
  have hbL : ∀ x ∈ L, |f x| ≤ B+1 := by
    intro x hx
    rcases hx with h | h
    · linarith [hbound x h]
    · obtain ⟨_,ha,hb⟩ := hWG h
      exact abs_le.mpr ⟨ha.le,hb.le⟩
  let F' := fun x => max (-(B+1)) (min (F x) (B+1))
  have hF' : Continuous F' := continuous_const.max (F.continuous.min continuous_const)
  have hbd (x : E) : |F' x| ≤ B+1 := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have he' : EqOn F' f L := by
    intro x hx
    obtain ⟨ha,hb⟩ := abs_le.mp (hbL x hx)
    dsimp [F']
    rw [he hx, min_eq_left hb, max_eq_right ha]
  have hWl : W ⊆ L := fun x hx => Or.inr (subset_closure hx)
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) F' W :=
    (hd.mono (subset_closure.trans hWU)).congr (fun x hx => he' (hWl hx))
  obtain ⟨q,hq,hclose,heq,_⟩ :=
    hF'.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) (continuous_const (y := ε))
      (fun _ => hε) isClosed_closure (hWo.mem_nhdsSet.2 hNW) hdiff
  refine ⟨q,hq,?_,?_,N,hNo,hVN,?_⟩
  · intro x
    have h := hclose x
    rw [Real.dist_eq] at h
    have triangle := abs_sub_le (q x) (F' x) 0
    simp only [sub_zero] at triangle
    linarith [hbd x]
  · intro x hx
    have h := hclose x
    rw [Real.dist_eq, he' (Or.inl hx)] at h
    exact h
  · intro x hx
    exact (heq (subset_closure hx)).trans (he' (hWl (hNW (subset_closure hx))))

/-- Exponentiating the bounded smooth log extension yields the globally
positive smooth cube profile required before taking Bernstein samples. -/
theorem smooth_positive_extension {K V U : Set E} (hK : IsClosed K) (hV : IsCompact V)
    (hVK : V ⊆ K) (hU : IsOpen U) (hVU : V ⊆ U)
    (f : E → ℝ) (hcont : ContinuousOn f K) (hd : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ x ∈ K, |f x| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) P ∧ (∀ x, 0 < P x) ∧
      (∀ x, |Real.log (P x)| ≤ B+1+ε) ∧ (∀ x ∈ K, |Real.log (P x)-f x| < ε) ∧
      ∃ N, IsOpen N ∧ V ⊆ N ∧ EqOn (Real.log ∘ P) f N := by
  obtain ⟨q,hq,hbound',hclose,N,hN,hVN,he⟩ :=
    smooth_log_extension hK hV hVK hU hVU f hcont hd B hB hbound ε hε
  refine ⟨fun x => Real.exp (q x), hq.exp, fun x => Real.exp_pos _, ?_, ?_, N,hN,hVN,?_⟩
  · simpa only [Real.log_exp] using hbound'
  · simpa only [Real.log_exp] using hclose
  · simpa only [Function.comp_def, Real.log_exp] using he

#print axioms smooth_log_extension
#print axioms smooth_positive_extension
end Release007.Analytic
