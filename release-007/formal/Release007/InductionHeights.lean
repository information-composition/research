import Release007.InductionLaurentAtoms
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! §§6.3(c), 7.1 Eqs. (37)–(38). The signed atomic height spectrum may
cancel below the maximum, but its highest tranlated atom cannot cancel. This
includes empty measures and proves the exact eroded height selection predicate. -/
noncomputable section
namespace Release007.Induction
open scoped BigOperators Pointwise

variable {G S : Type*} [AddCommGroup G] [Fintype S]

theorem poly_shift_mix (p : AddMonoidAlgebra ℝ G) (g : S → G) (w : S → ℝ) (x : G) :
    (p * gradePoly g w) x = ∑s,w s * p (x-g s) := by
  classical
  simp only [gradePoly,Finset.mul_sum]
  change (∑ s,(p*AddMonoidAlgebra.single (g s) (w s)) : G →₀ ℝ) x = _
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [AddMonoidAlgebra.mul_single_apply]
  simp only [sub_eq_add_neg,mul_comm]

def heightMix (μ : S→ℝ→ℝ) (h w : S→ℝ) (z : ℝ) : ℝ := ∑s,w s * μ s (z-h s)

def heightBelow (μ : ℝ→ℝ) (h : ℝ) : Prop := ∀ x,h<x → μ x=0

def positiveLead (μ : ℝ→ℝ) (h : ℝ) : Prop := 0<μ h ∧ heightBelow μ h

def positiveTopLaw (μ : ℝ→ℝ) : Prop := μ=0 ∨ ∃ h,positiveLead μ h

/-- Exact row-grade identity (37) with shifting sign fixed: the new coefficient at
(T,z) is the sum of old spectra at (T−externalShift,z−heightShift), times
the respective probability. -/
theorem heightMix_product (p : AddMonoidAlgebra ℝ (G×ℝ)) (g : S→G) (h w : S→ℝ) (T : G) :
    (fun z => (p*gradePoly (fun s=>(g s,h s)) w) (T,z)) =
      heightMix (fun s z => p (T-g s,z)) h w := by
  funext z
  exact poly_shift_mix .. 

private theorem bounded_heightMix (μ : S→ℝ→ℝ) (h w : S→ℝ) (H : ℝ)
    (hb : ∀s,heightBelow (μ s) (H-h s)) :
    heightBelow (heightMix μ h w) H := by
  intro x hx
  unfold heightMix
  apply Finset.sum_eq_zero
  intro s _
  rw [hb s _ (by linarith),mul_zero]

theorem positiveLead_below_iff {μ : ℝ→ℝ} {h H : ℝ} (hh : positiveLead μ h) :
    heightBelow μ H ↔ h≤H := by
  constructor
  · intro hb
    by_contra! hn
    exact hh.1.ne' (hb _ hn)
  · intro ht x hx
    exact hh.2 _ (ht.trans_lt hx)

/-- The last nonzero atom of the mixture occurs at the maximum translated
last nonzero atom, with a strictly positive coefficient. No assumption on the
signs of any lower coefficients. -/
theorem top_of_heightMix (μ : S→ℝ→ℝ) (h w : S→ℝ) (hw : ∀s,0<w s)
    (hm : ∀s,positiveTopLaw (μ s)) (hne : ∃s,μ s ≠ 0) :
    ∃ (s : S) (z : ℝ),positiveLead (μ s) z ∧ positiveLead (heightMix μ h w) (z+h s) ∧
      ∀ (j : S) (v : ℝ), μ j v≠0 → v+h j ≤ z+h s := by
  classical
  obtain ⟨k,hk⟩ := hne
  have hex (s : S) : ∃ z,μ s≠0 → positiveLead (μ s) z := by
    obtain ha|⟨a,ha⟩ := hm s
    · exact ⟨0,fun hn => (hn ha).elim⟩
    · exact ⟨a,fun _ => ha⟩
  choose z hz using hex
  let A := Finset.univ.filter (fun s=>μ s≠0)
  have memA (s:S) : s∈A ↔ μ s≠0 := by simp [A]
  obtain ⟨s,hs,hmax⟩ := A.exists_max_image (fun j=>z j+h j) ⟨k,(memA _).mpr hk⟩
  let H := z s+h s
  have hs' := hz s ((memA _).mp hs)
  have hall (j:S) (v:ℝ) (hn : μ j v≠0) : v+h j≤H := by
    have hn' : μ j≠0 := fun he => hn (by rw [he];rfl)
    have hv : v≤z j := by
      by_contra! hl
      exact hn ((hz j hn').2 _ hl)
    have hx := hmax j ((memA _).mpr hn')
    change v+h j ≤ z s+h s
    linarith
  have hnon (j:S) : 0≤w j*μ j (H-h j) := by
    apply mul_nonneg (hw j).le
    by_cases hj : μ j=0
    · simp [hj]
    · have hlt := hmax j ((memA _).mpr hj)
      rcases eq_or_lt_of_le hlt with he|hl
      · have hval : H-h j=z j := by change z s+h s-h j=z j; linarith
        rw [hval]; exact (hz j hj).1.le
      · have hzero := (hz j hj).2 (H-h j) (by change z j<z s+h s-h j; linarith)
        rw [hzero]
  have hpos : 0<heightMix μ h w H := by
    have hspos : 0 < w s*μ s (H-h s) := by simpa [H] using mul_pos (hw s) hs'.1
    exact hspos.trans_le (Finset.single_le_sum (f:=fun j => w j*μ j (H-h j)) (fun j _ => hnon j) (Finset.mem_univ s))
  have hb (j:S) : heightBelow (μ j) (H-h j) := by
    intro v hv
    by_contra hn
    have := hall j v hn
    linarith
  exact ⟨s,z s,hs',⟨hpos,bounded_heightMix μ h w H hb⟩,hall⟩

/-- Includes the all-zero case. The new height/charge selection is exactly the
intersection of the old shifted height selections; not only a sufficient bound. -/
theorem heightMix_erosion_iff (μ : S→ℝ→ℝ) (h w : S→ℝ) (hw : ∀s,0<w s)
    (hm : ∀s,positiveTopLaw (μ s)) (H : ℝ) :
    heightBelow (heightMix μ h w) H ↔ ∀s,heightBelow (μ s) (H-h s) := by
  refine ⟨?_,bounded_heightMix μ h w H⟩
  intro hh j v hv
  by_contra hn
  have hne : μ j≠0 := fun he => hn (by rw [he];rfl)
  obtain ⟨s,z,_,hmax,ht⟩ := top_of_heightMix μ h w hw hm ⟨j,hne⟩
  have he := (positiveLead_below_iff hmax).mp hh
  have := ht j v hn
  linarith

/-- Exact Eq. (38) for an actual finite Laurent product of old signed spectra
and a positive shift distribution, without a promise on whether T is occupied. -/
theorem signed_height_sector_erosion (p : AddMonoidAlgebra ℝ (G×ℝ))
    (g : S→G) (h w : S→ℝ) (T : G) (hw : ∀s,0<w s)
    (hm : ∀s,positiveTopLaw (fun z=>p (T-g s,z))) (H : ℝ) :
    heightBelow (fun z=>(p*gradePoly (fun s=>(g s,h s)) w) (T,z)) H ↔
      ∀s,heightBelow (fun z=>p (T-g s,z)) (H-h s) := by
  rw [heightMix_product]
  exact heightMix_erosion_iff _ _ _ hw hm _

end Release007.Induction
#print axioms Release007.Induction.top_of_heightMix
#print axioms Release007.Induction.signed_height_sector_erosion