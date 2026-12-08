import Release007.AnalyticGuards
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Order.Compact

/-! Section 3.3: exact finiteness of zeros and nonuniform strict margins.
The real-analytic test need only extend analytically to a neighborhood of its
closed band. No lower bound on the order of an isolated zero is used. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Analytic.Binary

theorem finite_zeros_or_identity {K V : Set ℝ} (hK : IsCompact K) (hV : IsPreconnected V)
    (hKV : K⊆V) (f : ℝ→ℝ) (hf : AnalyticOnNhd ℝ f V) :
    EqOn f 0 V ∨ {t | t∈K ∧ f t=0}.Finite := by
  by_cases hid : EqOn f 0 V
  · exact Or.inl hid
  right
  by_contra hinf
  obtain ⟨x,hx,ha⟩ := (show {t | t∈K ∧ f t=0}.Infinite from hinf).exists_accPt_of_subset_isCompact hK (fun _ h => h.1)
  exact hid (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hV (hKV hx)
    ((accPt_iff_frequently_nhdsNE.1 ha).mono (fun _ h => h.2)))

/-- A common positive lower bound over finitely many compact test regions,
including empty regions. -/
theorem common_strict_min {T : Type*} [Fintype T] (F : T→ℝ→ℝ) (K : T→Set ℝ)
    (hK : ∀t, IsCompact (K t)) (hF : ∀t, ContinuousOn (F t) (K t))
    (hpos : ∀t x,x∈K t→0<F t x) :
    ∃ m>0,∀t x,x∈K t→m≤F t x := by
  classical
  have each (t : T) : ∃m>0,∀x∈K t,m≤F t x := by
    rcases (K t).eq_empty_or_nonempty with he|hne
    · exact ⟨1,one_pos,by simp [he]⟩
    · obtain ⟨x,hx,hmin⟩ := (hK t).exists_isMinOn hne (hF t)
      exact ⟨F t x,hpos t x hx,fun _ hy => hmin hy⟩
  choose b hb hbound using each
  let S := insert (1:ℝ) (Finset.univ.image b)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let m := S.min' hS
  have hm : 0<m := by
    rcases Finset.mem_insert.1 (S.min'_mem hS) with h|h
    · change 0<S.min' hS;rw [h];norm_num
    · obtain ⟨t,_,h⟩ := Finset.mem_image.1 h
      change 0<S.min' hS;rw [←h];exact hb t
  exact ⟨m,hm,fun t x hx => (S.min'_le (b t) (Finset.mem_insert_of_mem
       (Finset.mem_image_of_mem _ (Finset.mem_univ t)))).trans (hbound t x hx)⟩

def avoid (Z : Finset ℝ) (δ : ℝ) : Set ℝ :=
  (⋃ z∈(Z:Set ℝ), Ioo (z*(1-δ)) (z*(1+δ)))ᶜ

theorem avoid_closed (Z : Finset ℝ) (δ : ℝ) : IsClosed (avoid Z δ) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo).isClosed_compl

/-- Once a positive relative guard width is fixed, compactness gives a
strict margin for every nonidentity test on the part away from all its
zeros. The statement remains valid if there are no points left. -/
theorem guarded_strict_min {T : Type*} [Fintype T] (F : T→ℝ→ℝ) (K : T→Set ℝ)
    (hK : ∀t,IsCompact (K t)) (hF : ∀t,ContinuousOn (F t) (K t))
    (Z : Finset ℝ) (hZ : ∀z∈Z,0<z) (hpos : ∀t x,x∈K t→x∉Z→0<F t x)
    {δ : ℝ} (hδ : 0<δ) :
    ∃m>0,∀t x,x∈K t→x∈avoid Z δ→m≤F t x := by
  obtain ⟨m,hm,hmin⟩ := common_strict_min F (fun t => K t ∩ avoid Z δ)
    (fun t => (hK t).inter_right (avoid_closed Z δ)) (fun t => (hF t).mono inter_subset_left)
    (fun t x hx => hpos t x hx.1 (fun h => hx.2 (mem_iUnion.2 ⟨x,mem_iUnion.2
      ⟨h,show x∈Ioo (x*(1-δ)) (x*(1+δ)) from ⟨by nlinarith [mul_pos (hZ x h) hδ],
                                                by nlinarith [mul_pos (hZ x h) hδ]⟩⟩⟩)))
  exact ⟨m,hm,fun t x hx hy => hmin t x ⟨hx,hy⟩⟩

theorem signed_error {M : Type*} [Fintype M] (c r : M→ℝ) (G G' : M→ℝ→ℝ)
    (a b t η : ℝ) (herr : ∀i,|G' i (t/r i)-G i (t/r i)|≤η) :
    |signedTest c r G' a b t - signedTest c r G a b t| ≤ (∑i,|c i|)*η := by
  unfold signedTest
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,Finset.sum_mul]
  simp_rw [←mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg _)))

#print axioms finite_zeros_or_identity
#print axioms guarded_strict_min
#print axioms signed_error
end Release007.Analytic.Binary
