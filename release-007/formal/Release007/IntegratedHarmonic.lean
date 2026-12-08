import Release007.MeanKernel
import Release007.LogTails

/-! # §5: genuine weighted-integral harmonic equality forces each ordered word

We integrate in log coordinates z_j=log r_j. The measure factor is
exp(∑u_j z_j) dz. Here we use the UNNORMALIZED quadratic form: the single
positive normalization factor on both sides cancels. Neither a stipulated
integrability premise nor a separately postulated resolvent equality is needed.
-/
open MeasureTheory Set Filter
open scoped Matrix BigOperators ComplexOrder Topology
noncomputable section
namespace Release007.Harmonic
variable {J D E : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] {d : ℕ}

/-- Quadratic form of the raw (not scalar-normalized) weighted mean (15). -/
def harmonicForm (d : ℕ) (u : J → ℝ) (A : Option J → Operator D) (v : D → ℂ) : ℝ :=
  ∫ z : J → ℝ, logWeight u z * testKernel (d := d) A z v

omit [DecidableEq J] [Nonempty J] in
lemma logWeight_cont (u : J → ℝ) : Continuous (logWeight u) :=
  Real.continuous_exp.comp (continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j)))

theorem harmonic_integrable (u : J → ℝ) (hu : ∀ j,0 < u j) (hs : ∑ j,u j < 1)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (v : D → ℂ) :
    Integrable (fun z => logWeight u z * testKernel (d := d) A z v) := by
  obtain ⟨C,hC,h0,hc⟩ := testKernel_envelope (d := d) A ha v
  exact log_envelope_integrable u hu hs _ (testKernel_continuous A ha v).aestronglyMeasurable
    (fun z => testKernel_nonneg A ha z v) C hC h0 hc

theorem harmonic_pos (u : J → ℝ) (hu : ∀ j,0 < u j) (hs : ∑ j,u j < 1)
    (A : Option J → Operator D) (ha : ∀ j,(A j).PosDef) (v : D → ℂ) (hv : v ≠ 0) :
    0 < harmonicForm d u A v := by
  have hvac : (vacuum v : Word J d × D → ℂ) ≠ 0 := by
    intro h
    apply hv
    funext a
    simpa [vacuum] using congrFun h ((⟨[],Nat.zero_le d⟩ : Word J d),a)
  have H : ∀ z : J → ℝ, 0 < testKernel (d := d) A z v := fun z =>
    (Complex.pos_iff.mp ((parallelSum_pos _ (amplified_pos A ha (fun j => Real.exp_pos (z j)))).dotProduct_mulVec_pos hvac)).1
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) ((logWeight_cont u).mul (testKernel_continuous A ha v))
    (harmonic_integrable u hu hs A ha v) (fun z => (mul_pos (Real.exp_pos _) (H z)).le)
    (mul_pos (Real.exp_pos _) (H 0)).ne'

section Flag
variable {I : Type*} [Fintype I] {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

omit [Nonempty J] in
lemma log_gap_formula (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (z : J → ℝ) (v : E → ℂ) :
    vacuumGap (d := d) A K B (expParam z) v =
      testKernel (d := d) B z v - ∑ i,testKernel (d := d) (A i) z ((K i)ᴴ *ᵥ v) := by
  change quadratic _ (vacuum v) = _
  simp only [quadratic_sub,quadratic_sum,quadratic_mul_push,testKernel]
  simp only [ampliLift_adjoint,lift_vacuum]

/-- Integrated finite-dimensional transformer inequality (17), tested on any
vector; raw unnormalized mean appears on both sides. -/
theorem harmonic_transformer_gap (u : J → ℝ) (hu : ∀ j,0 < u j) (hs : ∑ j,u j < 1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hb : ∀ j,(B j).PosDef) (v : E → ℂ) :
    (∫ z,logWeight u z * vacuumGap (d := d) A K B (expParam z) v) =
      harmonicForm d u B v - ∑ i, harmonicForm d u (A i) ((K i)ᴴ *ᵥ v) := by
  simp_rw [log_gap_formula,mul_sub, Finset.mul_sum]
  have H := harmonic_integrable (d := d) u hu hs B hb v
  have G (i) := harmonic_integrable (d := d) u hu hs (A i) (ha i) ((K i)ᴴ *ᵥ v)
  rw [integral_sub H (integrable_finset_sum _ (fun i _ => G i)),
    integral_finset_sum _ (fun i _ => G i)]
  rfl

theorem harmonic_transformer (u : J → ℝ) (hu : ∀ j,0 < u j) (hs : ∑ j,u j < 1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hB : ∀ j, ∑ i,K i*A i j*(K i)ᴴ = B j) (hb : ∀ j,(B j).PosDef) (v : E → ℂ) :
    ∑ i,harmonicForm d u (A i) ((K i)ᴴ *ᵥ v) ≤ harmonicForm d u B v := by
  apply sub_nonneg.mp
  rw [← harmonic_transformer_gap u hu hs A K B ha hb v]
  apply integral_nonneg
  intro z
  exact mul_nonneg (Real.exp_nonneg _) (vacuumGap_nonneg A K B ha hB hb (fun j => Real.exp_pos (z j)) v)

set_option maxHeartbeats 1500000 in
/-- **The key equality case.** A single-vector equality for the *genuine*
weighted integrals implies every ordered relative product intertwines on the
same vector on each individual branch, all the way to the dimension cutoff. -/
theorem harmonic_equality_ordered_words (u : J → ℝ) (hu : ∀ j,0 < u j) (hs : ∑ j,u j < 1)
    (A : (i : I) → Option J → Operator (F i)) (K : (i : I) → Matrix E (F i) ℂ)
    (B : Option J → Operator E) (ha : ∀ i j,(A i j).PosDef)
    (hB : ∀ j, ∑ i,K i*A i j*(K i)ᴴ = B j) (hb : ∀ j,(B j).PosDef) (v : E → ℂ)
    (he : harmonicForm d u B v = ∑ i,harmonicForm d u (A i) ((K i)ᴴ *ᵥ v))
    (i : I) (s : List J) (hword : s.length ≤ d) :
    (K i)ᴴ *ᵥ (wordsMul (relative B) s *ᵥ v) =
      wordsMul (relative (A i)) s *ᵥ ((K i)ᴴ *ᵥ v) := by
  let gap := fun z => logWeight u z * vacuumGap (d := d) A K B (expParam z) v
  have H : Continuous gap := by
    simp_rw [gap,log_gap_formula]
    exact (logWeight_cont u).mul ((testKernel_continuous B hb v).sub
      (continuous_finset_sum _ (fun k _ => testKernel_continuous (A k) (ha k) ((K k)ᴴ *ᵥ v))))
  have Hi : Integrable gap := by
    simp_rw [gap,log_gap_formula,mul_sub,Finset.mul_sum]
    exact (harmonic_integrable u hu hs B hb v).sub (integrable_finset_sum _ fun k _ =>
      harmonic_integrable u hu hs (A k) (ha k) ((K k)ᴴ *ᵥ v))
  have Hz : ∫ z, gap z = 0 := by
    rw [show (∫ z,gap z) = _ from harmonic_transformer_gap u hu hs A K B ha hb v,he,sub_self]
  have H0 : ∀ z, gap z = 0 := fun z => by
    by_contra hne
    have hpos := integral_pos_of_integrable_nonneg_nonzero H Hi (fun x =>
      mul_nonneg (Real.exp_nonneg _) (vacuumGap_nonneg A K B ha hB hb (fun j => Real.exp_pos (x j)) v)) hne
    exact hpos.ne' Hz
  apply vacuumGap_ordered_words A K B ha hB hb v _ i s hword
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hx := (mul_eq_zero.mp (H0 (fun _ => Real.log t))).resolve_left (Real.exp_pos _).ne'
  rw [show (expParam (fun _ : J => Real.log t)) = (fun _ => t) from funext (fun _ => Real.exp_log hp)] at hx
  exact hx

end Flag
end Release007.Harmonic

