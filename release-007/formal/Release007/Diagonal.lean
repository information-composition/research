import Release007.Foundations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators

/-! # Exact dequantization for diagonal helpers
For genuinely noncommuting conditional states this reduction does not apply.
The Kraus matrices are unrestricted; there are no finite-search cutoffs. -/
open scoped BigOperators ComplexOrder Matrix
noncomputable section
namespace Release007

def diagState [DecidableEq D] (r : D → ℝ) : Operator D :=
  Matrix.diagonal fun a => (r a : ℂ)

def readout [Fintype V] (K : Kraus X Y V D) (xa : X × D) (yb : Y × D) : ℝ :=
  ∑ v, Complex.normSq (K xa.1 yb.1 v yb.2 xa.2)

theorem readout_nonnegative [Fintype V] (K : Kraus X Y V D) :
    ∀ xa yb, 0 ≤ readout K xa yb :=
  fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private theorem gram_diag [Fintype D] (M : Operator D) (a : D) :
    ((M.conjTranspose * M) a a).re = ∑ b, Complex.normSq (M b a) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]

theorem readout_mass [Fintype Y] [Fintype V] [Fintype D] (K : Kraus X Y V D) (x : X) (a : D) :
    ∑ yb, readout K (x,a) yb = (effect K x a a).re := by
  rw [Fintype.sum_prod_type]
  simp only [readout, effect, Matrix.sum_apply, Complex.re_sum, gram_diag]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)

theorem readout_substochastic [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D]
    {K : Kraus X Y V D} (h : TNI K) : Substochastic (readout K) := by
  refine ⟨readout_nonnegative K, fun ⟨x,a⟩ => ?_⟩
  rw [readout_mass]
  have hz := (Complex.nonneg_iff.mp ((h x).diag_nonneg (i := a))).1
  simpa [Matrix.sub_apply, Matrix.one_apply] using hz

theorem readout_stochastic [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D]
    {K : Kraus X Y V D} (h : TP K) : Stochastic (readout K) := by
  refine ⟨readout_nonnegative K, fun ⟨x,a⟩ => ?_⟩
  rw [readout_mass, h x]
  simp

theorem diagonal_output_entry [Fintype D] [DecidableEq D] (M : Operator D) (r : D → ℝ) (b : D) :
    ((M * diagState r * M.conjTranspose) b b).re = ∑ a, r a * Complex.normSq (M b a) := by
  have h : (M * diagState r * M.conjTranspose) b b =
      ∑ a, (r a : ℂ) * (M b a * starRingEnd ℂ (M b a)) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [diagState, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
    ac_rfl
  rw [h]
  simp [Complex.mul_conj]

theorem diagonal_productReturn [Fintype X] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {R : Table I D} {K : Kraus X Y V D}
    (h : ProductReturn P Q (fun i => diagState (R i)) K) :
    Converts (product P R) (product Q R) (readout K) := by
  intro i ⟨y,b⟩
  have eq := congrArg (fun M : Operator D => (M b b).re) (h i y)
  simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul, diagonal_output_entry] at eq
  simp only [diagState, Matrix.diagonal_apply_eq, Complex.ofReal_re] at eq
  rw [Fintype.sum_prod_type]
  simp only [product, readout, Finset.mul_sum] at *
  rw [← eq]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl

theorem diagonal_witness [Fintype X] [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {R : Table I D} {K : Kraus X Y V D}
    (hden : ∀ i, Density (diagState (R i))) (hcap : TNI K)
    (hex : ProductReturn P Q (fun i => diagState (R i)) K) :
    ClassicalWitness P Q R (readout K) := by
  constructor
  · intro i a
    exact Complex.zero_le_real.mp (Matrix.posSemidef_diagonal_iff.mp (hden i).1 a)
  · intro i
    have ht := congrArg Complex.re (hden i).2
    simpa [diagState, Matrix.trace_diagonal] using ht
  · exact readout_substochastic hcap
  · exact diagonal_productReturn hex

theorem faithful_diag_iff [DecidableEq D] (r : D → ℝ) :
    (diagState r).PosDef ↔ ∀ a, 0 < r a := by
  simp [diagState, Matrix.posDef_diagonal_iff]

theorem theorem1_diagonal {k m n d r : ℕ} (hk : 0 < k) (hd : 0 < d)
    {P : Table (Fin k) (Fin m)} {Q : Table (Fin k) (Fin n)} {R : Table (Fin k) (Fin d)}
    {K : Kraus (Fin m) (Fin n) (Fin r) (Fin d)} (hP : Positive P)
    (hden : ∀ i, Density (diagState (R i))) (hfaith : ∀ i, (diagState (R i)).PosDef)
    (hcap : TNI K) (hex : ProductReturn P Q (fun i => diagState (R i)) K) :
    FaithfulReplacement P Q := by
  have h := diagonal_witness hden hcap hex
  have hr : Positive R := fun i => (faithful_diag_iff (R i)).mp (hfaith i)
  refine ⟨d,hd,R,readout K,h,hr,?_⟩
  intro hm
  let i : Fin k := ⟨0,hk⟩
  apply stochastic_of_mass_eq h.capacity h.exactReturn i
  · exact fun z => mul_pos (hP i z.1) (hr i z.2)
  · simpa only [mass_product P h.normalized, mass_product Q h.normalized] using hm i


/-- A vector belongs to the range of a diagonal matrix exactly when it vanishes
where the diagonal vanishes. This is about linear support, not entrywise support
of a general complex matrix. -/
theorem mem_diagSupport_iff [Fintype D] [DecidableEq D] (r : D → ℝ) (u : D → ℂ) :
    u ∈ operatorSupport (diagState r) ↔ ∀ a, r a = 0 → u a = 0 := by
  constructor
  · rintro ⟨v,rfl⟩ a ha
    simp [Matrix.toLin'_apply, diagState, Matrix.mulVec_diagonal, ha]
  · intro h
    refine ⟨fun a => u a / (r a : ℂ), ?_⟩
    funext a
    rw [Matrix.toLin'_apply]
    simp only [diagState, Matrix.mulVec_diagonal]
    by_cases ha : r a = 0
    · simp [ha, h a ha]
    · have h' : (r a : ℂ) ≠ 0 := by exact_mod_cast ha
      field_simp

/-- Both kinds of support data in Theorem 2 agree literally for a diagonal
nonnegative helper, including zeros and arbitrary nonempty faces. -/
theorem diagonal_nerve [Fintype D] [DecidableEq D] {R : Table I D} (hR : Nonnegative R) :
    classicalNerve R = quantumNerve (fun i => diagState (R i)) := by
  classical
  ext L
  constructor
  · rintro ⟨hL,a,ha⟩
    let u : D → ℂ := fun b => if b = a then 1 else 0
    refine ⟨hL,u,?_,?_⟩
    · intro hz
      have hb := congrFun hz a
      simp [u] at hb
    · intro i hi
      rw [mem_diagSupport_iff]
      intro b hb
      by_cases h : b = a
      · subst b
        exact False.elim ((ha i hi).ne' hb)
      · simp [u,h]
  · rintro ⟨hL,u,hu,hmem⟩
    have hn : ∃ a, u a ≠ 0 := by
      by_contra! h
      exact hu (funext fun a => h a)
    obtain ⟨a,ha⟩ := hn
    refine ⟨hL,a,fun i hi => ?_⟩
    have hnz : R i a ≠ 0 := fun hz => ha ((mem_diagSupport_iff _ _).mp (hmem i hi) a hz)
    exact lt_of_le_of_ne (hR i a) hnz.symm

theorem diagonal_preorder [Fintype D] [DecidableEq D] {R : Table I D} (hR : Nonnegative R) :
    samePreorder (fun i => diagState (R i)) R := by
  classical
  intro i j
  constructor
  · intro h a hi
    let u : D → ℂ := fun b => if b = a then 1 else 0
    have hu : u ∈ operatorSupport (diagState (R i)) := by
      rw [mem_diagSupport_iff]
      intro b hb
      by_cases e : b = a
      · subst b
        exact False.elim (hi.ne' hb)
      · simp [u,e]
    have hzero := (mem_diagSupport_iff _ _).mp (h hu) a
    have hnz : R j a ≠ 0 := by
      intro hz
      simpa [u] using hzero hz
    exact lt_of_le_of_ne (hR j a) hnz.symm
  · intro h u hu
    rw [mem_diagSupport_iff] at *
    intro a hz
    apply hu a
    by_contra hne
    exact (h a (lt_of_le_of_ne (hR i a) (Ne.symm hne))).ne' hz

/-- Support-preserving part of Theorem 2 in a fixed diagonal basis. No full-rank
assumption on the helper; no assumptions on off-diagonal entries of the Kraus operators. -/
theorem theorem2_diagonal_support [Fintype X] [Fintype Y] [Fintype V] [Fintype D] [DecidableEq D]
    {P : Table I X} {Q : Table I Y} {R : Table I D} {K : Kraus X Y V D}
    (hden : ∀ i, Density (diagState (R i))) (hcap : TP K)
    (hex : ProductReturn P Q (fun i => diagState (R i)) K) :
    ClassicalWitness P Q R (readout K) ∧ Stochastic (readout K) ∧
    classicalNerve R = quantumNerve (fun i => diagState (R i)) ∧
    samePreorder (fun i => diagState (R i)) R := by
  have hc := diagonal_witness hden (tp_tni hcap) hex
  exact ⟨hc, readout_stochastic hcap, diagonal_nerve hc.nonneg, diagonal_preorder hc.nonneg⟩

end Release007
