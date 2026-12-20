import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # One raw physical input

Theorem A's upper bound for one raw physical input and any finite successful output alphabet.
Both witness structures are the paper's definitions with the unique input index suppressed.
-/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010

variable {I Y : Type*} [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y]

/-- The paper's unnormalized Choi matrix, written on pairs of basis indices. -/
def choi {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun (a, j) (b, k) => A (Matrix.single a b 1) j k

/-- Quantum raw return with a single physical input of mass `p i`. -/
structure RawUnaryQuantumWitness (d : ℕ) (p : I → ℝ) (q : I → Y → ℝ) where
  state : I → Matrix (Fin d) (Fin d) ℂ
  outcome : Y → Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)
  state_pos : ∀ i, (state i).PosSemidef
  state_trace : ∀ i, (state i).trace = 1
  completely_positive : ∀ y, (choi (outcome y)).PosSemidef
  capacity : ∀ S : Matrix (Fin d) (Fin d) ℂ, S.PosSemidef →
    (∑ y, (outcome y S).trace).re ≤ S.trace.re
  product_return : ∀ i y, (p i : ℂ) • outcome y (state i) = (q i y : ℂ) • state i

/-- Classical raw return with matrices indexed by destination and then origin. -/
structure RawUnaryClassicalWitness (Z : Type*) [Fintype Z] (p : I → ℝ) (q : I → Y → ℝ) where
  state : I → Z → ℝ
  outcome : Y → Matrix Z Z ℝ
  state_nonneg : ∀ i z, 0 ≤ state i z
  state_sum : ∀ i, ∑ z, state i z = 1
  outcome_nonneg : ∀ y j k, 0 ≤ outcome y j k
  capacity : ∀ k, ∑ y, ∑ j, outcome y j k ≤ 1
  product_return : ∀ i y, p i • (outcome y *ᵥ state i) = q i y • state i

omit [Nonempty Y] in
private theorem simultaneous_eigenvectors_independent {V J : Type*} [AddCommGroup V]
    [Module ℂ V] [Finite J] (A : Y → Module.End ℂ V) (μ : J → Y → ℂ)
    (hinj : Function.Injective μ) (v : J → V) (hv : ∀ j, v j ≠ 0)
    (he : ∀ j y, A y (v j) = μ j y • v j) : LinearIndependent ℂ v := by
  classical
  let K := {jk : J × J // jk.1 ≠ jk.2}
  let L (jk : K) : (Y → ℂ) →ₗ[ℂ] ℂ :=
    ∑ y, (μ jk.val.1 y - μ jk.val.2 y) • LinearMap.proj y
  have hL (jk : K) : LinearMap.ker (L jk) ≠ ⊤ := by
    intro hker
    have hzero := LinearMap.ker_eq_top.mp hker
    have hne : μ jk.val.1 ≠ μ jk.val.2 := fun h => jk.prop (hinj h)
    obtain ⟨y, hy⟩ : ∃ y, μ jk.val.1 y ≠ μ jk.val.2 y := by
      by_contra! h
      exact hne (funext h)
    apply hy
    have h := LinearMap.congr_fun hzero (Pi.single y 1)
    simpa [L, Pi.single_apply, sub_eq_zero, Finset.sum_ite_eq', mul_ite] using h
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun jk => LinearMap.ker (L jk)) hL
  let ν (j : J) := ∑ y, w y * μ j y
  have hν : Function.Injective ν := by
    intro j k h
    by_contra hne
    apply hw (⟨(j, k), hne⟩ : K)
    rw [LinearMap.mem_ker]
    change (∑ y, (μ j y - μ k y) • LinearMap.proj y : (Y → ℂ) →ₗ[ℂ] ℂ) w = 0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by simpa only [ν, mul_comm (w _)] using h)
  let B : Module.End ℂ V := ∑ y, w y • A y
  apply B.eigenvectors_linearIndependent' ν hν
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv j⟩
  simp [B, ν, he, smul_smul, Finset.sum_smul]

private def deterministicUnary {Z : Type*} [Fintype Z] (z : I → Z) (r : Z → Y → ℝ)
    {p : I → ℝ} {q : I → Y → ℝ} (hr : ∀ z y, 0 ≤ r z y)
    (hc : ∀ z, ∑ y, r z y ≤ 1) (h : ∀ i y, p i * r (z i) y = q i y) :
    RawUnaryClassicalWitness Z p q := by
  classical
  refine ⟨fun i => Pi.single (z i) 1, fun y => Matrix.diagonal fun j => r j y,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j = z i <;> simp [Pi.single_apply, h]
  · intro i
    simp [Pi.single_apply]
  · intro y j k
    by_cases h : j = k <;> simp [h, hr]
  · intro k
    simpa [Matrix.diagonal_apply] using hc k
  · intro i y
    ext j
    by_cases hj : j = z i <;> simp [hj, ← h i y]

omit [Nonempty Y] in
/-- The unrestricted classical label count for one raw input is at most `d²`.
Zero-source rows impose zero target and use a label already available, or a single
zero-output label if all sources vanish. -/
theorem rawUnary_classical_of_quantum {d : ℕ} {p : I → ℝ} {q : I → Y → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i y, 0 ≤ q i y) (W : RawUnaryQuantumWitness d p q) :
    ∃ (m : ℕ), 0 < m ∧ m ≤ d ^ 2 ∧ Nonempty (RawUnaryClassicalWitness (Fin m) p q) := by
  classical
  have hstate (i : I) : W.state i ≠ 0 := by
    intro h
    simpa [h] using W.state_trace i
  have hzero (i : I) (hi : p i = 0) (y : Y) : q i y = 0 := by
    have h := W.product_return i y
    simp only [hi, Complex.ofReal_zero, zero_smul] at h
    exact Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right (hstate i))
  by_cases hex : ∃ i, 0 < p i
  · obtain ⟨i₀, hi₀⟩ := hex
    let s (i : I) : I := if 0 < p i then i else i₀
    have hs (i : I) : 0 < p (s i) := by
      by_cases hi : 0 < p i <;> simp [s, hi, hi₀]
    let r (i : I) (y : Y) : ℝ := q (s i) y / p (s i)
    let Z := Set.range r
    let z (i : I) : Z := ⟨r i, i, rfl⟩
    let rep (a : Z) : I := a.prop.choose
    have hrep (a : Z) : r (rep a) = a.val := a.prop.choose_spec
    let ν (a : Z) (y : Y) : ℂ := a.val y
    have hν : Function.Injective ν := by
      intro a b h
      exact Subtype.ext (funext fun y => Complex.ofReal_injective (congrFun h y))
    let v (a : Z) := W.state (s (rep a))
    have he (a : Z) (y : Y) : W.outcome y (v a) = ν a y • v a := by
      have h := W.product_return (s (rep a)) y
      have hn : (p (s (rep a)) : ℂ) ≠ 0 := by exact_mod_cast (hs (rep a)).ne'
      change W.outcome y (v a) = (a.val y : ℂ) • v a
      rw [← congrFun (hrep a) y]
      change _ = ((q (s (rep a)) y / p (s (rep a)) : ℝ) : ℂ) • _
      change (p (s (rep a)) : ℂ) • W.outcome y (v a) = (q (s (rep a)) y : ℂ) • v a at h
      rw [Complex.ofReal_div, div_eq_inv_mul, ← smul_smul, ← h, smul_smul,
        inv_mul_cancel₀ hn, one_smul]
    letI : Fintype Z := Fintype.ofFinite Z
    have hli := simultaneous_eigenvectors_independent W.outcome ν hν v
      (fun a => hstate (s (rep a))) he
    have hcard : Fintype.card Z ≤ d ^ 2 := by
      simpa [Module.finrank_matrix, pow_two] using hli.fintype_card_le_finrank
    have hnonneg (a : Z) (y : Y) : 0 ≤ a.val y := by
      rw [← congrFun (hrep a) y]
      exact div_nonneg (hq _ _) (hs _).le
    have hcap (a : Z) : ∑ y, a.val y ≤ 1 := by
      have h := W.capacity (v a) (W.state_pos _)
      simp only [he, Matrix.trace_smul, v, W.state_trace, smul_eq_mul, mul_one,
        Complex.re_sum, ν, Complex.ofReal_re, Complex.one_re] at h
      exact h
    let e := (Fintype.equivFin Z).symm
    refine ⟨Fintype.card Z, Fintype.card_pos_iff.mpr ⟨z i₀⟩, hcard, ⟨?_⟩⟩
    apply deterministicUnary (fun i => e.symm (z i)) (fun a => (e a).val)
      (fun a => hnonneg (e a)) (fun a => hcap (e a))
    intro i y
    rw [Equiv.apply_symm_apply]
    change p i * r i y = q i y
    by_cases hi : 0 < p i
    · simp [r, s, hi, mul_div_cancel₀, hi.ne']
    · have hpi : p i = 0 := le_antisymm (le_of_not_gt hi) (hp i)
      simp [hpi, hzero i hpi y]
  · have hpi (i : I) : p i = 0 := le_antisymm (le_of_not_gt (fun h => hex ⟨i, h⟩)) (hp i)
    have hd : 0 < d := by
      by_contra! h
      have h' : d = 0 := Nat.eq_zero_of_le_zero h
      subst d
      simpa [Matrix.trace] using W.state_trace (Classical.arbitrary I)
    exact ⟨1, by decide, Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hd.ne'),
      ⟨deterministicUnary (fun _ => 0) (fun _ _ => 0) (by simp) (by simp)
        (fun i y => by simp [hzero i (hpi i) y])⟩⟩

#print axioms rawUnary_classical_of_quantum

end Release010
