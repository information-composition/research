import Release007.InductionPooledFixed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! Schrödinger/Heisenberg fixed-space rank equality in the actual square
matrix algebra. A scalar Kraus-star commutant therefore forces *uniqueness* of
the normalized stationary matrix, with no borrowed channel-classification theorem. -/
noncomputable section
namespace Release007.Induction
open Matrix Module LinearMap
open scoped BigOperators ComplexOrder

variable {D N : Type*} [Fintype D] [DecidableEq D] [Fintype N]

def pooledPushL (K : N→Operator D) : Operator D →ₗ[ℂ] Operator D where
  toFun := pooledPush K
  map_add' A B := by simp [pooledPush,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c A := by simp [pooledPush,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def pooledPullL (K : N→Operator D) : Operator D →ₗ[ℂ] Operator D where
  toFun := pooledPull K
  map_add' A B := by simp [pooledPull,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c A := by simp [pooledPull,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def tracePair : Operator D →ₗ[ℂ] Module.Dual ℂ (Operator D) where
  toFun B := {
    toFun := fun A => (B*A).trace
    map_add' _ _ := by simp [Matrix.mul_add,Matrix.trace_add]
    map_smul' _ _ := by simp [Matrix.mul_smul,Matrix.trace_smul] }
  map_add' _ _ := by ext; simp [Matrix.add_mul,Matrix.trace_add]
  map_smul' _ _ := by ext; simp [Matrix.smul_mul,Matrix.trace_smul]

theorem tracePair_injective : Function.Injective (tracePair (D:=D)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  have hh := congrArg (fun F:Module.Dual ℂ (Operator D)=>F aᴴ) ha
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hh

def traceDual : Operator D ≃ₗ[ℂ] Module.Dual ℂ (Operator D) :=
  tracePair.linearEquivOfInjective tracePair_injective (Subspace.dual_finrank_eq ..).symm

def fixedSpace (S : Operator D→ₗ[ℂ]Operator D) := LinearMap.ker (S-LinearMap.id)

theorem mem_fixed (S : Operator D→ₗ[ℂ]Operator D) (B : Operator D) :
    B∈fixedSpace S ↔ S B=B := by change S B-B=0 ↔ S B=B; exact sub_eq_zero

/-- Rank-nullity plus nondegeneracy of the complex bilinear trace pairing. -/
theorem pooled_fixed_finrank (K : N→Operator D) :
    finrank ℂ (fixedSpace (pooledPushL K)) = finrank ℂ (fixedSpace (pooledPullL K)) := by
  let S := pooledPushL K - LinearMap.id
  let T := pooledPullL K - LinearMap.id
  let e := traceDual (D:=D)
  have hrel (B : Operator D) : S.dualMap (e B) = e (T B) := by
    ext A
    change (B * (pooledPush K A-A)).trace = ((pooledPull K B-B)*A).trace
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,pooled_pull_trace]
  have heq : (LinearMap.ker T).map e.toLinearMap = LinearMap.ker S.dualMap := by
    ext m
    constructor
    · rintro ⟨B,hB,rfl⟩
      change S.dualMap (e B)=0
      rw [hrel,show T B=0 from hB,map_zero]
    · intro hm
      refine ⟨e.symm m,?_,e.apply_symm_apply _⟩
      apply e.injective
      change e (T (e.symm m)) = e 0
      rw [←hrel,e.apply_symm_apply,map_zero]
      exact hm
  have h1 := (e.ofSubmodules _ _ heq).finrank_eq
  have h2 := LinearMap.finrank_range_add_finrank_ker S
  have h3 := LinearMap.finrank_range_add_finrank_ker S.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq] at h3
  change finrank ℂ (LinearMap.ker S)=finrank ℂ (LinearMap.ker T)
  omega

theorem pooled_unique_stationary [Nonempty D] (K : N→Operator D) (htp : pooledTP K)
    (W : Operator D) (hw : W.PosDef) (hs : pooledPush K W=W) (htr : W.trace=1)
    (hirr : ∀ B:Operator D,(∀n,B*K n=K n*B ∧ B*(K n)ᴴ=(K n)ᴴ*B) → ∃c:ℂ,c • (1:Operator D)=B)
    {V : Operator D} (hV : pooledPush K V=V) (hv : V.trace=1) : V=W := by
  let S := fixedSpace (pooledPushL K)
  let T := fixedSpace (pooledPullL K)
  have h1 : (1:Operator D) ∈ T := by
    apply (mem_fixed ..).mpr
    change pooledPull K 1=1
    simpa [pooledPull,pooledTP] using htp
  have ht : T=Submodule.span ℂ {(1:Operator D)} := by
    apply le_antisymm
    · intro B hB
      apply Submodule.mem_span_singleton.mpr
      apply hirr
      exact (pooled_fixed_iff_commutant K htp W hw hs B).mp ((mem_fixed ..).mp hB)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h1)
  have hdim : finrank ℂ S=1 := (pooled_fixed_finrank K).trans (by change finrank ℂ T=1; rw [ht]; exact finrank_span_singleton one_ne_zero)
  let W' : S := ⟨W,(mem_fixed ..).mpr hs⟩
  let V' : S := ⟨V,(mem_fixed ..).mpr hV⟩
  have hw' : W'≠0 := by
    intro h
    have hh : W=0 := congrArg Subtype.val h
    rw [hh,Matrix.trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hw' V'
  have hh : c • W = V := congrArg Subtype.val hc
  have ht' := congrArg Matrix.trace hh
  have hc' : c=1 := by simpa [Matrix.trace_smul,hv,htr] using ht'
  simpa [hc'] using hh.symm

end Release007.Induction
#print axioms Release007.Induction.pooled_fixed_finrank
#print axioms Release007.Induction.pooled_unique_stationary