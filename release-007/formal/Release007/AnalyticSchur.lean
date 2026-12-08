import Release007.AnalyticKrausEquality
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # Release 007 §3.1: irreducible matrix families and rectangular intertwiners
A nonzero intertwiner of finite-dimensional irreducible Hermitian families is
a positive scalar times a two-sided unitary identification. The proof also derives
the required scalar-commutant lemma from an invariant eigenspace over ℂ. -/
noncomputable section
open Matrix Module
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Analytic.Schur
variable {I O T : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
abbrev Mat (I : Type*) := Matrix I I ℂ

def Irreducible (P : T→Mat I) : Prop :=
  ∀ W : Submodule ℂ (I→ℂ), (∀t v,v∈W→P t *ᵥ v∈W) → W=⊥ ∨ W=⊤

/-- The finite-dimensional complex Schur lemma, with irreducibility stated as
absence of common nontrivial invariant subspaces. -/
theorem scalar_commutant [Nonempty I] (P : T→Mat I) (hP : Irreducible P)
    (Z : Mat I) (hc : ∀t,Z*P t=P t*Z) : ∃c : ℂ,Z=c • (1:Mat I) := by
  obtain ⟨c,he⟩ := Module.End.exists_eigenvalue Z.mulVecLin
  let W := Module.End.eigenspace Z.mulVecLin c
  have hinv (t) (v) (hv : v∈W) : P t *ᵥv ∈ W := by
    have h := Module.End.mem_eigenspace_iff.1 hv
    apply Module.End.mem_eigenspace_iff.2
    change Z *ᵥ (P t *ᵥv) = c • (P t *ᵥv)
    change Z *ᵥ v=c • v at h
    rw [mulVec_mulVec,hc,←mulVec_mulVec,h,Matrix.mulVec_smul]
  have htop : W=⊤ := (hP W hinv).resolve_left he
  refine ⟨c,?_⟩
  ext i j
  have hv : Pi.single j (1:ℂ) ∈ W := htop ▸ Submodule.mem_top
  have hi := congrFun (Module.End.mem_eigenspace_iff.1 hv) i
  by_cases hij : i=j <;> simpa [Matrix.mulVecLin_apply,mulVec_single_one,Pi.single_apply,Matrix.one_apply,hij,eq_comm] using hi

/-- Nonzero intertwiners of irreducible selfadjoint matrix tuples induce a unitary
identification even when the input and output alphabets were independently named. -/
theorem intertwiner_unitary [Nonempty I] [Nonempty O]
    (P : T→Mat I) (Q : T→Mat O) (hP : Irreducible P) (hQ : Irreducible Q)
    (hPh : ∀t,(P t).IsHermitian) (hQh : ∀t,(Q t).IsHermitian) (K : Matrix O I ℂ)
    (hK : K≠0) (hi : ∀t,Q t*K=K*P t) :
    ∃(c:ℝ)(U : Matrix O I ℂ), 0<c ∧ K=(c:ℂ) • U ∧ Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      ∀t,Q t=U*P t*Uᴴ := by
  have hadj (t) : Kᴴ*Q t=P t*Kᴴ := by
    simpa only [conjTranspose_mul,(hPh t).eq,(hQh t).eq] using congrArg Matrix.conjTranspose (hi t)
  have h₁ (t) : (Kᴴ*K)*P t=P t*(Kᴴ*K) := by
    rw [Matrix.mul_assoc,←hi,←Matrix.mul_assoc,hadj,Matrix.mul_assoc]
  have h₂ (t) : (K*Kᴴ)*Q t=Q t*(K*Kᴴ) := by
    rw [Matrix.mul_assoc,hadj,←Matrix.mul_assoc,←hi,Matrix.mul_assoc]
  obtain ⟨a,ha⟩ := scalar_commutant P hP (Kᴴ*K) h₁
  obtain ⟨b,hb⟩ := scalar_commutant Q hQ (K*Kᴴ) h₂
  have hnot : a≠0 := by
    intro h
    rw [h,zero_smul] at ha
    exact hK (conjTranspose_mul_self_eq_zero.1 ha)
  have hentry : ∃ i j,K i j≠0 := by
    by_contra! h
    exact hK (Matrix.ext fun i j => h i j)
  obtain ⟨i,j,hij⟩ := hentry
  have hsame := Matrix.mul_assoc K Kᴴ K
  rw [ha,hb,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul] at hsame
  have hab : b=a := mul_right_cancel₀ hij (congrFun (congrFun hsame i) j)
  subst b
  have hnon : 0 ≤ (Kᴴ*K) j j := (posSemidef_conjTranspose_mul_self K).diag_nonneg
  rw [ha] at hnon
  have hnon' : 0≤a := by simpa using hnon
  obtain ⟨ha0,haim⟩ := RCLike.nonneg_iff.mp hnon'
  change 0≤a.re at ha0
  change a.im=0 at haim
  have hre : (a.re:ℂ)=a := Complex.ext rfl (by simpa using haim.symm)
  have hap : 0<a.re := lt_of_le_of_ne ha0 (fun hh => hnot (by rw [←hre,←hh];simp))
  let c := Real.sqrt a.re
  have hcp : 0<c := Real.sqrt_pos.2 hap
  have hc : ((c:ℂ)*(c:ℂ))=a := by
    rw [←hre,←Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt ha0)
  let U : Matrix O I ℂ := ((c:ℂ)⁻¹) • K
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hcp.ne'
  have hce : ((c:ℂ)⁻¹*(c:ℂ)⁻¹)*a=1 := by rw [←hc];field_simp
  have hstar : Uᴴ = ((c:ℂ)⁻¹) • Kᴴ := by simp [U,Matrix.conjTranspose_smul]
  have hU₁ : Uᴴ*U=1 := by
    rw [hstar];dsimp only [U]
    rw [Matrix.smul_mul,Matrix.mul_smul,ha,smul_smul,smul_smul,hce,one_smul]
  have hU₂ : U*Uᴴ=1 := by
    rw [hstar];dsimp only [U]
    rw [Matrix.smul_mul,Matrix.mul_smul,hb,smul_smul,smul_smul,hce,one_smul]
  refine ⟨c,U,hcp,?_,hU₁,hU₂,?_⟩
  · simp [U,smul_smul,hn]
  · intro t
    have hU (t) : Q t*U=U*P t := by simp only [U,Matrix.mul_smul,Matrix.smul_mul,hi]
    rw [←hU,Matrix.mul_assoc,hU₂,Matrix.mul_one]

#print axioms scalar_commutant
#print axioms intertwiner_unitary
end Release007.Analytic.Schur
