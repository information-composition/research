import Release007.AnalyticRayleigh
import Release007.AnalyticDirichlet
/-! # Quantum exterior profiles: direct ray lower bound and honest raw homogeneity
This module connects the actual sandwiched expression with the actual Dirichlet
integral, not with an uninterpreted homogeneous function. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem trace_rpow_nonneg {A : Mat I} (ha : A.PosSemidef) (s : ℝ) : 0≤(A^s).trace.re := by
  rw [CFC.rpow_eq_cfc_real ha.nonneg,trace_cfc_real ha.1]
  exact Finset.sum_nonneg fun i _=>Real.rpow_nonneg (ha.eigenvalues_nonneg _) _

/-- One outcome of the rank-one test, proved directly by scalar Jensen
for the denominator fractional power and the maximal-eigenvalue bound.
No monotonicity theorem for a sandwiched divergence is assumed here. -/
theorem sandwichedMoment_lower {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {s : ℝ}
    (hs : 1<s) (v : UnitRay I) :
    (rayValue A v)^s/(rayValue B v)^(s-1)≤sandwichedMoment s A B := by
  let r := (s-1)/s
  have hs₀ : 0<s := by linarith
  have hr : r∈Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hs₀.le,(div_le_one hs₀).2 (by linarith)⟩
  let C := sandwichCore r A B
  let K := B^(r/2)
  let K' := B^(-r/2)
  let w := K*ᵥ(v:I→ℂ)
  have hK : Kᴴ=K := (rpow_herm _ _).eq
  have hKK : K*K=B^r := by dsimp [K];rw [←CFC.rpow_add hB.isUnit,show r/2+r/2=r from by ring]
  have hs₁ : K*K'=1 := by
    dsimp only [K,K'];rw [←CFC.rpow_add hB.isUnit,show r/2+ -r/2=0 from by ring,CFC.rpow_zero _ hB.posSemidef.nonneg]
  have hs₂ : K'*K=1 := by
    dsimp only [K,K'];rw [←CFC.rpow_add hB.isUnit,show -r/2+r/2=0 from by ring,CFC.rpow_zero _ hB.posSemidef.nonneg]
  have hAC : Kᴴ*C*K=A := by
    change Kᴴ*(K'*A*K')*K=A
    rw [hK,←Matrix.mul_assoc K (K'*A) K',←Matrix.mul_assoc K K' A,hs₁,Matrix.one_mul,
      Matrix.mul_assoc,hs₂,Matrix.mul_one]
  have hAu : rayValue A v=rayValue C w := (congrArg (fun M=>rayValue M v) hAC).symm.trans (ray_conjugate K C v)
  have hw : rayMass w=rayValue (B^r) v := by
    change rayMass (K*ᵥ(v:I→ℂ))=_
    rw [←ray_one,←ray_conjugate,hK,Matrix.mul_one,hKK]
  have hC := (sandwichCore_pd hA hB r).posSemidef
  let q := (C^s).trace.re
  have hq : 0≤q := trace_rpow_nonneg hC _
  let b := rayValue B v
  have hb : 0<b := ray_pos hB v
  have H : rayValue A v≤q^(1/s)*b^r := by
    rw [hAu]
    exact (ray_le_trace_root hC hs₀ w).trans (mul_le_mul_of_nonneg_left
      (hw.le.trans (ray_power_upper hB.posSemidef r hr v)) (Real.rpow_nonneg hq _))
  have Hp := Real.rpow_le_rpow (ray_pos hA v).le H hs₀.le
  rw [Real.mul_rpow (Real.rpow_nonneg hq _) (Real.rpow_nonneg hb.le _),
    ←Real.rpow_mul hq,←Real.rpow_mul hb.le,show 1/s*s=1 from div_mul_cancel₀ _ hs₀.ne',
    Real.rpow_one,show r*s=s-1 from div_mul_cancel₀ _ hs₀.ne'] at Hp
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hb _)).2 Hp

theorem sandwichCore_num_smul (A B : Mat I) (c r : ℝ) :
    sandwichCore r (c • A) B=c • (sandwichCore r A B) := by simp [sandwichCore]
theorem sandwichCore_den_smul (A : Mat I) {B : Mat I} (hB : B.PosDef) {c : ℝ} (hc : 0<c) (r : ℝ) :
    sandwichCore r A (c • B)=c^(-r) • sandwichCore r A B := by
  simp only [sandwichCore,pd_smul_rpow hB hc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←Real.rpow_add hc,show -r/2+ -r/2= -r from by ring]

theorem sandwiched_num_smul {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0<c) (s : ℝ) :
    sandwichedMoment s (c • A) B=c^s*sandwichedMoment s A B := by
  rw [sandwichedMoment,sandwichCore_num_smul,pd_smul_rpow (sandwichCore_pd hA hB _) hc,Matrix.trace_smul]
  simp [sandwichedMoment]
theorem sandwiched_den_smul {A B : Mat I} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0<c) {s : ℝ} (hs : s≠0) :
    sandwichedMoment s A (c • B)=c^(-(s-1))*sandwichedMoment s A B := by
  rw [sandwichedMoment,sandwichCore_den_smul A hB hc,pd_smul_rpow (sandwichCore_pd hA hB _) (Real.rpow_pos_of_pos hc _),
    ←Real.rpow_mul hc.le,show -((s-1)/s)*s= -(s-1) from by field_simp,Matrix.trace_smul]
  simp [sandwichedMoment]

def qExtended (s : ℝ) (A B : Mat I) := by classical exact if B.PosDef then sandwichedMoment s A B else 0

theorem qExtended_hom {A : Mat I} (hA : A.PosDef) {t : ℝ} (ht : 0<t) : HomNeg (qExtended (1+t) A) t := by
  intro c hc B
  have h : (c • B).PosDef ↔ B.PosDef := by
    refine ⟨?_,fun h=>h.smul hc⟩
    intro h
    have hh := h.smul (inv_pos.2 hc)
    simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] using hh
  classical
  by_cases hp : B.PosDef
  · simp only [qExtended,if_pos hp,if_pos (h.2 hp)]
    rw [sandwiched_den_smul hA hp hc (by linarith),show 1+t-1=t from by ring]
  · simp [qExtended,hp,h.not.2 hp]

/-- Genuine separate denominator homogeneity in (8), for every finite active
support and arbitrary positive real Dirichlet parameters. The zero extension
off the faithful cone is irrelevant on the true convex support. -/
theorem dirichlet_sandwiched_hom (n : ℕ) (p c : Fin (n+1)→ℝ) (hp : ∀i,0<p i) (hc : ∀i,0<c i)
    (B : Fin (n+1)→Mat I) {A : Mat I} (hA : A.PosDef) :
    dirAvg n p (fun i=>c i • B i) (qExtended (1+∑i,p i) A) =
      (∏i,c i^(-p i))*dirAvg n p B (qExtended (1+∑i,p i) A) :=
  dirichlet_homogeneous n p hp B c hc _ (qExtended_hom hA (Finset.sum_pos (fun i _=>hp i) Finset.univ_nonempty))

#print axioms sandwichedMoment_lower
#print axioms dirichlet_sandwiched_hom
end Release007.Analytic.QuantumHinge