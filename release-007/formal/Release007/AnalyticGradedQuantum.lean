import Release007.AnalyticGradedPacking
import Release007.AnalyticMatrixTails
import Release007.AnalyticNegative
import Release007.InductionPencils
/-! # From the *actual* quantum selected sector to the shifted physical hinges -/
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem positiveTrace_congr {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) (e : A=B) :
    positiveTrace hA=positiveTrace hB := by subst B;rfl

theorem positiveTrace_scale {A : Mat I} (hA : A.IsHermitian) {p : ℝ} (hp : 0≤p) :
    positiveTrace (IsSelfAdjoint.smul (IsSelfAdjoint.all p) hA : (p • A).IsHermitian)=p*positiveTrace hA := by
  let hX : (p • A).IsHermitian := IsSelfAdjoint.smul (IsSelfAdjoint.all p) hA
  let E:=positiveProjector hX;let F:=positiveProjector hA
  have scale (M : Mat I) : (M*(p • A)).trace.re=p*(M*A).trace.re := by simp [Matrix.mul_smul]
  have e := (projector_attains hX).2.2
  have f := (projector_attains hA).2.2
  have hi :=true_positive_trace hA E (projector_attains hX).1
  have lo :=true_positive_trace hX F (projector_attains hA).1
  rw [scale] at e lo
  change _=p*positiveTrace hA
  exact le_antisymm (e.symm.le.trans (mul_le_mul_of_nonneg_left hi hp))
    ((show p*positiveTrace hA=p*(F*A).trace.re by rw [←f]).le.trans lo)
end Release007.Analytic.QuantumHinge

namespace Release007.Graded
open Release007.Analytic.QuantumHinge
variable {G X Y : Type*} [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]

def flagQuantumHinge (H : Flags (Fin 2) G) (c : Fin H.count) : ℝ→ℝ :=
  hingeProfile (H.faithful 0 c).isHermitian (H.faithful 1 c).isHermitian

private theorem sign_factor {A B : Operator X} [DecidableEq X] (hA : A.IsHermitian) (hB : B.IsHermitian)
    (p q s : ℝ) (hp : 0<p) (hq : 0<q) :
    (p:ℂ) • A-(s:ℂ) • ((q:ℂ) • B)=p • (A-(s/(p/q)) • B) := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_div]
  field_simp [hp.ne',hq.ne'] <;> ring

private theorem signed_block_score (H : Flags (Fin 2) G) (P : Table (Fin 2) X) (hp : Positive P)
    (a : X→G) (t : G) (s : ℝ) (z : Occ a H.grade t) :
    positiveTrace (signed_pencil_hermitian H (fun w : Occ a H.grade t=>w.1.2) (fun i w=>P i w.1.1) 0 1 s z)=
      P 0 z.1.1*flagQuantumHinge H z.1.2 (s/(P 0 z.1.1/P 1 z.1.1)) := by
  let c:=z.1.2;let x:=z.1.1
  have e:=sign_factor (H.faithful 0 c).isHermitian (H.faithful 1 c).isHermitian (P 0 x) (P 1 x) s (hp 0 x) (hp 1 x)
  let r:=s/(P 0 x/P 1 x)
  let hF:=pencil_hermitian (H.faithful 0 c).isHermitian (H.faithful 1 c).isHermitian r
  have hscaled : (P 0 x • (H.block 0 c-r • H.block 1 c)).IsHermitian :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all _) hF
  calc
    _ = positiveTrace hscaled := positiveTrace_congr _ hscaled e
    _ = _ := positiveTrace_scale hF (hp 0 x).le

private theorem signed_block_trace (H : Flags (Fin 2) G) (P : Table (Fin 2) X)
    (a : X→G) (t : G) (s : ℝ) (z : Occ a H.grade t) :
    ((rawBlock H (fun w : Occ a H.grade t=>w.1.2) (fun i w=>P i w.1.1) 0 z)-
      (s:ℂ) • rawBlock H (fun w : Occ a H.grade t=>w.1.2) (fun i w=>P i w.1.1) 1 z).trace.re=
      P 0 z.1.1*traceTable H 0 z.1.2 - s*(P 1 z.1.1*traceTable H 1 z.1.2) := by
  simp [rawBlock,traceTable,Matrix.trace_smul]

private theorem neg_score (H : Flags (Fin 2) G) (P : Table (Fin 2) X) (hp : Positive P)
    (a : X→G) (t : G) (s : ℝ) :
    (∑z : Occ a H.grade t,positiveTrace (signed_pencil_hermitian H (fun z : Occ a H.grade t=>z.1.2)
     (fun i w=>P i w.1.1) 0 1 s z).neg)=
      sectorHinge P a H (flagQuantumHinge H) t s+s*sectorBudget P a H 1 t-sectorBudget P a H 0 t := by
  let p (i : Fin 2) (w : Occ a H.grade t):=P i w.1.1
  let src (w : Occ a H.grade t):=w.1.2
  have loc (z : Occ a H.grade t) : positiveTrace (signed_pencil_hermitian H src p 0 1 s z).neg=
      P 0 z.1.1*flagQuantumHinge H z.1.2 (s/(P 0 z.1.1/P 1 z.1.1))-
       (P 0 z.1.1*traceTable H 0 z.1.2-s*(P 1 z.1.1*traceTable H 1 z.1.2)) := by
    rw [negative_affine (signed_pencil_hermitian H src p 0 1 s z)]
    exact congrArg₂ (·-·) (signed_block_score H P hp a t s z) (signed_block_trace H P a t s z)
  change (∑z,positiveTrace (signed_pencil_hermitian H src p 0 1 s z).neg)=_
  simp only [loc,sectorHinge,sectorBudget,Finset.sum_sub_distrib,Finset.mul_sum]
  ring

/-- All true quantum sector tests are nonnegative. The *same* function
flagQuantumHinge is used across every occurrence and both signs. -/
theorem actual_sector_hinges (H : Flags (Fin 2) G) (P : Table (Fin 2) X) (Q : Table (Fin 2) Y)
    (hp : Positive P) (hq : Positive Q) (a : X→G) (b : Y→G) (t : G)
    (h : quantumSector P Q a b H t) (s : ℝ) :
    sectorHinge Q b H (flagQuantumHinge H) t s≤sectorHinge P a H (flagQuantumHinge H) t s ∧
    sectorHinge Q b H (flagQuantumHinge H) t s+s*sectorBudget Q b H 1 t-sectorBudget Q b H 0 t≤
      sectorHinge P a H (flagQuantumHinge H) t s+s*sectorBudget P a H 1 t-sectorBudget P a H 0 t := by
  obtain ⟨r,K,ht,hm⟩:=h
  constructor
  · simpa only [signed_block_score H P hp a t s,signed_block_score H Q hq b t s,sectorHinge] using
      raw_binary_positive_contraction H _ _ _ _ K ht hm 0 1 s
  · simpa only [neg_score H P hp a t s,neg_score H Q hq b t s] using
      raw_binary_negative_contraction H _ _ _ _ K ht hm 0 1 s

#print axioms actual_sector_hinges
end Release007.Graded